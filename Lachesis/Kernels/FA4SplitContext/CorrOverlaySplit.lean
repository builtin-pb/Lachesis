import Kernels.FA4SplitContext.CorrOverlayClass
import Kernels.FA4SplitContext.CorrOrder

/-! # Dividing the matrix script at F2568

No earlier signal can target the final word. No instruction at or
after the fence can issue another score product. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Prepare Tile
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f : Launched} {t : S.Thread}
  {x k j b n i pc : Nat} {e : Env Reg Location} {winner : Fin 32}

set_option maxHeartbeats 1200000 in
theorem opening_site :
    ∀ y ∈ Matrix.opening c p t ++ Matrix.choices (S.prog.env t) c (params t) b ++
      Matrix.offsets c (words c p.ℓ) b,
      Site (S.prog.env t) winner t.2.1.val false y := by
  unfold Matrix.opening Matrix.acquire Matrix.scan Matrix.inputs Matrix.countRead fetch
    Matrix.choices Matrix.prior
  split_ifs <;>
    simp only [arguments,prologue,Tile.rounds,Matrix.offsets,List.forall_mem_append,List.forall_mem_cons,
      List.not_mem_nil,false_implies,implies_true,true_and,and_true] <;> simp

private theorem scores {d u : Nat} :
    ∀ y ∈ Matrix.scores e winner pc x u d, Site e winner x false y := by
  simp only [Matrix.scores,List.forall_mem_cons,Site.swap,Site.fence,true_and]
  intro y mem
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp mem
  unfold Matrix.only at h
  split at h
  · subst winner
    obtain rfl := List.mem_singleton.mp h
    exact Site.score
  contradiction

private theorem beginning :
    ∀ y ∈ Matrix.initialScores e winner x i k ++ Matrix.nextScores e winner x i k,
      Site e winner x false y := by
  by_cases win : winner = e.lane <;>
    simp only [Matrix.initialScores,Matrix.nextScores,Matrix.give,Matrix.only,win,↓reduceIte,List.forall_mem_append,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,true_and,and_true,scores] <;> simp
  all_goals
    repeat' first | constructor | exact scores | (apply Site.signal; intro u h; unfold emptyOff at h; omega) | (apply Site.signal; intro u h; exact ⟨rfl,by omega⟩) | (apply Site.signal; intro u h; omega)

private theorem middle :
    ∀ y ∈ Matrix.lower e winner x k j ++ Matrix.upper e winner x k j,
      Site e winner x false y := by
  by_cases win : winner = e.lane <;>
    simp only [Matrix.lower,Matrix.upper,Matrix.sums,Matrix.give,Matrix.only,win,↓reduceIte,List.forall_mem_append,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,true_and,and_true,scores] <;> simp
  all_goals
    repeat' first | constructor | exact scores | (apply Site.signal; intro u h; unfold emptyOff at h; omega) | (apply Site.signal; intro u h; exact ⟨rfl,by omega⟩) | (apply Site.signal; intro u h; omega)

private theorem finish :
    ∀ y ∈ Matrix.lastPair e winner x k j ++ Matrix.pickup x b 0 ++ Matrix.close e x,
      Site e winner x true y := by
  by_cases win : winner = e.lane <;>
    simp only [Matrix.lastPair,Matrix.sums,Matrix.give,Matrix.only,win,↓reduceIte,Matrix.pickup,Matrix.close,
      List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      true_and,and_true] <;> simp
  all_goals
    repeat' first | constructor | exact scores | (apply Site.signal; intro u h; unfold emptyOff at h; omega) | (apply Site.signal; intro u h; exact ⟨rfl,by omega⟩) | (apply Site.signal; intro u h; omega)

set_option maxRecDepth 8192 in
private theorem sorted :
    (Matrix.lastPair e e.lane x k j ++ Matrix.pickup x b 0 ++ Matrix.close e x).Pairwise
      (fun a b => a.pc < b.pc) := by
  suffices ((Matrix.lastPair e e.lane x k j ++ Matrix.pickup x b 0 ++ Matrix.close e x).map
    Entry.pc).Pairwise (· < ·) from List.pairwise_map.mp this
  rw [← List.isChain_iff_pairwise]
  simp only [Matrix.lastPair,Matrix.sums,Matrix.give,Matrix.only,↓reduceIte,Matrix.pickup,
    Matrix.close,List.map_append,List.map_cons,List.map_nil,Matrix.sum,Matrix.multiply,
    Matrix.signal,observe,exchange,Prepare.offered,fenceAt,twins,release,Matrix.collective,
    Prepare.named,Tile.leave]
  decide +kernel

private theorem split_rounds :
    ∃ es k' j', Matrix.rounds e winner x k j n =
        es ++ Matrix.lastPair e winner x k' j' ∧
      ∀ y ∈ es, Site e winner x false y := by
  induction n generalizing k j with
  | zero => exact ⟨[],k,j,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨es,k',j',eq,good⟩ := ih (k:=k+1) (j:=j+1)
    exact ⟨Matrix.lower e winner x k j ++ Matrix.upper e winner x k j ++ es,k',j',
      by simp only [Matrix.rounds,eq,List.append_assoc],List.forall_mem_append.mpr ⟨middle,good⟩⟩

noncomputable def elect (f : Launched) (t : S.Thread) :=
  Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full)

theorem parts (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) (b : Nat) :
    ∃ left right, Matrix.working c p f t b = left ++ right ∧
      (∀ y ∈ left, Site (S.prog.env t) (elect f t) t.2.1.val false y) ∧
      (∀ y ∈ right, Site (S.prog.env t) (elect f t) t.2.1.val true y) ∧
      (elect f t = (S.prog.env t).lane → right.Pairwise (fun a b => a.pc < b.pc)) := by
  let e := S.prog.env t
  let w := elect f t
  let x := t.2.1.val
  obtain ⟨es,k,j,eq,h⟩ := split_rounds (e:=e) (winner:=w) (x:=x) (k:=0) (j:=0)
    (n:=Matrix.iterations c x b)
  refine ⟨(Matrix.opening c p t ++ Matrix.choices e c (params t) b ++ Matrix.offsets c (words c p.ℓ) b)
      ++ ((Matrix.initialScores e w x 0 0 ++ Matrix.nextScores e w x 0 0) ++ es),
    Matrix.lastPair e w x k j ++ Matrix.pickup x c.batch 0 ++ Matrix.close e x,?_,
    List.forall_mem_append.mpr ⟨opening_site,List.forall_mem_append.mpr ⟨beginning,h⟩⟩,finish,?_⟩
  · simp only [e,w,x,elect] at eq ⊢
    simp only [Matrix.working,Matrix.visit,eq,List.append_assoc]
  intro won
  unfold w
  rw [won]
  exact sorted

end Lachesis.FA4SplitContext.Corr.Fix.Overlay
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.parts

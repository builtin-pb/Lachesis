import Kernels.SpeculativeTree.FineLocal

/-! # Registers written by the nine shared loads of warp words

The same nine groups of words serve the repeated sum and, on the
fallback path, the maximum positive index. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open Chunk (firstWord width)
open FinalShared (dynName)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {i j pc m g : Nat} {b : Regs} {rs : List (Nat × Record)} {ds : List Nat}
  {f : Nat → Nat}

def warpRead (t : S.Thread) (g : Nat) (u : Told) :=
  readVec (AllReduce.sharedVec t.1.val t.2.1.val dynName (32+4*firstWord g) 4 (width g)) .weak u

def ToldOf (f : Nat → Nat) (g : Nat) : Told :=
  { Told.all with own := fun i => .num (f (firstWord g+i)) }

def GatherReads (t : S.Thread) (f : Nat → Nat) (allow : Record → Prop) : Prop :=
  ∀ g < 9, ∀ u, allow (warpRead (S:=S) t g u) ↔ ∀ i < width g, u.own i = .num (f (firstWord g+i))

def gatherEvents (t : S.Thread) (f : Nat → Nat) (j : Nat) :=
  (List.range 9).map fun g => (j+(g+firstWord g-1),warpRead (S:=S) t g (ToldOf f g))

private theorem allowed (ok : GatherReads (S:=S) t f allow) (g : Nat) :
    g < 9 → Follows (S:=S) t.1 allow (warpRead (S:=S) t g (ToldOf f g)) := by
  intro hg
  refine ⟨?_,?_,(ok _ hg _).mpr (fun _ _ => rfl)⟩
  · intro j x o n v e h he
    have hh := congrArg (fun r : Record => (r.own.headD []).length) he
    match g with
    | 0 =>
      have ha := FinalShared.allowed t dynName 36
        (v:=f 1) (allow:=fun _ => True) trivial
      exact ha.1 j x o n v e h he
    | 1 => exact ((by decide : (2:Nat) ≠ 1) hh).elim
    | _+2 => exact ((by decide : (4:Nat) ≠ 1) hh).elim
  · intro _ _ _ he
    have hh := congrArg (fun r : Record => r.own.length) he
    exact ((by decide : (1:Nat) ≠ 2) hh).elim

private theorem update (u : Told) (p : Pick) (a : List (Nat × Nat))
    (s : State) (h : At (fun _ => True) s pc m b)
    (hw : ∀ z ∈ a, reply u p z.2 = f z.2) :
    At (fun _ => True)
      (a.foldl (fun t y => t.set y.1 (reply u p y.2)) s) pc m
      (a.foldl (fun r y => (y.1,f y.2)::r) b) := by
  induction a generalizing s b with
  | nil => exact h
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,hw _ List.mem_cons_self]
    exact ih _ (h.set _ _) fun z hz => hw _ (List.mem_cons_of_mem _ hz)

set_option maxHeartbeats 500000
include H in
theorem gather_load (ht : t.1.val%3 = 2)
    (p : T.Walk i j pc m b rs)
    (hp : Nat.blt pc 681 = true)
    (hc : finalText.line pc =
      (none,.ld .weak (.sp .shared) 4 ds (.shared (7184+(32+4*firstWord g)))))
    (hw : ds.length = width g) (hg : g < 9) (ok : GatherReads (S:=S) t f allow)
    (hf : ∀ w < 32, f w < 2^32) :
    T.Walk i (j+1) (pc+1) m
      (ds.zipIdx.foldl (fun r y => (y.1,f (firstWord g+y.2))::r) b)
      (rs ++ [(j,warpRead (S:=S) t g (ToldOf f g))]) := by
  have h := H.final_text (t:=t) ht
  let addr := 7184+(32+4*firstWord g)
  have ha : opd 0 b (.shared addr) = some addr := by simp [opd]
  have mem : (S.prog.env t).elems (.sp .shared) 4 (width g) addr =
      some (AllReduce.sharedVec t.1.val t.2.1.val dynName (32+4*firstWord g) 4 (width g)) :=
    FinalShared.dynamic H ht (o:=32+4*firstWord g) (k:=4) (u:=width g)
      (by interval_cases g <;> decide) (by interval_cases g <;> decide)
      (by interval_cases g <;> decide) (by interval_cases g <;> decide)
  let op : Instr Reg := .ld .weak (.sp .shared) 4 ds (.shared addr)
  have step (u : Told) (a : Pick) : Instr.step (S.prog.env t) (T.state j) u a op =
      some (warpRead (S:=S) t g u,
        (ds.zipIdx.foldl (fun s z => s.set z.1 (reply u a z.2)) (T.state j)).adv) := by
    simp only [op,Instr.step,loadStep,p.here.kn.opd h ha,Option.bind_eq_bind,Option.bind_some,hw,mem]
    rfl
  have l := p.here.fetch h hp hc
  have chosen := T.prefer j ⟨_,_,valid_of l (step (ToldOf f g) .all),allowed ok _ hg⟩
  obtain ⟨u,a,hs⟩ := T.took l ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u a)))
  rw [hr] at chosen
  have he := (ok _ hg _).mp chosen.2.2
  have recEq : warpRead (S:=S) t g u = warpRead (S:=S) t g (ToldOf f g) := by
    apply congrArg (fun x => ({own:=[x]} : Record))
    apply List.map_congr_left
    intro z hz
    have hi : z.2 < width g := by
      simpa [AllReduce.sharedVec] using (List.mem_zipIdx' hz).1
    dsimp only
    rw [he _ hi]
    rfl
  refine ⟨p.path.act (p.live h hp) (hr.trans recEq),?_⟩
  rw [hz]
  refine (update (f:=fun k => f (firstWord g+k)) u a ds.zipIdx _ p.here ?_).next
  intro z hz
  have hi : z.2 < width g := by simpa [hw] using (List.mem_zipIdx' hz).1
  have bound : firstWord g+width g ≤ 32 := by interval_cases g <;> decide
  rw [reply,he _ hi]
  exact Nat.mod_eq_of_lt (hf _ (by omega))

end Lachesis.SpeculativeTree.Fine

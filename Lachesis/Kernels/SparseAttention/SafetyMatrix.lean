import Kernels.SparseAttention.SafetyMeet
import Kernels.SparseAttention.TCore

/-! # Shared reads and accumulator cells of the two Tensor Core products -/

namespace Lachesis.SparseAttention.Safety
open Front

variable {k : KLaunch} {t : Thread k} {q : Tree}
    {m n c s u i : Nat} {acc : Bool}

theorem Clean.rows16 {f : Nat → Nat → Nat → Nat} :
    Clean (Layout.rows16 c m f) := by
  intro l hl
  obtain ⟨r,hr,hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨z,hz,hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hl
  nofun

theorem Clean.keys : Clean (Layout.keys c s i) := rows16
theorem Clean.probs : Clean (Layout.probs c i) := rows16
theorem Clean.vals : Clean (Layout.vals c s u i) := rows16

theorem Clean.dst : Clean (Layout.dst c i n) := by
  intro l hl
  obtain ⟨r,_,hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hl
  nofun

private theorem Clean.inputs {as bs ds fp : List Loc} {b : Bool} {x : AsyncOperand}
    (ha : Clean as) (hb : Clean bs) (hd : Clean ds)
    (h : (fp,x) ∈ inputFP b acc as bs ds) : Clean fp := by
  simp only [inputFP,List.mem_cons,Prod.mk.injEq] at h
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|h
  · exact ha
  · exact hb
  split at h
  · cases List.mem_singleton.mp h
    exact hd
  · cases h

theorem Safe.product {as bs ds : List Loc} {w : Told} {v : Pick} {x : Lachesis.Mma}
    {f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
    (ha : Clean as) (hb : Clean bs) (hd : Clean ds) :
    Safe k (Layout.record x f as bs ds w v) := by
  refine ⟨by simp [Stages,Layout.record],?_⟩
  intro st hs a hx
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_append.mp hx with hx|hx
  · obtain ⟨⟨⟨fp,op⟩,j⟩,hj,rfl⟩ := List.mem_map.mp hx
    exact Unit.clean (Clean.inputs ha hb hd (List.fst_mem_of_mem_zipIdx hj)) (fun _ => rfl)
  · obtain rfl := List.mem_singleton.mp hx
    exact Unit.clean hd (fun _ => rfl)

namespace Checks

theorem cp (more : Checks k q) :
    Checks k (Tree.cp c s i q) := by
  refine .step ?_ (fun _ _ => more)
  rintro m w v _ rfl
  refine ⟨by simp [Stages],?_⟩
  intro st hst a ha
  obtain rfl := List.mem_singleton.mp hst
  rcases List.mem_cons.mp ha with he|he
  · subst a
    exact Unit.clean Clean.keys (fun _ => rfl)
  · obtain rfl := List.mem_singleton.mp he
    refine Unit.clean Clean.rect ?_
    intro h
    change rectangle c (Layout.qCol i) 128 8 = [] at h
    have hx : Loc.cell c 0 (Layout.qCol i+0) ∈ rectangle c (Layout.qCol i) 128 8 :=
      mem_rectangle.mpr ⟨0,by decide,0,by decide,rfl⟩
    rw [h] at hx
    cases hx

theorem qk (more : Checks k q) :
    Checks k (Tree.qk c s i q) := by
  refine .step ?_ (fun _ _ => more)
  rintro m w v _ rfl
  exact .product Clean.rect Clean.keys Clean.dst

theorem pv (more : Checks k q) :
    Checks k (Tree.pv c s u i acc q) := by
  refine .step ?_ (fun _ _ => more)
  rintro m w v _ rfl
  exact .product Clean.probs Clean.vals Clean.dst

theorem commit {o : Nat}
    (more : Checks k q) : Checks k (Tree.commit c o n q) := by
  refine .step ?_ (fun _ _ => more)
  rintro m w v _ rfl
  refine ⟨by simp [Stages],?_⟩
  intro st hs a ha
  obtain rfl := List.mem_singleton.mp hs
  obtain rfl := List.mem_singleton.mp ha
  exact Unit.clean Clean.bank (fun e => (mb_ne e).elim)

end Checks
end Lachesis.SparseAttention.Safety
#print axioms Lachesis.SparseAttention.Safety.Checks.qk

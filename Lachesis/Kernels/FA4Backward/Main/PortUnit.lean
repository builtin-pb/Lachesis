import Kernels.FA4Backward.Main.Port

/-! # Header isolation for the tensor operations -/

namespace Lachesis.Backward.Main.Port
open Front Setup Script

variable {ps : Nat → Prop} {lo : Nat} {S : Launches} {t : S.Thread} {m x pc j a : Nat} {u : Told} {v : Pick}
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem packed_mem : ∀ l ∈ packedFp t j a, clear lo l := by
  intro l hl
  obtain ⟨_,hr,rfl⟩ := List.mem_map.mp hl
  obtain ⟨_,_,_,_,rfl⟩ := mem_rectangle.mp hr
  trivial

theorem out_mem {x : Mma} : ∀ l ∈ outFp t j x, clear lo l := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  trivial

theorem product {p : Product t}
    (rows : ∀ j, ∀ l ∈ p.rows j, clear lo l)
    (cols : ∀ j, ∀ l ∈ p.cols j, clear lo l) :
    Good ps lo (p.record u v) := by
  refine ⟨by simp [Product.record,Ev.fp,own,tag,check,Mma.issue],?_⟩
  have traffic (j : Nat) : ∀ z ∈ p.unit j u v, check ps lo (tag z.op) z.fp := by
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · obtain ⟨⟨⟨fp,op⟩,k⟩,hk,rfl⟩ := List.mem_map.mp hz
      have hx := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hk)
      simp only [Product.inputs,List.mem_cons] at hx
      change ∀ l ∈ fp, clear lo l
      rcases hx with e|e|e|hx
      · rw [(Prod.mk.inj e).1]; exact rows j
      · rw [(Prod.mk.inj e).1]; exact cols 0
      · rw [(Prod.mk.inj e).1]; exact cols 1
      split at hx
      · rw [(Prod.mk.inj (List.mem_singleton.mp hx)).1]
        exact out_mem
      simp at hx
    obtain rfl := List.mem_singleton.mp hz
    exact out_mem
  intro st hs
  change st ∈ [p.unit 0 u v,p.unit 1 u v] at hs
  rcases List.mem_cons.mp hs with rfl|hs
  · exact traffic 0
  obtain rfl := List.mem_singleton.mp hs
  exact traffic 1

theorem issue {op : AsyncOp} {xs : List (Lachesis.Access Place Nat .unit)}
    (h : ∀ z ∈ xs, check ps lo (tag z.op) z.fp) :
    Good ps lo (Reduce.issue t m pc a u op xs) := by
  constructor
  · intro st hs
    rcases List.mem_cons.mp hs with rfl|hs
    · simp [Ev.fp,own,tag,check]
    have empty : Good ps lo (sync t m pc (Reduce.address t a) false u []
        (ArgOk (Reduce.address t a) u.ins)) := synced (by simp)
    exact empty.1 st hs
  intro st hs
  obtain rfl := List.mem_singleton.mp hs
  exact h

theorem cells {n} : ∀ l ∈ Reduce.cells t a n, clear lo l := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  trivial

theorem read : Good ps lo (Reduce.tcRead t m pc a u) := by
  refine issue ?_
  intro z hz
  obtain ⟨⟨l,j⟩,hj,rfl⟩ := List.mem_map.mp hz
  change ∀ y ∈ [l], clear lo y
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact cells (t:=t) (a:=a) (n:=32) _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj))

theorem write {ws} : Good ps lo (Reduce.tcWrite t m pc a u ws) := by
  refine issue ?_
  intro z hz
  obtain ⟨⟨l,j⟩,hj,rfl⟩ := List.mem_map.mp hz
  change ∀ y ∈ [l], clear lo y
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact cells (t:=t) (a:=a) (n:=16) _ (List.of_mem_zip hj).1


end Lachesis.Backward.Main.Port
#print axioms Lachesis.Backward.Main.Port.product

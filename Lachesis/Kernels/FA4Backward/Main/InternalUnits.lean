import Kernels.FA4Backward.Main.Internal

/-! # Tensor and shared instruction traffic stays off the heap -/

namespace Lachesis.Backward.Main.Internal
open Front Setup Script

variable {S : Launches} {t : S.Thread} {m x pc j a : Nat} {u : Told} {v : Pick}
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem sharedFp_mem {g : Nat → Nat → Nat → Nat} :
    ∀ l ∈ sharedFp t j m g, internalLoc t l := by
  intro l hl
  obtain ⟨_,_,hz⟩ := List.mem_flatMap.mp hl
  obtain ⟨_,_,hy⟩ := List.mem_flatMap.mp hz
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  simp [FA4Causal.sm_eq,internalLoc]

theorem packed_mem : ∀ l ∈ packedFp t j a, internalLoc t l := by
  intro l hl
  obtain ⟨_,hr,rfl⟩ := List.mem_map.mp hl
  obtain ⟨_,_,_,_,rfl⟩ := mem_rectangle.mp hr
  trivial

theorem out_mem {x : Mma} : ∀ l ∈ outFp t j x, internalLoc t l := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  trivial

theorem product {p : Product t}
    (rows : ∀ j, ∀ l ∈ p.rows j, internalLoc t l)
    (cols : ∀ j, ∀ l ∈ p.cols j, internalLoc t l) :
    Internal t (p.record u v) := by
  refine ⟨by simp [Product.record,Ev.fp,Mma.issue],?_⟩
  have traffic (j : Nat) : ∀ z ∈ p.unit j u v, ∀ l ∈ z.fp, internalLoc t l := by
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · obtain ⟨⟨⟨fp,op⟩,k⟩,hk,rfl⟩ := List.mem_map.mp hz
      have hx := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hk)
      simp only [Product.inputs,List.mem_cons] at hx
      change ∀ l ∈ fp, internalLoc t l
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
    (ne : op ≠ .bulkGroup) (h : ∀ z ∈ xs, ∀ l ∈ z.fp, internalLoc t l) :
    Internal t (Reduce.issue t m pc a u op xs) := by
  constructor
  · intro st hs
    rcases List.mem_cons.mp hs with rfl|hs
    · simp [Ev.fp,ne]
    have empty : Internal t (sync t m pc (Reduce.address t a) false u []
        (ArgOk (Reduce.address t a) u.ins)) := synced (by simp)
    exact empty.1 st hs
  intro st hs
  obtain rfl := List.mem_singleton.mp hs
  exact h

theorem cells {n} : ∀ l ∈ Reduce.cells t a n, internalLoc t l := by
  intro l hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  trivial

theorem read : Internal t (Reduce.tcRead t m pc a u) := by
  refine issue (by intro h; cases h) ?_
  intro z hz
  obtain ⟨⟨l,j⟩,hj,rfl⟩ := List.mem_map.mp hz
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact cells (t:=t) (a:=a) (n:=32) _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj))

theorem write {ws} : Internal t (Reduce.tcWrite t m pc a u ws) := by
  refine issue (by intro h; cases h) ?_
  intro z hz
  obtain ⟨⟨l,j⟩,hj,rfl⟩ := List.mem_map.mp hz
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact cells (t:=t) (a:=a) (n:=16) _ (List.of_mem_zip hj).1

theorem copy {ls ld lm : List Place} {v w : Val} {n : Nat}
    (hs : ∀ l ∈ ls, internalLoc t l) (hd : ∀ l ∈ ld, internalLoc t l)
    (hm : ∀ l ∈ lm, internalLoc t l) : Internal t (tileRec ls ld lm [] n v w) := by
  refine ⟨by simp [tileRec,Ev.fp],?_⟩
  intro st hst b hb
  obtain rfl := List.mem_singleton.mp hst
  rcases List.mem_append.mp hb with hb|hb
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl
    · exact hs
    · exact hd
    exact hm
  simp at hb

theorem peer : Internal t (Compute.copyRecord t u) := by
  unfold Compute.copyRecord
  exact copy shared shared shared

end Lachesis.Backward.Main.Internal
#print axioms Lachesis.Backward.Main.Internal.product

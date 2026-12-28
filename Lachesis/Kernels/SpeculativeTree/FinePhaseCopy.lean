import Kernels.SpeculativeTree.FinePhaseCoarse
import Kernels.SpeculativeTree.CoarseStage
import Kernels.SpeculativeTree.FinePhasePlan

/-! # Replies to the copy phase by first byte and local word -/

namespace Lachesis.SpeculativeTree.CoarseStage
open Front
open FinalShared (planeName read write)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {a : Tensor} {i m : Nat}


include H in
theorem sourceOK (hi : i < (calls (t.1.val/3)).length a) (hm : 0 < m) (v : Val) :
    let x := calls (t.1.val/3)
    allow (S:=S) x t ⟨[[.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ x t a (a.width*i) m,
      .read .weak .ret v⟩]],[]⟩ ↔ v = .num (source x t.2.1.val a i) := by
  intro x
  have wa : 0 < a.width := by cases a <;> decide
  have ha : a.width*i < x.bytes a := Nat.mul_lt_mul_of_pos_left hi wa
  obtain ⟨l,A,_,_,_,e⟩ := H.array_heap t.1 a
  have eq : arrayLoc S.launches[t.1].ℓ x a (a.width*i) =
      .heap l (x.ptr a + a.width*i-A.base) := e _ ha
  cases m with
  | zero => contradiction
  | succ m =>
    simp only [arrayBytes,List.range_succ_eq_map,List.map_cons,Nat.add_zero,eq]
    change (∀ b j, j < x.length b →
      arrayLoc S.launches[t.1].ℓ x b (b.width*j) = .heap l (x.ptr a+a.width*i-A.base) →
      v = Val.num (source x t.2.1.val b j)) ↔ _
    constructor
    · exact fun h => h a i hi eq
    intro h b j hj e'
    have hb : b.width*j < x.bytes b :=
      Nat.mul_lt_mul_of_pos_left hj (by cases b <;> decide)
    obtain ⟨rfl,off,_⟩ := (H.byte_eq_iff (κ:=t.1) (ν:=t.1) ha hb).mp
      (congrArg _ (congrArg (fun q => (some t.1.val,q)) (eq.trans e'.symm)))
    obtain rfl := Nat.eq_of_mul_eq_mul_left wa off
    exact h

variable (ht : t.1.val%3 = 2)
include H ht

set_option maxHeartbeats 600000 in
theorem copyOK (hc : t.2.2.val < (calls (t.1.val/3)).chunks)
    (s : Nat) (hs : s < 3) (v : Val) :
    let x := calls (t.1.val/3)
    allow (S:=S) x t (globalRead (S:=S) x t s v) ↔
      v = .num (plane x t.2.1.val s t.2.2.val) := by
  intro x
  let b := t.2.1.val
  let u := t.2.2.val
  have hc : u < x.chunks := hc
  have hb : b < x.size := ((H.thread_lt t).2.2 ht).1
  have ⟨lo,hi⟩ := (H.inputs t.1).slot_lt hb hc
  change b*x.chunks+u < x.size*x.chunks at lo
  change x.size*x.chunks ≤ 1024*512 at hi
  let a (s : Nat) := if s < 2 then Tensor.sums else Tensor.valid
  have bound : slot x b s u < x.length (a s) := by
    interval_cases s
    · change b*x.chunks+u < 2*1024*512; omega
    · change x.size*x.chunks+(b*x.chunks+u) < 2*1024*512; omega
    · change b*x.chunks+u < 1024*512; omega
  have Q := sourceOK H (t:=t) (m:=4) bound (by decide) v
  change _ ↔ v = .num (source x b (a s) (slot x b s u)) at Q
  have eq : source x b (a s) (slot x b s u) = plane x b s u := by
    interval_cases s <;> simp [a,source,slot,plane,Nat.mod_eq_of_lt hc]
  rw [eq] at Q
  interval_cases s <;> exact Q

theorem coarseOK :
    let x := calls (t.1.val/3)
    Reads (S:=S) x t (allow (S:=S) x t) := by
  intro x
  let b := t.2.1.val
  have hb : b < x.size := ((H.thread_lt t).2.2 ht).1
  have hs : x.size ≤ 1024 := (H.inputs t.1).sizes.2.1
  have hm (i : Nat) (hi : i < 3) : 3*b+i < x.length .metadata := by
    change 3*b+i < 3*1024
    omega
  refine ⟨?_,?_,?_,?_,?_,copyOK H ht,?_,?_⟩
  · intro p v
    generalize p.size = m
    cases m <;> simp [allow,Fine.scalarAllow,argumentRead,paramBytes,List.range_succ_eq_map]
  · intro l x i a b c; trivial
  · intro v
    have q := sourceOK H (t:=t) (m:=8) (hm 0 (by decide)) (by decide) v
    change _ ↔ v = .num (source x b .metadata (3*b+0)) at q
    rw [source,ite_eq_left (by omega)] at q
    exact q
  · intro v
    have q := sourceOK H (t:=t) (m:=4) (hm 1 (by decide)) (by decide) v
    change _ ↔ v = .num (source x b .metadata (3*b+1)) at q
    rw [source,ite_eq_right (by omega),ite_eq_left (by omega)] at q
    exact q
  · intro v
    have q := sourceOK H (t:=t) (m:=8) (hm 2 (by decide)) (by decide) v
    change _ ↔ v = .num (source x b .metadata (3*b+2)) at q
    rw [source,ite_eq_right (by omega),ite_eq_right (by omega)] at q
    exact q
  · intro _ v
    exact sourceOK H (t:=t) (a:=.finalCoin) (m:=4) hb (by decide) v
  · intro _ s hs k _ v
    have eq : copiedValue x b (planeName s) (4*k) = some (plane x b s k) := by
      suffices ho : copiedValue x b (planeName s) (4*k) = some (plane x b s (4*k/4)) from
        ho.trans (by rw [show 4*k/4 = k by omega])
      interval_cases s <;> rfl
    exact Fine.scalarOK (t:=t) eq v

end Lachesis.SpeculativeTree.CoarseStage

import Kernels.GemmListener.StoringJoin

/-! # The storing warps -/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m : Nat} {a : Nat → Nat} {q : St} {F : List Entry}

/-- A square: its answer, its scales, its four quarters. -/
theorem sto_square (h : Setup k d) {v l p : Nat} (hl : l < 128) (hw : wp t = 4 + l / 32) (hp : q.ptr = p)
    (cont : ∀ q1 : St, q1.ptr = p → if more (a v) then Go k d t a n 1093 (m0 (4 + l / 32) + 1 + (v + 1) * meets4 k) 2 q1 (sHead t a (v + 1) l p 0 0 0 0 0 q1.col) F else F = []) :
    Go k d t a (n + 740) 1093 (m0 (4 + l / 32) + 1 + v * meets4 k) 2 q (sHead t a v l p 0 0 0 0 0 q.col) (storing k t.1 (4 + l / 32) (l % 32) a v ++ F) := by
  have hR : Real k a v → firstCol k t.1 a v < 2 ^ 31 ∧ ownRow k t.1 a v < 2 ^ 31 := fun hr => (real_small h hr).symm
  have hsl : slice k t.1 a v < 2 ^ 31 := slice_lt
  simp only [storing, List.append_assoc]
  refine Go.mono (n := n + 733) ?_ (by omega)
  refine readJoin (n := n + 691) (dn := 0) (dc := 0) (sl := 0) (r := 0) (u := 0) (C := q.col) h hl hw hR hsl fun dn dc sl hn => ?_
  refine rowJoin (n := n + 571) (r := 0) (u := 0) (C := q.col) h hl hw hR hsl fun q1 r u hp1 hr1 hu => ?_
  refine colJoin (n := n + 512) (C := q.col) h hl hw hR hsl hu fun q2 hp2 hr2 => ?_
  have hm : m0 (4 + l / 32) + 1 + (v + 1) * meets4 k = (if field k 1304 1 = 1 then m0 (4 + l / 32) + 1 + v * meets4 k + 1 else m0 (4 + l / 32) + 1 + v * meets4 k) + 13 := by
    rw [Nat.succ_mul]; unfold meets4; split <;> omega
  rw [hm] at cont
  generalize (if field k 1304 1 = 1 then m0 (4 + l / 32) + 1 + v * meets4 k + 1 else m0 (4 + l / 32) + 1 + v * meets4 k) = m at *
  refine quarter0 (n := n + 399) h hl hw hR hsl ?_ q2 (hp2.trans (hp1.trans hp)) fun h => (hr1 h).trans hr2.symm
  refine quarter1 (n := n + 278) (m := m + 3) h hl hw hR hsl ?_
  refine quarter2 (n := n + 157) (m := m + 6) h hl hw hR hsl ?_
  refine quarter3 (n := n + 36) (m := m + 9) h hl hw hR hsl ?_
  intro q3 hp3 _
  have := cont q3 hp3
  by_cases hy : more (a v) = true
  · rw [ite_eq_left hy] at this
    exact (sto_e1 (C := q3.col) (r := r) h hy (hn hy) this).mono (by omega)
  · rw [ite_eq_right hy] at this; subst this
    exact (sto_e0 (C := q3.col) (r := r) h hy).mono (by omega)

theorem sto_squares (h : Setup k d) {l p : Nat} (hl : l < 128) (hw : wp t = 4 + l / 32) {V : Nat} (hV : Visits a V) : ∀ {f v : Nat} {q : St}, v + (f + 1) = V → q.ptr = p →
    Go k d t a (740 * (f + 1)) 1093 (m0 (4 + l / 32) + 1 + v * meets4 k) 2 q (sHead t a v l p 0 0 0 0 0 q.col) (loop (storing k t.1 (4 + l / 32) (l % 32) a) (f + 1) v)
  | 0, v, q, e, hp => by
    have hm : more (a v) = false := by have := hV.2.2; rwa [← e] at this
    rw [loop, loop]
    exact (sto_square (n := 0) h hl hw hp fun q1 _ => by rw [hm]; rfl).mono (by omega)
  | f + 1, v, q, e, hp => by
    have hm : more (a v) = true := hV.2.1 v (by omega)
    rw [loop]
    exact (sto_square h hl hw hp fun q1 hp1 => by rw [hm]; exact sto_squares h hl hw hV (by omega) hp1).mono (by omega)

/-- **The warps that store.** -/
theorem storing_walk (h : Setup k d) (hw : 4 ≤ wp t) : Role k d t := by
  intro V
  refine ⟨740 * V + 60, fun a hV f => ?_⟩
  obtain ⟨f', rfl⟩ : ∃ f', V = f' + 1 := ⟨V - 1, by have := hV.1; omega⟩
  have ht := h.tid t
  have e : wp t = t.2.val / 32 := rfl
  have e' : ln t = t.2.val % 32 := rfl
  obtain ⟨l, hl⟩ : ∃ l, t.2.val = 128 + l := ⟨t.2.val - 128, by omega⟩
  have hl7 : l < 128 := by omega
  have hw' : wp t = 4 + l / 32 := by omega
  have hln : ln t = l % 32 := by omega
  rw [hw', hln]
  simp only [before, visit, closing, show ¬4 + l / 32 = 0 by omega, show ¬4 + l / 32 = 1 by omega, show ¬4 + l / 32 = 2 by omega, show ¬4 + l / 32 = 3 by omega, show 4 ≤ 4 + l / 32 by omega, ite_true, ite_false, false_and, List.append_nil]
  have I := sto_in (m := m0 (4 + l / 32)) (x8 := k.grid.1) (x9 := k.grid.2.1) (q := { fl := f }) h hl7 fun e => by
    have S := sto_squares (f := f') h hl7 hw' hV (v := 0) (q := { fl := f, ptr := e }) (by omega) rfl
    simp only [Nat.zero_mul, Nat.add_zero] at S
    exact S
  exact (Go.sel (by simp [Keeps, regsOpen, hw', hln, hl, List.lookup]; omega) I).mono (by omega)

end Lachesis.GemmListener

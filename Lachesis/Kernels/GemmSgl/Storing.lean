import Kernels.GemmSgl.StoringLines
import Kernels.GemmSgl.StoringScales
import Kernels.GemmSgl.Storing0
import Kernels.GemmSgl.Storing1
import Kernels.GemmSgl.Storing2
import Kernels.GemmSgl.Storing3

/-! # The storing warps -/

namespace Lachesis.GemmSgl
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m : Nat} {a : Nat → Nat} {q : St} {F : List Entry}

/-- A square: its answer, its scales, its four quarters. -/
theorem sto_square (h : Setup k d) {v l p : Nat} (hl : l < 128) (hw : wp t = 4 + l / 32) (hp : q.ptr = p)
    (cont : ∀ q1 : St, q1.ptr = p → if more (a v) then Go k d t a n 1080 (m0 (4 + l / 32) + 1 + (v + 1) * 14) 2 q1 (sHead t a (v + 1) l p) F else F = []) :
    Go k d t a (n + 550) 1080 (m0 (4 + l / 32) + 1 + v * 14) 2 q (sHead t a v l p) (storing k t.1 (4 + l / 32) (l % 32) a v ++ F) := by
  have hR : Real k a v → firstCol k t.1 a v < 2 ^ 31 ∧ ownRow k t.1 a v < 2 ^ 31 := fun hr => (real_small h hr).symm
  have hsl : slice k t.1 a v < 2 ^ 31 := slice_lt
  rw [show m0 (4 + l / 32) + 1 + (v + 1) * 14 = m0 (4 + l / 32) + 1 + v * 14 + 14 by omega] at cont
  simp only [storing, List.append_assoc]
  generalize m0 (4 + l / 32) + 1 + v * 14 = m at *
  refine Go.mono (n := n + 13 + 530) ?_ (by omega)
  refine sto_read h hl fun dn dc sl hn => ?_
  refine sto_row h hl hR fun q1 r u hp1 hr1 hu => ?_
  refine sto_col h hl hR hu fun q2 hp2 hr2 => ?_
  refine sto_take0 h hl hw (hp2.trans (hp1.trans hp)) fun q3 V0 hp3 hr3 hV => ?_
  have own3 := fun e => (hr1 e).trans (hr2.symm.trans hr3.symm)
  refine sto_keep0 h hl own3 hV ?_
  refine sto_take1 h hl hw hp3 fun q4 V1 hp4 hr4 hV => ?_
  have own4 := fun e => (own3 e).trans hr4.symm
  refine sto_copy0 h hl hR hsl ?_
  refine sto_keep1 h hl own4 hV ?_
  refine sto_take2 h hl hw hp4 fun q5 V2 hp5 hr5 hV => ?_
  have own5 := fun e => (own4 e).trans hr5.symm
  refine sto_copy1 h hl hR hsl ?_
  refine sto_keep2 h hl own5 hV ?_
  refine sto_take3 h hl hw hp5 fun q6 V3 hp6 hr6 hV => ?_
  refine sto_copy2 h hl hR hsl ?_
  refine sto_keep3 h hl (fun e => (own5 e).trans hr6.symm) hV ?_
  refine sto_copy3 h hl hR hsl ?_
  have := cont q6 hp6
  by_cases hy : more (a v) = true
  · rw [ite_eq_left hy] at this; exact (sto_next h hy (hn hy) this).mono (by omega)
  · rw [ite_eq_right hy] at this; subst this; exact (sto_end h hy).mono (by omega)

theorem sto_squares (h : Setup k d) {l p : Nat} (hl : l < 128) (hw : wp t = 4 + l / 32) {V : Nat} (hV : Visits a V) : ∀ {f v : Nat} {q : St}, v + (f + 1) = V → q.ptr = p →
    Go k d t a (550 * (f + 1)) 1080 (m0 (4 + l / 32) + 1 + v * 14) 2 q (sHead t a v l p) (loop (storing k t.1 (4 + l / 32) (l % 32) a) (f + 1) v)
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
  refine ⟨550 * V + 60, fun a hV f => ?_⟩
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
  exact (Go.sel (by simp [Keeps, regsOpen, hw', hln, hl, List.lookup, ind]; omega) I).mono (by omega)

end Lachesis.GemmSgl

import Kernels.MegaMoe.EpiR
import Kernels.MegaMoe.EpiV
import Kernels.MegaMoe.EpiT3

/-! # Who touches the epilogue's bytes of the shared array -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

theorem spans_small : ((List.range len).all fun p => (spans p).all fun x => Nat.ble x.2 16384) = true := by decide +kernel
theorem spans_early : ((List.range 24).all fun p => (spans p).isEmpty) = true := by decide +kernel
theorem spans_hand : (byHandE.all fun p => decide (spans p = (taps (line p).2).map fun x => (x.src, x.n))) = true := by decide +kernel
theorem free_taps : ∀ y ∈ freeL, taps (line y.1).2 = [⟨.disp y.2.2.2 32 0, 8, true, true⟩] := by
  intro y hy
  simp only [freeL, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> rfl
/-- The two regions. -/
def Ours (o : Nat) : Prop := (17408 ≤ o ∧ o < 37888) ∨ (204288 ≤ o ∧ o < 205568)

theorem late_away : ((List.range' 5431 442).all fun p => away 204288 205568 p) = true := by decide +kernel

theorem has_in {l : List (Nat × Nat)} {p : Nat} (h : has l p = true) (hl : (l.all fun x => inUse x.1) = true) : inUse p = true := by
  obtain ⟨x, h1, h2⟩ := List.any_eq_true.1 h
  have := List.all_eq_true.1 hl x h1
  rwa [Nat.eq_of_beq_eq_true h2] at this
theorem inB_in {l : List Nat} {p : Nat} (h : inB l p = true) (hl : (l.all inUse) = true) : inUse p = true := List.all_eq_true.1 hl p (inB_iff.1 h)
theorem on_use {p : Nat} (h : onAmp p = true ∨ onBuf p = true) : inUse p = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := uses_lists
  simp only [onAmp, onBuf, Bool.or_eq_true] at h
  rcases h with (h | h) | (((h | h) | h) | h)
  exacts [has_in h h1, has_in h h2, has_in h h3, inB_in h h4, has_in h h5, inB_in h h6]

/-- **A line whose own operand names one of these bytes** is one of the epilogue's, or comes after its last task. -/
theorem clear_of {i c o v j : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {x : Src Nat × Nat} (hx : x ∈ spans (W.pc t i)) (hv : (W.st t i).val (env k d t) x.1 = some v) (hj : j < x.2) (he : v + j = adr c o) (ho : Ours o) : inUse (W.pc t i) = true ∨ (within lateL (W.pc t i) = true ∧ o < 37888) := by
  have hlen : W.pc t i < len := (W.nx (List.getElem?_eq_getElem hi)).lt
  have hsz := List.all_eq_true.1 (List.all_eq_true.1 spans_small _ (List.mem_range.2 hlen)) x hx
  rw [ble_dec, decide_eq_true_eq] at hsz
  have h24 : 24 ≤ W.pc t i := by
    by_contra h
    have := List.all_eq_true.1 spans_early _ (List.mem_range.2 (show W.pc t i < 24 by omega))
    rw [List.isEmpty_iff] at this; rw [this] at hx; cases hx
  have h := both_ok hlen
  simp only [bothOk, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · exact .inl (on_use (.inl h))
  · exact .inl (on_use (.inr h))
  · exfalso
    have h1 := inB_iff.1 h
    have h2 := of_decide_eq_true (List.all_eq_true.1 spans_hand _ h1)
    rw [h2] at hx
    obtain ⟨y, h3, rfl⟩ := List.mem_map.1 hx
    unfold Ours at ho
    rw [adr_def] at he
    have h4 : (W.pc t i = 273 ∨ W.pc t i = 326) ∨ ∃ a b x, (W.pc t i, a, b, x) ∈ freeL := by
      have : ∀ p ∈ byHandE, (p = 273 ∨ p = 326) ∨ p ∈ freeL.map (·.1) := by decide
      rcases this _ h1 with h | h
      · exact .inl h
      · obtain ⟨⟨p, a, b, x⟩, h5, h6⟩ := List.mem_map.1 h
        exact .inr ⟨a, b, x, h6 ▸ h5⟩
    rcases h4 with h4 | ⟨a, b, x, h4⟩
    · obtain ⟨g1, g2, g3⟩ := counting hi hp h4 h3 hv
      rw [g1] at hj; omega
    · have h5 := free_taps _ h4
      rw [h5] at h3
      obtain rfl := List.mem_singleton.1 h3
      have h6 := free_at hi hp rfl h4
      rw [hv] at h6
      have h6 := Option.some.inj h6
      change j < 8 at hj
      omega
  · refine .inr ⟨h, ?_⟩
    by_contra hge
    have ho : 204288 ≤ o ∧ o < 205568 := by unfold Ours at ho; omega
    have h1 := List.all_eq_true.1 late_away _ (by
      simp only [within, lateL, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
      exact List.mem_range'_1.2 ⟨h.1, by omega⟩ : W.pc t i ∈ List.range' 5431 442)
    have hs : smBytes = 205940 := rfl
    exact outside_no (apart hi hp h24 (List.all_eq_true.1 h1 x hx) hv) (by omega) hj he ho.1 ho.2 (by omega)
  · exfalso
    have h1 := List.all_eq_true.1 h x hx
    split at h1
    swap
    · cases h1
    rename_i tm htm
    obtain ⟨σ, h2, -⟩ := tried hi hp h24 h1
    have N := W.nx (List.getElem?_eq_getElem hi)
    rw [rd_ok N.win N.lt32 N.on.2 htm] at hv
    rw [Option.some.inj hv, Bool.and_eq_true] at h2
    unfold Ours at ho
    have hs : smBytes = 205940 := rfl
    rcases ho with ho | ho
    · exact outside_no h2.1 (by omega) hj he ho.1 ho.2 (by omega)
    · exact outside_no h2.2 (by omega) hj he ho.1 ho.2 (by omega)
end Lachesis.MegaMoe.Epi

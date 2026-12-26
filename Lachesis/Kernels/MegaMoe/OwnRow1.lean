import Kernels.MegaMoe.OwnRow

/-! # A copy into a warp's place for rows -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World
theorem mb_own' (W : World k d C) (t : Thread k) {o : Nat} (ho : o + 8 ≤ smBytes) (h8 : o % 8 = 0) : (env k d t).mbar .cluster (sa (rk t) o) = some (mb t.1 o) := mb_both W.set t rfl ho h8

/-- Where a row that is copied in stands, and its length. -/
theorem in_src {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i δ : Nat} (hx : (W.pc t i, δ) ∈ pullIn) (hi : i < (W.runs t).length) (hp : W.Past t i) {dst src n q : Src Nat} (hl : line (W.pc t i) = (none, .cpBulk .cluster (.sp .global) dst src (.bytes n) (some q) none false)) :
    ∃ y0, (W.st t i).val (env k d t) src = some (bufA k + y0) ∧ (W.st t i).val (env k d t) n = some 2048 ∧ 155611392 ≤ y0 ∧ y0 ≤ 191000832 - 2048 := by
  obtain ⟨⟨s, X⟩, hrow⟩ : ∃ x : Nat × Term, (W.pc t i, x.1, (if δ = 0 then 0 else 1), x.2) ∈ rowL := by
    simp only [pullIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ <;> rw [h']
    · exact ⟨(424, fromT 105127 155611392), by simp [rowL]⟩
    · exact ⟨(686, fromT 110243 155611392), by simp [rowL]⟩
    · exact ⟨(702, fromT 110243 155611392), by simp [rowL]⟩
  have hrg := List.all_eq_true.1 rowRg_ok _ hrow
  simp only [rowRg, hl, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hrg
  obtain ⟨y0, v1, v2, y1, y2⟩ := row_val (owed_all TN) hi hp hl hrow hrg.1 hrg.2 (by decide)
  rw [ite_eq_left rfl] at v1
  exact ⟨y0, v1, v2, y1, y2⟩

/-- **A copy into a warp's place.** -/
theorem in_events {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i j δ : Nat} {e0 : W.E} {y : Ev Loc} (hx : (W.pc t i, δ) ∈ pullIn) (he : W.H.ev e0 = .own t (t, i) j y) :
    j = 0 ∧ y = .issue .bulkMb ∧ (∀ {e : W.E} {j' : Nat} {y' : Ev Loc}, W.H.ev e = .own t (t, i) j' y' → e = e0) ∧ ∃ (ls ld : List Loc) (r w : W.E) (u0 u1 : Val), W.H.ev r = .unit e0 ⟨ls, .read .weak (.feed .src) u0⟩ ∧ W.H.ev w = .unit e0 ⟨ld, .copy r⟩ ∧ (∀ l ∈ ls, HostRow k l) ∧
      (∀ l ∈ ld, ∃ o, l = sm t.1 o ∧ rowAt (wp t) δ ≤ o ∧ o < rowAt (wp t) δ + 2048) ∧ (∀ o, rowAt (wp t) δ ≤ o → o < rowAt (wp t) δ + 2048 → sm t.1 o ∈ ld) ∧
      (∀ {e : W.E} {b : Access Loc W.E .unit}, W.H.ev e = .unit e0 b → e = r ∨ e = w ∨ b = .signal (mb t.1 (205632 + 8 * wp t)) (.mb 0 (-2048)) u1) ∧
      ∀ {e e' : W.E} {v v' : Val}, W.H.ev e = .unit e0 (.signal (mb t.1 (205632 + 8 * wp t)) (.mb 0 (-2048)) v) → W.H.ev e' = .unit e0 (.signal (mb t.1 (205632 + 8 * wp t)) (.mb 0 (-2048)) v') → e = e' := by
  have hi := ev_lt he
  have hp := past_of he
  have hr := List.getElem?_eq_getElem hi
  have N0 := W.nx hr
  obtain ⟨dst, src, n, q, hl, h⟩ := pullIn_line hx
  have h24 : 395 ≤ W.pc t i ∧ W.pc t i < 850 := by simp only [pullIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
  have hw := pull_warp hi hp h24
  have hδ : δ ≤ 2048 := by simp only [pullIn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
  have hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := valid_ev TN he
  have hsm : smBytes = 205940 := rfl
  obtain ⟨y0, v1, v2, y1, y2⟩ := in_src TN hx hi hp hl
  have v3 := val hi hp rfl (by omega) _ _ h.1 (fun _ => rfl)
  have v4 := val hi hp rfl (by omega) _ _ h.2 (fun _ => rfl)
  obtain ⟨z, hz⟩ : ∃ z, z = 2048 := ⟨_, rfl⟩
  rw [← hz] at v2
  have hmb := mb_own' W t (o := 205632 + 8 * wp t) (by omega) (by omega)
  obtain ⟨ls, ld, u0, u1, a4, a5, a7⟩ := N0.rec_bytes_mb hl hv v2 (by omega) v3 v1 v4 hmb
  rw [sa_adr] at a5
  have hzi : (-(z : Int)) = -2048 := by rw [hz]; rfl
  rw [hzi] at a7
  obtain ⟨b1, b2, b0, ⟨r, w, b', b3, b4, rfl, b5⟩, b6⟩ := bytes_events (hr.trans (congrArg some a7)) (m := mb t.1 (205632 + 8 * wp t)) (u1 := u1) (fun a ha => by cases ha; rfl) he
  obtain ⟨c1, c2⟩ := run_sm (.inr rfl) (x := rowAt (wp t) δ) (z := z) (by unfold rowAt; omega) a5 W
  refine ⟨b1, b2, b0, ls, ld, r, w, u0, u1, b3, b4, fun l hll => ?_, fun l hl => ?_, fun o h1 h2 => c2 o h1 (by omega), fun {e b} h => (b5 h).imp id (Or.imp id And.right), b6⟩
  · obtain ⟨j1, h1, h2⟩ := (mem_run a4).1 hll
    exact ⟨y0 + j1, by omega, by omega, by rw [← Nat.add_assoc]; exact (locGl W.set).1 h2⟩
  · obtain ⟨o, h1, h2, h3⟩ := c1 l hl
    exact ⟨o, h1, h2, by omega⟩
end World
end Lachesis.MegaMoe

import Kernels.MegaMoe.OwnRow1

/-! # A copy out of a warp's place for rows -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

/-- A bulk copy of bytes that signals nobody. -/
theorem Nx.rec_bytes_grp {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') {dw sw : Win} {dst src n : Src Nat} (hl : line s.pc = (none, .cpBulk dw sw dst src (.bytes n) none none false)) (hv : Valid e s r s') {z vd vs : Nat} (hz : s.val e n = some z) (hz' : z < 2 ^ 32)
    (h1 : s.val e dst = some vd) (h2 : s.val e src = some vs) :
    ∃ ls ld u0, (List.range z).mapM (fun j => e.locate sw 1 (vs + j)) = some ls ∧ (List.range z).mapM (fun j => e.locate dw 1 (vd + j)) = some ld ∧
      r = ⟨[[.issue .bulkGroup]], [[⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩] ++ (none : Option (Access Loc Nat .unit)).toList]⟩ := by
  obtain ⟨vd', vs', vm, ls, ld, sg, u0, u1, a1, a2, a3, a4, a5, a6, a7⟩ := N.rec_bytes hl hv hz hz'
  rw [h1] at a1; cases a1
  rw [h2] at a2; cases a2
  cases a3
  cases a6
  exact ⟨ls, ld, u0, a4, a5, a7⟩

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World
theorem out_size {t : Thread k} {i δ : Nat} (hx : (W.pc t i, δ) ∈ pullOut) (hi : i < (W.runs t).length) {dst n src : Src Nat} {a b : Win} {m c : Option (Src Nat)} {f : Bool} (hl : line (W.pc t i) = (none, .cpBulk a b dst src (.bytes n) m c f)) : (W.st t i).val (env k d t) n = some 2048 := by
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  have hrow : ∃ s q X, (W.pc t i, s, q, X) ∈ rowL := by
    simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ <;> rw [h']
    · exact ⟨521, 0, poolT 105125 192314112, .tail _ (.head _)⟩
    · exact ⟨788, 0, poolT 110241 192314112, .tail _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
    · exact ⟨807, 1, poolT 110241 192314112, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩
  obtain ⟨s, q, X, hrow⟩ := hrow
  have hrow := List.all_eq_true.1 rowL_ok _ hrow
  simp only [rowOk, Bool.and_eq_true] at hrow
  have hc := hrow.1.2
  unfold copyLine at hc
  rw [hl] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨tb, f3, f4⟩ := (Option.any_eq_true _ _).1 hc.2
  obtain rfl := sameT_eq f4
  exact rd_ok N0.win N0.lt32 N0.on.2 f3

/-- **A copy out of a warp's place.** -/
theorem out_events {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i j δ : Nat} {e0 : W.E} {y : Ev Loc} (hx : (W.pc t i, δ) ∈ pullOut) (he : W.H.ev e0 = .own t (t, i) j y) :
    j = 0 ∧ y = .issue .bulkGroup ∧ (∀ {e : W.E} {j' : Nat} {y' : Ev Loc}, W.H.ev e = .own t (t, i) j' y' → e = e0) ∧ ∃ (ls ld : List Loc) (r w : W.E) (u0 : Val) (vd : Nat), W.H.ev r = .unit e0 ⟨ls, .read .weak (.feed .src) u0⟩ ∧ W.H.ev w = .unit e0 ⟨ld, .copy r⟩ ∧
      (∀ l ∈ ls, ∃ o, l = sm t.1 o ∧ rowAt (wp t) δ ≤ o ∧ o < rowAt (wp t) δ + 2048) ∧ (∀ o, rowAt (wp t) δ ≤ o → o < rowAt (wp t) δ + 2048 → sm t.1 o ∈ ls) ∧
      (∀ {e : W.E} {b : Access Loc W.E .unit}, W.H.ev e = .unit e0 b → e = r ∨ e = w) ∧
      (∃ u j', Mate u t ∧ ln u = (if δ = 0 then 0 else 1) ∧ OneTurn W t i u j' ∧ vd = bufA k + (192314112 + 2048 * plc W u j')) ∧ (List.range 2048).mapM (fun j => (env k d t).locate (.sp .global) 1 (vd + j)) = some ld := by
  have hi := ev_lt he
  have hp := past_of he
  have hr := List.getElem?_eq_getElem hi
  have N0 := W.nx hr
  obtain ⟨dst, src, n, hl, h⟩ := pullOut_line hx
  have h24 : 395 ≤ W.pc t i ∧ W.pc t i < 850 := by simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
  have hw := pull_warp hi hp h24
  have hδ : δ ≤ 2048 := by simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
  have hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := valid_ev TN he
  have hsm : smBytes = 205940 := rfl
  have v2 := out_size hx hi hl
  obtain ⟨u, j', w1, w2, w3, v1⟩ := out_told hx hi hp hl rfl
  obtain ⟨vO, hvO⟩ : ∃ v, v = bufA k + (192314112 + 2048 * plc W u j') := ⟨_, rfl⟩
  rw [← hvO] at v1
  have v3 := val hi hp rfl (by omega) _ _ h (fun _ => rfl)
  obtain ⟨z, hz⟩ : ∃ z, z = 2048 := ⟨_, rfl⟩
  rw [← hz] at v2
  obtain ⟨ls, ld, u0, a4, a5, a7⟩ := N0.rec_bytes_grp hl hv v2 (by omega) v1 v3
  rw [sa_adr] at a4
  obtain ⟨b1, b2, b0, ⟨r, w, b', b3, b4, rfl, b5⟩, b6⟩ := bytes_events (hr.trans (congrArg some a7)) (m := []) (z := 0) (u1 := u0) (fun a ha => by cases ha) he
  obtain ⟨c1, c2⟩ := run_sm (.inl rfl) (x := rowAt (wp t) δ) (z := z) (by unfold rowAt; omega) a4 W
  refine ⟨b1, b2, b0, ls, ld, r, w, u0, vO, b3, b4, fun l hl => let ⟨o, h1, h2, h3⟩ := c1 l hl; ⟨o, h1, h2, by omega⟩, fun o h1 h2 => c2 o h1 (by omega), fun {e b} h => (b5 h).imp id fun h => h.elim id fun h => absurd h.1 (by simp), ⟨u, j', w1, w2, w3, hvO⟩, hz ▸ a5⟩
end World
end Lachesis.MegaMoe

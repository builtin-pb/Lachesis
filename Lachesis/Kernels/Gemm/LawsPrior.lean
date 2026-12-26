import Kernels.Gemm.LawsFirst

/-! # The waits that a thread is through with, barrier by barrier -/

namespace Lachesis.Gemm
open Front Ring

variable {k : KLaunch} {d : KDecoded}

/-- Where on its list an entry that reaches a barrier stands. -/
def Wd.Spot (k : KLaunch) (V : Nat) (w : Wd) (t : Thread k) (x : Entry) : Prop := match w with
  | .full .. => x.InStep k V ∧ (if x.j ≤ 8 then 453 else 509) < x.i
  | .empty .. => x.InStep k V ∧ x.i = 1006
  | .tfull .. => x.InSq V ∧ 0 < x.j
  | .tempty .. => x.InSq V ∧ x.j = 0 ∧ x.i = 1761
  | .ans .. => x.InSq V ∧ x.j = 0 ∧ 752 < x.i
  | .back .. => x.InSq V ∧ (wp t = 2 ∧ x.j = steps k + 1 ∧ x.i = 575 ∨ wp t = 1 ∧ rk k t.1 = 0 ∧ x.j = 0 ∧ x.i = 799 ∨ wp t = 0 ∧ x.j = 0 ∧ x.i = 885 ∨ 4 ≤ wp t ∧ x.j = 0 ∧ x.i = 1161)
  | .go .. => x.InSq V ∧ x.j = 0 ∧ x.i = 428
  | .asked .. => x.InSq V ∧ x.j = 0 ∧ x.i = 747
  | .gone _ | .bar .. => True

theorem seat_spot {w : Wd} (hw : w.Ok k) {t : Thread k} {x : Entry} {L V m p : Nat} (hx : Stand k t.1 (wp t) (ln t) L V x) (h : w.Seat m p t x) : w.Spot k V t x := by
  have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  unfold Stand at hx
  cases w <;> simp only [Wd.Seat, Wd.Ok, Wd.Spot] at h hw ⊢
  case full c s =>
    rcases h.2.2.2.2.2 with ⟨-, -, _, _, _, a⟩ | ⟨-, ⟨_, _, _, _, _, _, a⟩, -⟩ <;> rw [a] at hx <;> dsimp only at hx
    · have hx := hx.resolve_right (by spots; omega)
      exact ⟨hx.2.2.2.2.2.1, by rw [hx.2.2.2.2.2.2.2]; split <;> decide⟩
    · refine ⟨hx.2.2.2.1, ?_⟩
      rcases hx.2.2.2.2.2 with h | h | h
      · rw [h.1]; split <;> decide
      · rw [h.2.1]; split <;> decide
      · rw [h.1]; split <;> decide
  case empty c s =>
    rw [h.2.2.2.2.2.1] at hx; dsimp only at hx
    rcases hx.2.2.2 with h | h
    · exact ⟨h.1, h.2.1⟩
    · spots; omega
  case tfull c s =>
    obtain ⟨_, a⟩ := h.2.2.2.2.2.2
    rw [a] at hx; dsimp only at hx
    rcases hx.2.2.2 with h | h
    · spots; omega
    · exact ⟨h.1, by omega⟩
  case ans c s =>
    rcases h.2.2.2.2.2 with ⟨-, -, _, _, a⟩ | ⟨-, a⟩ <;> rw [a] at hx <;> dsimp only at hx
    · spots; omega
    · exact ⟨hx.2.2.2.1, hx.2.2.2.2.1, by omega⟩
  case tempty c s =>
    obtain ⟨-, -, -, -, -, -, _, _, a⟩ := h; rw [a] at hx; dsimp only at hx; spots; omega
  case back c s =>
    obtain ⟨-, -, -, -, _, _, a⟩ := h; rw [a] at hx; dsimp only at hx; spots; omega
  case go c s | asked c s =>
    obtain ⟨-, -, -, -, -, _, _, a⟩ := h; rw [a] at hx; dsimp only at hx; spots; omega

namespace World
variable {E : Type} {W : World k d E} {t : Thread k} {i j v j' m : Nat} {x : Entry} {e : E} {y : Ev Loc} {c s : Nat}

/-- Thread `t` has come back, before its `i`-th record, from a wait for `m` phases of barrier `w`. -/
def Prior (W : World k d E) (t : Thread k) (i : Nat) (w : Wd) (m : Nat) : Prop :=
  ∃ (q : E) (n j : Nat) (y : Entry) (fp : Fp) (rd : Rd) (s : Scope) (c : Cond) (v : Val), W.bars.wait w m q ∧ n < i ∧ W.Do t n y j (.acc ⟨fp, .read (.strong rd s) (.wait c) v⟩) q

theorem Right.prior (R : W.Right) {w : Wd} {o i' : Nat} {q : Bool} {rd : Rd} {sc : Scope} (D : W.Do t i x j y e) (h : OnList (W.prog t) v j' i' (.wait o q rd sc)) (hlt : v < x.v ∨ v = x.v ∧ (j' < x.j ∨ j' = x.j ∧ i' < x.i))
    (hd : ∀ {n m' : Nat} {u : Val} {b : E}, W.Do t n ⟨v, j', i', m', .wait o q rd sc, false⟩ 1 (.acc ⟨mb t.1 o, .read (.strong rd sc) (.wait (.parity q)) u⟩) b → W.bars.wait w m b) : W.Prior t i w m := by
  obtain ⟨n, m', u, b, h1, Db⟩ := R.prev_wait D h hlt
  exact ⟨b, n, 1, _, _, _, _, _, u, hd Db, h1, Db⟩

theorem Right.prior_full (R : W.Right) (hw : (Wd.full c s).Ok k) (D : W.Do t i x j y e) (hc : t.1.val = c) (h0 : wp t = 0) (hv : v < W.sq (clu t)) (hj : j' < steps k) (hg : v * steps k + j' + 8 = 8 * m + s)
    (hlt : v + 1 < x.v ∨ v + 1 = x.v ∧ (j' + 1 < x.j ∨ j' + 1 = x.j ∧ 909 < x.i)) : W.Prior t i (.full c s) m := by
  subst hc
  have e1 : (v * steps k + j') % 8 = s := by have := hw.2.2; omega
  refine R.prior D (on_full hv h0 hw.2.1 hj) hlt fun Db => ?_
  rw [e1] at Db
  exact ⟨hw, _, _, _, _, _, _, _, Db, rfl, by simp, by simpa using hg, h0⟩
theorem Right.prior_empty (R : W.Right) (hw : (Wd.empty c s).Ok k) (D : W.Do t i x j y e) (hc : t.1.val = c) (h0 : wp t = 2) (hv : v < W.sq (clu t)) (hj : j' < steps k) (hg : v * steps k + j' = 8 * m + s)
    (hlt : v + 1 < x.v ∨ v + 1 = x.v ∧ (j' + 1 < x.j ∨ j' + 1 = x.j ∧ (if j' < 8 then 453 else 509) < x.i)) : W.Prior t i (.empty c s) m := by
  subst hc
  have e1 : (v * steps k + j') % 8 = s := by have := hw.2; omega
  have e2 : (v * steps k + j') / 8 = m := by have := hw.2; omega
  refine R.prior D (on_empty hv h0 hj) hlt fun Db => ?_
  rw [e1, e2] at Db
  refine ⟨hw, _, _, _, _, _, _, _, Db, rfl, h0, by simp, ?_⟩
  rw [ite_eq_left rfl]; simpa using hg
theorem Right.prior_tfull (R : W.Right) (hw : (Wd.tfull c s).Ok k) (D : W.Do t i x j y e) (hc : t.1.val = c) (h0 : 4 ≤ wp t) (hv : v < W.sq (clu t)) (hg : v + 4 = 4 * m + s)
    (hlt : v + 1 < x.v ∨ v + 1 = x.v ∧ (0 < x.j ∨ 0 = x.j ∧ 1422 < x.i)) : W.Prior t i (.tfull c s) m := by
  subst hc
  have e1 : v % 4 = s := by have := hw.2; omega
  refine R.prior D (on_tfull hv h0) hlt fun Db => ?_
  rw [e1] at Db
  exact ⟨hw, _, _, _, _, _, _, _, Db, rfl, h0, by simp, by simpa using hg⟩
theorem Right.prior_tempty (R : W.Right) (hw : (Wd.tempty c s).Ok k) (D : W.Do t i x j y e) (hc : t.1.val = c) (h0 : wp t = 0) (hv : v < W.sq (clu t)) (hg : v = 4 * m + s)
    (hlt : v + 1 < x.v ∨ v + 1 = x.v ∧ (0 < x.j ∨ 0 = x.j ∧ 896 < x.i)) : W.Prior t i (.tempty c s) m := by
  subst hc
  have e1 : v % 4 = s := by have := hw.2.2; omega
  refine R.prior D (on_tempty hv h0 hw.2.1) hlt fun Db => ?_
  rw [e1] at Db
  exact ⟨hw, _, _, _, _, _, _, _, Db, rfl, h0, by simp, by simpa using hg⟩
theorem Right.prior_back (R : W.Right) (hw : (Wd.back c s).Ok k) (D : W.Do t i x j y e) (hc : t.1.val = c) (h0 : wp t = 1) (hv : v < W.sq (clu t)) (hg : v = 2 * m + s)
    (hlt : v + 1 < x.v ∨ v + 1 = x.v ∧ (0 < x.j ∨ 0 = x.j ∧ 752 < x.i)) : W.Prior t i (.back c s) m := by
  subst hc
  have e1 : v % 2 = s := by have := hw.2.2; omega
  refine R.prior D (on_back hv h0 hw.2.1) hlt fun Db => ?_
  rw [e1] at Db
  exact ⟨hw, _, _, _, _, _, _, _, Db, rfl, h0, by simp, by simpa using hg⟩
theorem Right.prior_go (R : W.Right) (hw : (Wd.go c s).Ok k) (D : W.Do t i x j y e) (hc : t.1.val = c) (h0 : wp t = 1) (hv : v < W.sq (clu t)) (hg : v + 2 = 2 * m + s)
    (hlt : v + 1 < x.v ∨ v + 1 = x.v ∧ (0 < x.j ∨ 0 = x.j ∧ 743 < x.i)) : W.Prior t i (.go c s) m := by
  subst hc
  have e1 : v % 2 = s := by have := hw.2.2; omega
  refine R.prior D (on_go hv h0 hw.2.1) hlt fun Db => ?_
  rw [e1] at Db
  exact ⟨hw, _, _, _, _, _, _, _, Db, rfl, h0, by simp, by simpa using hg⟩
theorem Right.prior_asked (R : W.Right) (hw : (Wd.asked c s).Ok k) (D : W.Do t i x j y e) (hc : t.1.val = c) (h0 : wp t = 2) (hv : v < W.sq (clu t)) (hg : v = 2 * m + s)
    (hlt : v + 1 < x.v ∨ v + 1 = x.v ∧ (0 < x.j ∨ 0 = x.j ∧ 426 < x.i)) : W.Prior t i (.asked c s) m := by
  subst hc
  have e1 : v % 2 = s := by have := hw.2.2; omega
  refine R.prior D (on_asked hv h0 hw.2.1) hlt fun Db => ?_
  rw [e1] at Db
  exact ⟨hw, _, _, _, _, _, _, _, Db, rfl, h0, by simp, by simpa using hg⟩
theorem Right.prior_ans (R : W.Right) (hw : (Wd.ans c s).Ok k) (D : W.Do t i x j y e) (hc : t.1.val = c) {i1 : Nat} (h0 : wp t = 2 ∧ j' = steps k + 1 ∧ i1 = 575 ∨ wp t = 1 ∧ rk k t.1 = 0 ∧ j' = 0 ∧ i1 = 799 ∨ wp t = 0 ∧ j' = 0 ∧ i1 = 885 ∨ 4 ≤ wp t ∧ j' = 0 ∧ i1 = 1161)
    (hv : v < W.sq (clu t)) (hg : v + 2 = 2 * m + s) (hlt : v + 1 < x.v ∨ v + 1 = x.v ∧ j' = x.j ∧ i1 ≤ x.i) : W.Prior t i (.ans c s) m := by
  subst hc
  have e1 : v % 2 = s := by have := hw.2; omega
  obtain ⟨i2, hi, h⟩ := on_ans (c := t.1) (l := ln t) (W := el t) (a := W.ans (clu t)) hv h0
  refine R.prior D h (by omega) fun Db => ?_
  rw [e1] at Db
  exact ⟨hw, _, _, _, _, _, _, _, Db, rfl, by simp, by simpa using hg⟩
end World
end Lachesis.Gemm

import Kernels.GemmListener.LawsFirst

/-! # The waits that a thread is through with, barrier by barrier -/

namespace Lachesis.GemmListener
open Front Ring

variable {k : KLaunch} {d : KDecoded}

/-- Where on its list an entry that reaches a barrier stands. -/
def Wd.Spot (k : KLaunch) (V : Nat) (w : Wd) (t : Thread k) (x : Entry) : Prop := match w with
  | .full .. => x.InStep k V ∧ (wp t = 2 ∧ (if x.j ≤ 8 then 442 else 499) < x.i ∨ wp t = 3 ∧ ln t = el t ∧ rk k t.1 % 2 = 1 ∧ 1904 < x.i)
  | .empty .. => x.InStep k V ∧ (wp t = 0 ∧ x.i = 1005 ∨ wp t = 3 ∧ ln t = el t ∧ rk k t.1 % 2 = 1 ∧ 1904 < x.i)
  | .tfull .. => x.InSq V ∧ 0 < x.j
  | .tempty .. => x.InSq V ∧ x.j = 0 ∧ x.i = 1762
  | .ans .. => x.InSq V ∧ x.j = 0 ∧ 740 < x.i
  | .back .. => x.InSq V ∧ (wp t = 2 ∧ x.j = steps k + 1 ∧ x.i = 563 ∨ wp t = 1 ∧ rk k t.1 = 0 ∧ x.j = 0 ∧ x.i = 787 ∨ wp t = 0 ∧ x.j = 0 ∧ x.i = 872 ∨ 4 ≤ wp t ∧ x.j = 0 ∧ x.i = 1160 ∨ wp t = 3 ∧ ln t = el t ∧ rk k t.1 % 2 = 1 ∧ x.j = steps k + 1 ∧ x.i = 1949)
  | .go .. => x.InSq V ∧ x.j = 0 ∧ x.i = 412
  | .asked .. => x.InSq V ∧ x.j = 0 ∧ x.i = 735
  | .gone _ | .bar .. => True

theorem seat_spot {w : Wd} (hw : w.Ok k) {t : Thread k} {x : Entry} {V m p : Nat} (hx : Stand k t.1 (wp t) (ln t) (el t) V x) (h : w.Seat m p t x) : w.Spot k V t x := by
  have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  unfold Stand at hx
  cases w <;> simp only [Wd.Seat, Wd.Ok, Wd.Spot] at h hw ⊢
  case full c s =>
    rcases h.2.2.2.2 with ⟨-, h1, -, _, _, a⟩ | ⟨-, -, h1, -, _, _, a⟩ | ⟨_, -, h1, ⟨_, _, _, _, _, _, a⟩, -⟩ <;> rw [a] at hx <;> dsimp only at hx
    · have hx := hx.resolve_right (by spots; omega)
      exact ⟨hx.2.2.2.2.1, .inl ⟨h1, by rw [hx.2.2.2.2.2.2]; split <;> decide⟩⟩
    · rcases hx with h | h | h | h | h | h | h | ⟨h2, h3, h3', -, h4, h5⟩ <;> first | (exfalso; spots; omega) | skip
      exact ⟨h4, .inr ⟨h1, h3, h3', by omega⟩⟩
    · refine ⟨hx.2.2.2.1, .inl ⟨h1, ?_⟩⟩
      rcases hx.2.2.2.2.2 with h | h <;> rw [h.1] <;> split <;> decide
  case empty c s =>
    rcases h.2.2.2.2 with ⟨h1, a, -⟩ | ⟨h1, ⟨_, _, a⟩, -⟩ <;> rw [a] at hx <;> dsimp only at hx
    · rcases hx.2.2.2 with h | h
      · exact ⟨h.1, .inl ⟨h1, h.2.1⟩⟩
      · spots; omega
    · rcases hx with h | h | h | h | h | h | h | ⟨h2, h3, h3', -, h4, h5⟩ <;> first | (exfalso; spots; omega) | skip
      exact ⟨h4, .inr ⟨h1, h3, h3', by omega⟩⟩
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
    obtain ⟨-, -, -, -, -, -, _, _, a⟩ := h; rw [a] at hx; dsimp only at hx; rcases hx with h | h | h | h | h | h | h | h <;> spots <;> omega
  case back c s =>
    obtain ⟨-, -, -, -, _, _, a⟩ := h; rw [a] at hx; dsimp only at hx
    rcases hx with h | h | h | h | h | h | h | h <;> first | (exfalso; spots; omega) | skip
    exact ⟨h.2.2.1, h.2.2.2.2⟩
  case go c s | asked c s =>
    obtain ⟨-, -, -, -, -, _, _, a⟩ := h; rw [a] at hx; dsimp only at hx; rcases hx with h | h | h | h | h | h | h | h <;> spots <;> omega

namespace World
variable {E : Type} {W : World k d E} {t : Thread k} {i j v j' m : Nat} {x : Entry} {e : E} {y : Ev Loc} {c s : Nat}

/-- Thread `t` has come back, before its `i`-th record, from a wait for `m` phases of barrier `w`. -/
def Prior (W : World k d E) (t : Thread k) (i : Nat) (w : Wd) (m : Nat) : Prop :=
  ∃ (q : E) (n j : Nat) (y : Entry) (fp : Fp) (rd : Rd) (s : Scope) (c : Cond) (v : Val), W.bars.wait w m q ∧ n < i ∧ W.Do t n y j (.acc ⟨fp, .read (.strong rd s) (.wait c) v⟩) q

theorem Right.prior (R : W.Right) {w : Wd} {o i' : Nat} {q : Bool} {rd : Rd} {sc : Scope} (D : W.Do t i x j y e) {l : Bool} (h : OnList (W.prog t) v j' i' (.wait o q rd sc) l) (hlt : v < x.v ∨ v = x.v ∧ (j' < x.j ∨ j' = x.j ∧ i' < x.i))
    (hd : ∀ {n m' : Nat} {u : Val} {b : E}, W.Do t n ⟨v, j', i', m', .wait o q rd sc, l⟩ 1 (.acc ⟨mb t.1 o, .read (.strong rd sc) (.wait (.parity q)) u⟩) b → W.bars.wait w m b) (hl : l = true → ln t = el t := by exact nofun) : W.Prior t i w m := by
  obtain ⟨n, m', u, b, h1, Db⟩ := R.prev_wait D h hlt hl
  exact ⟨b, n, 1, _, _, _, _, _, u, hd Db, h1, Db⟩

theorem Right.prior_full (R : W.Right) (hw : (Wd.full c s).Ok k) (D : W.Do t i x j y e) (hc : t.1.val = c) {i' : Nat} (h0 : wp t = 0 ∧ rk k t.1 % 2 = 0 ∧ i' = 903 ∨ wp t = 3 ∧ ln t = el t ∧ rk k t.1 % 2 = 1 ∧ i' = 1904) (hv : v < W.sq (clu t)) (hj : j' < steps k) (hg : v * steps k + j' + 8 = 8 * m + s)
    (hlt : v + 1 < x.v ∨ v + 1 = x.v ∧ (j' + 1 < x.j ∨ j' + 1 = x.j ∧ i' < x.i)) : W.Prior t i (.full c s) m := by
  subst hc
  have e1 : (v * steps k + j') % 8 = s := by have := hw.2; omega
  rcases h0 with ⟨h0, h1, rfl⟩ | ⟨h0, h1, h2, rfl⟩
  · refine R.prior D (on_full hv h0 h1 hj) hlt fun Db => ?_
    rw [e1] at Db
    exact ⟨hw, _, _, _, _, _, _, _, Db, rfl, by simp, by simpa using hg, .inl ⟨h0, h1⟩⟩
  · refine R.prior D (on_heard hv ⟨h0, h2, h1⟩ hj) hlt fun Db => ?_
    rw [e1] at Db
    exact ⟨hw, _, _, _, _, _, _, _, Db, rfl, by simp, by simpa using hg, .inr h0⟩
theorem Right.prior_empty (R : W.Right) (hw : (Wd.empty c s).Ok k) (D : W.Do t i x j y e) (hc : t.1.val = c) (h0 : wp t = 2) (hv : v < W.sq (clu t)) (hj : j' < steps k) (hg : v * steps k + j' = 8 * m + s)
    (hlt : v + 1 < x.v ∨ v + 1 = x.v ∧ (j' + 1 < x.j ∨ j' + 1 = x.j ∧ (if j' < 8 then 442 else 499) < x.i)) : W.Prior t i (.empty c s) m := by
  subst hc
  have e1 : (v * steps k + j') % 8 = s := by have := hw.2; omega
  have e2 : (v * steps k + j') / 8 = m := by have := hw.2; omega
  refine R.prior D (on_empty hv h0 hj) hlt fun Db => ?_
  rw [e1, e2] at Db
  refine ⟨hw, _, _, _, _, _, _, _, Db, rfl, h0, by simp, ?_⟩
  rw [ite_eq_left (Nat.succ_ne_zero _)]; simpa using hg
theorem Right.prior_tfull (R : W.Right) (hw : (Wd.tfull c s).Ok k) (D : W.Do t i x j y e) (hc : t.1.val = c) (h0 : 4 ≤ wp t) (hv : v < W.sq (clu t)) (hg : v + 4 = 4 * m + s)
    (hlt : v + 1 < x.v ∨ v + 1 = x.v ∧ (0 < x.j ∨ 0 = x.j ∧ 1423 < x.i)) : W.Prior t i (.tfull c s) m := by
  subst hc
  have e1 : v % 4 = s := by have := hw.2; omega
  refine R.prior D (on_tfull hv h0) hlt fun Db => ?_
  rw [e1] at Db
  exact ⟨hw, _, _, _, _, _, _, _, Db, rfl, h0, by simp, by simpa using hg⟩
theorem Right.prior_tempty (R : W.Right) (hw : (Wd.tempty c s).Ok k) (D : W.Do t i x j y e) (hc : t.1.val = c) (h0 : wp t = 0) (hv : v < W.sq (clu t)) (hg : v = 4 * m + s)
    (hlt : v + 1 < x.v ∨ v + 1 = x.v ∧ (0 < x.j ∨ 0 = x.j ∧ 890 < x.i)) : W.Prior t i (.tempty c s) m := by
  subst hc
  have e1 : v % 4 = s := by have := hw.2.2; omega
  refine R.prior D (on_tempty hv h0 hw.2.1) hlt fun Db => ?_
  rw [e1] at Db
  exact ⟨hw, _, _, _, _, _, _, _, Db, rfl, h0, by simp, by simpa using hg⟩
theorem Right.prior_back (R : W.Right) (hw : (Wd.back c s).Ok k) (D : W.Do t i x j y e) (hc : t.1.val = c) (h0 : wp t = 1) (hv : v < W.sq (clu t)) (hg : v = 2 * m + s)
    (hlt : v + 1 < x.v ∨ v + 1 = x.v ∧ (0 < x.j ∨ 0 = x.j ∧ 740 < x.i)) : W.Prior t i (.back c s) m := by
  subst hc
  have e1 : v % 2 = s := by have := hw.2.2; omega
  refine R.prior D (on_back hv h0 hw.2.1) hlt fun Db => ?_
  rw [e1] at Db
  exact ⟨hw, _, _, _, _, _, _, _, Db, rfl, h0, by simp, by simpa using hg⟩
theorem Right.prior_go (R : W.Right) (hw : (Wd.go c s).Ok k) (D : W.Do t i x j y e) (hc : t.1.val = c) (h0 : wp t = 1) (hv : v < W.sq (clu t)) (hg : v + 2 = 2 * m + s)
    (hlt : v + 1 < x.v ∨ v + 1 = x.v ∧ (0 < x.j ∨ 0 = x.j ∧ 731 < x.i)) : W.Prior t i (.go c s) m := by
  subst hc
  have e1 : v % 2 = s := by have := hw.2.2; omega
  refine R.prior D (on_go hv h0 hw.2.1) hlt fun Db => ?_
  rw [e1] at Db
  exact ⟨hw, _, _, _, _, _, _, _, Db, rfl, h0, by simp, by simpa using hg⟩
theorem Right.prior_asked (R : W.Right) (hw : (Wd.asked c s).Ok k) (D : W.Do t i x j y e) (hc : t.1.val = c) (h0 : wp t = 2) (hv : v < W.sq (clu t)) (hg : v = 2 * m + s)
    (hlt : v + 1 < x.v ∨ v + 1 = x.v ∧ (0 < x.j ∨ 0 = x.j ∧ 410 < x.i)) : W.Prior t i (.asked c s) m := by
  subst hc
  have e1 : v % 2 = s := by have := hw.2.2; omega
  refine R.prior D (on_asked hv h0 hw.2.1) hlt fun Db => ?_
  rw [e1] at Db
  exact ⟨hw, _, _, _, _, _, _, _, Db, rfl, h0, by simp, by simpa using hg⟩
theorem Right.prior_ans (R : W.Right) (hw : (Wd.ans c s).Ok k) (D : W.Do t i x j y e) (hc : t.1.val = c) {i1 : Nat} (h0 : wp t = 2 ∧ j' = steps k + 1 ∧ i1 = 563 ∨ wp t = 1 ∧ rk k t.1 = 0 ∧ j' = 0 ∧ i1 = 787 ∨ wp t = 0 ∧ j' = 0 ∧ i1 = 872 ∨ 4 ≤ wp t ∧ j' = 0 ∧ i1 = 1160 ∨ wp t = 3 ∧ ln t = el t ∧ rk k t.1 % 2 = 1 ∧ j' = steps k + 1 ∧ i1 = 1949)
    (hv : v < W.sq (clu t)) (hg : v + 2 = 2 * m + s) (hlt : v + 1 < x.v ∨ v + 1 = x.v ∧ j' = x.j ∧ i1 ≤ x.i) : W.Prior t i (.ans c s) m := by
  subst hc
  have e1 : v % 2 = s := by have := hw.2; omega
  obtain ⟨i2, hi, h⟩ := on_ans (c := t.1) (l := ln t) (W := el t) (a := W.ans (clu t)) hv h0
  refine R.prior D h (by omega) fun Db => ?_
  rw [e1] at Db
  exact ⟨hw, _, _, _, _, _, _, _, Db, rfl, by simp, by simpa using hg⟩
end World
end Lachesis.GemmListener

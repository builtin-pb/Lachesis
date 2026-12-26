import Kernels.SparseScores.Laws

/-! # What a returned wait has heard

Each returned wait of a barrier hears the arrivals of all its phases, by a path that every operation takes.
-/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

theorem lead_ext {k : KLaunch} {t u : Thread k} (h : Lead t) (h' : Lead u) (h1 : t.1.val = u.1.val) (h2 : wp t = wp u) : t = u :=
  thr_ext h1 h2 (by unfold Lead at h h'; rw [h, h', h1, h2])

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p g s : Nat} {x x' y0 : Entry} {r r' : Rec} {e e' a b q f i0 i1 : E} {w w' : Wd} {y y' : Ev Loc} {up : Upd}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H
set_option quotPrecheck false in
local notation "Waits" => Plan.wait (bars k d runs P ts H)

theorem cta_unit {b : Access Loc E .unit} (h : H.ev a = .unit i0 b) (hi : H.ev i0 = .own t (t, i) j y) (hf : b.fp = mb c o) : H.ctaOf a = c := by
  obtain ⟨_, _, _, _, _, hct, hcl, hsp, hh, -⟩ := id W.he
  have hs : H.space (sm c o) = .shared := by rw [hsp, sm_eq]; rfl
  have hho : H.home (sm c o) = c := by rw [hh, sm_eq]; rfl
  have hfp : mb c o = sm c o :: ((List.range 7).map fun j => sm c (o + (j + 1))) := by unfold mb by_; simp [List.range_succ_eq_map]
  have ht : H.thOf a = some t := by unfold thOf; rw [h]; simp only [hi]
  unfold ctaOf
  rw [ht, h]
  simp only [hf, hfp]
  rw [List.find?_cons_of_pos (by simpa using hs), Option.map_some, Option.getD_some, hho]

/-- **What the wait has heard**: an arrival of each seat of its phases. -/
theorem heard (hq : Waits w m q) (hj : j < m) (hp : p < w.mode.slots) : ∃ u xa a i0, w.At j p u xa ∧ Hit k d runs P ts H u xa w.off (w.mode.upd p) a i0 ∧ (12 ≤ wp u → Lead u) ∧ H.Before a q ∧ H.Obs a q ∧ H.BasePath a q := by
  obtain ⟨a, ha, hb, hsync⟩ := ((W.rules.good W.ha q).wait hq).reached j hj p hp
  obtain ⟨u, xa, i0, hw, hat, hh, -, hl⟩ := W.arr_upd ha
  refine ⟨u, xa, a, i0, hat, hh, hl, hb, ?_⟩
  obtain ⟨-, t, x, hwt, i, r, v, hs, -, hev⟩ := hq
  have hcq : H.ctaOf q = w.blk := by rw [W.cta_own hev]; exact hwt.2.1
  have hclq : H.cluOf q = w.blk := by rw [W.clu_own hev]; exact hwt.2.1
  have ne1 : ¬H.IsRestrictedFence q := not_restrictedFence_acc hev
  have unit_ {up : Upd} {v' : Val} {i : Nat} {y : Ev Loc} (ho : up.obj) (hi : H.ev i0 = .own u (u, i) 0 y) (he : H.ev a = .unit i0 (.signal (mb u.1 w.off) up v')) : H.Obs a q ∧ H.BasePath a q := by
    have hca : H.ctaOf a = w.blk := (W.cta_unit he hi rfl).trans hat.2.1
    have hs := hsync ⟨.inr ⟨by simp [ScopeIncludes, scope?, acc?, he, Access.signal, Op.scope?, cluOf, hca, hcq], by simp [ScopeIncludes, scope?, acc?, hev, Op.scope?, hca, hcq]⟩, by
      rw [proxy_own hev]; simp [Exec.proxy, he, Access.signal, Op.obj, Op.operand?, ho], fun _ _ => ⟨fun l => by simp [Exec.In, Exec.fp, he, hev, Access.signal, Ev.fp, hat.2.1, hwt.2.1], .inl (by simp [Exec.address, he, hev, hat.2.1, hwt.2.1])⟩⟩
    exact ⟨hs.1, hs.2.base (by rintro ⟨_, _, _, _, h⟩; rw [he] at h; cases h) ne1⟩
  generalize hup : w.mode.upd p = up at hh
  cases hh with
  | sig hs ha hi he => exact unit_ rfl hi he
  | com hs ha hi he => exact unit_ rfl hi he
  | own hs ha he =>
    have hca : H.ctaOf a = w.blk := (W.cta_own he).trans hat.2.1
    have he' := he; have hev' := hev
    rw [show u.1 = t.1 from Fin.ext (hat.2.1.trans hwt.2.1.symm)] at he'
    have hs := hsync (.of_acc he' hev' (.inr ⟨by simp [ScopeIncludes, scope?, acc?, he, Op.scope?, hca, hcq], by simp [ScopeIncludes, scope?, acc?, hev, Op.scope?, hca, hcq]⟩))
    exact ⟨hs.1, hs.2.base (not_restrictedFence_acc he) ne1⟩

/-! ## Who is heard at each kind of barrier -/

omit W in
theorem Hit.sig_ {n : Nat} (h : Hit k d runs P ts H t x o (.mb 0 (-(n : Nat))) a i0) (hn : 0 < n) : ∃ i v, Doo t x i 0 (.issue .bulkMb) i0 ∧ H.ev a = .unit i0 (.signal (mb t.1 o) (.mb 0 (-(n : Nat))) v) := by
  generalize hup : Upd.mb 0 (-(n : Nat)) = up at h
  cases h with
  | com => cases hup
  | own => simp at hup; omega
  | sig hs ha hi he => exact ⟨_, _, ⟨⟨_, hs⟩, hi⟩, he⟩

/-- An arrival of a thread's own. -/
theorem Hit.own_ {arr tx : Nat} (h : Hit k d runs P ts H t x o (.mb arr (tx : Nat)) a i0) (h0 : 0 < arr) (hw : wp t ≠ 15) : ∃ i y, Doo t x i 0 y a ∧ tcEv y = false := by
  generalize hup : Upd.mb arr (tx : Nat) = up at h
  cases h with
  | own hs ha he => exact ⟨_, _, ⟨⟨_, hs⟩, he⟩, rfl⟩
  | sig hs ha hi he => simp at hup; omega
  | com hs ha hi he =>
    cases W.st hs <;> try elsewhere ha
    all_goals exact (hw ‹_›).elim

/-- A commit's signal. -/
theorem Hit.com_ (h : Hit k d runs P ts H t x o (.mb 1 0) a i0) (hw : wp t = 15) (ho : 203592 ≤ o) : ∃ i v, Doo t x i 0 (.issue .commit) i0 ∧ H.ev a = .unit i0 (.signal (mb t.1 o) (.mb 1 0) v) := by
  generalize hup : Upd.mb 1 0 = up at h
  cases h with
  | com hs ha hi he => exact ⟨_, _, ⟨⟨_, hs⟩, hi⟩, he⟩
  | sig => cases hup
  | own hs ha he =>
    exfalso
    cases W.st hs <;> try elsewhere ha
    case t15 h => unfold T15 at h; rw [ha] at h; have := h.2.2.1; unfold qE at this; omega
    all_goals omega

/-- `t` tells of the queries' stage: its scales are turned. -/
theorem heard_q14 (hq : Waits (.qFull c s) m q) (hj : j < m) : ∃ u xa i a y, u.1.val = c ∧ wp u = 14 ∧ xa.ph = 1 ∧ xa.n = 128 * hd k c (3 * j + s) + 22 ∧ 3 * j + s < its k c ∧ Doo u xa i 0 y a ∧ tcEv y = false ∧ H.BasePath a q := by
  obtain ⟨u, xa, a, i0, ⟨hph, hc, hi, h⟩, hh, hl, -, -, hp⟩ := W.heard hq hj (p := 1) (by simp [Wd.mode, Mode.slots])
  obtain ⟨h1, h2, -⟩ : wp u = 14 ∧ xa.n = 128 * hd k c (3 * j + s) + 22 ∧ True := by rcases h with h | h | ⟨_, _, h⟩ <;> first | omega | exact ⟨h.1, h.2.1, trivial⟩
  obtain ⟨i, y, D, hy⟩ := Hit.own_ W (arr := 1) (tx := 0) hh Nat.one_pos (by omega)
  exact ⟨u, xa, i, a, y, hc, h1, hph, h2, hi, D, hy, hp⟩
/-- The copies of the queries (`b` = 0) and of the weights. -/
theorem heard_qcopy (hq : Waits (.qFull c s) m q) (hj : j < m) {b : Nat} (hb : b < 2) : ∃ u xa i i0 a v n, u.1.val = c ∧ wp u = 12 ∧ Lead u ∧ xa.ph = 1 ∧ xa.n = 128 * hd k c (3 * j + s) + 6 + b ∧ 3 * j + s < its k c ∧ Doo u xa i 0 (.issue .bulkMb) i0 ∧
    H.ev a = .unit i0 (.signal (mb c (qF s)) (.mb 0 (-(n : Nat))) v) ∧ H.BasePath a q := by
  obtain ⟨u, xa, a, i0, ⟨hph, hc, hi, h⟩, hh, hl, -, -, hp⟩ := W.heard hq hj (p := 2 + b) (by change _ < 4; omega)
  obtain ⟨h1, h2⟩ : wp u = 12 ∧ xa.n = 128 * hd k c (3 * j + s) + 6 + b := by rcases h with h | h | ⟨_, _, h⟩ <;> first | (exfalso; omega) | exact ⟨h.1, by omega⟩
  obtain ⟨n, hn, hup⟩ : ∃ n : Nat, 0 < n ∧ (Wd.qFull c s).mode.upd (2 + b) = .mb 0 (-(n : Nat)) := by
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    exacts [⟨16384, by decide, rfl⟩, ⟨256, by decide, rfl⟩]
  rw [hup] at hh
  obtain ⟨i, v, D, he⟩ := hh.sig_ hn
  exact ⟨u, xa, i, i0, a, v, n, hc, h1, hl (by omega), hph, h2, hi, D, by rw [hc] at he; exact he, hp⟩
theorem heard_s12 (hq : Waits (.qScale c s) m q) (hj : j < m) : ∃ u xa i a y, u.1.val = c ∧ wp u = 12 ∧ Lead u ∧ xa.ph = 1 ∧ xa.n = 128 * hd k c (3 * j + s) + 5 ∧ 3 * j + s < its k c ∧ Doo u xa i 0 y a ∧ tcEv y = false ∧ H.BasePath a q := by
  obtain ⟨u, xa, a, i0, ⟨hph, hc, hi, h1, h⟩, hh, hl, -, -, hp⟩ := W.heard hq hj (p := 0) (by simp [Wd.mode, Mode.slots])
  obtain ⟨i, y, D, hy⟩ := Hit.own_ W (arr := 1) (tx := 512) hh Nat.one_pos (by omega)
  exact ⟨u, xa, i, a, y, hc, h1, hl (by omega), hph, by omega, hi, D, hy, hp⟩
theorem heard_scopy (hq : Waits (.qScale c s) m q) (hj : j < m) : ∃ u xa i i0 a v n, u.1.val = c ∧ wp u = 12 ∧ Lead u ∧ xa.ph = 1 ∧ xa.n = 128 * hd k c (3 * j + s) + 4 ∧ 3 * j + s < its k c ∧ Doo u xa i 0 (.issue .bulkMb) i0 ∧
    H.ev a = .unit i0 (.signal (mb c (sfqF s)) (.mb 0 (-(n : Nat))) v) ∧ H.BasePath a q := by
  obtain ⟨u, xa, a, i0, ⟨hph, hc, hi, h1, h⟩, hh, hl, -, -, hp⟩ := W.heard hq hj (p := 1) (by simp [Wd.mode, Mode.slots])
  obtain ⟨i, v, D, he⟩ := Hit.sig_ (n := 512) hh (by decide)
  exact ⟨u, xa, i, i0, a, v, 512, hc, h1, hl (by omega), hph, by omega, hi, D, by rw [hc] at he; exact he, hp⟩
/-- Each thread that scores has let the stage go. -/
theorem heard_free (hq : Waits (.qFree c s) m q) (hj : j < m) (hu : u.1.val = c) (hw : wp u < 12) : ∃ xa i a y, xa.ph = 1 ∧ xa.n = 128 * tl k c (3 * j + s) + 1 ∧ 3 * j + s < its k c ∧ Doo u xa i 0 y a ∧ tcEv y = false ∧ H.BasePath a q := by
  have h9 : wp u = u.2.val / 32 := rfl
  obtain ⟨u', xa, a, i0, ⟨hph, hc, hi, h⟩, hh, hl, -, -, hp⟩ := W.heard hq hj (p := 1 + u.2.val) (by change _ < 385; omega)
  obtain ⟨h1, h2, h3⟩ : wp u' < 12 ∧ xa.n = 128 * tl k c (3 * j + s) + 1 ∧ u'.2.val = u.2.val := by rcases h with h | h <;> omega
  obtain rfl : u' = u := Prod.ext (Fin.ext (hc.trans hu.symm)) (Fin.ext h3)
  have hup : (Wd.qFree c s).mode.upd (1 + u'.2.val) = .mb 1 (0 : Nat) := by simp only [Wd.mode, Mode.upd]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  rw [hup] at hh
  obtain ⟨i, y, D, hy⟩ := Hit.own_ W hh Nat.one_pos (by omega)
  exact ⟨xa, i, a, y, hph, h2, hi, D, hy, hp⟩
/-- The keys' stage: the arrivals of warps 13 (`b` = 0) and 14. -/
theorem heard_kown (hq : Waits (.kFull c s) m q) (hj : j < m) {b : Nat} (hb : b < 2) : ∃ u xa i i' a y, u.1.val = c ∧ wp u = 13 + b ∧ Lead u ∧ xa.ph = 1 ∧ i' < its k c ∧ Of k c i' (3 * j + s) ∧ xa.n = 128 * sj i' (3 * j + s) + 7 + 15 * b ∧ Doo u xa i 0 y a ∧ tcEv y = false ∧ H.BasePath a q := by
  obtain ⟨u, xa, a, i0, ⟨hph, hc, i', hi, ho, h⟩, hh, hl, -, -, hp⟩ := W.heard hq hj (p := b) (by change _ < 5; omega)
  obtain ⟨h1, h2⟩ : wp u = 13 + b ∧ xa.n = 128 * sj i' (3 * j + s) + 7 + 15 * b := by rcases h with h | h | ⟨_, _, h⟩ <;> omega
  obtain ⟨tx, hup⟩ : ∃ tx : Nat, (Wd.kFull c s).mode.upd b = .mb 1 (tx : Nat) := by
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    exacts [⟨49152, rfl⟩, ⟨0, rfl⟩]
  rw [hup] at hh
  obtain ⟨i, y, D, hy⟩ := Hit.own_ W hh Nat.one_pos (by omega)
  exact ⟨u, xa, i, i', a, y, hc, h1, hl (by omega), hph, hi, ho, h2, D, hy, hp⟩
theorem heard_kcopy (hq : Waits (.kFull c s) m q) (hj : j < m) {b : Nat} (hb : b < 3) : ∃ u xa i i' i0 a v n, u.1.val = c ∧ wp u = 13 ∧ Lead u ∧ xa.ph = 1 ∧ i' < its k c ∧ Of k c i' (3 * j + s) ∧ xa.n = 128 * sj i' (3 * j + s) + 4 + b ∧ Doo u xa i 0 (.issue .bulkMb) i0 ∧
    H.ev a = .unit i0 (.signal (mb c (kvF s)) (.mb 0 (-(n : Nat))) v) ∧ H.BasePath a q := by
  obtain ⟨u, xa, a, i0, ⟨hph, hc, i', hi, ho, h⟩, hh, hl, -, -, hp⟩ := W.heard hq hj (p := 2 + b) (by change _ < 5; omega)
  obtain ⟨h1, h2⟩ : wp u = 13 ∧ xa.n = 128 * sj i' (3 * j + s) + 4 + b := by rcases h with h | h | ⟨_, _, h⟩ <;> omega
  have hup : (Wd.kFull c s).mode.upd (2 + b) = .mb 0 (-((16384 : Nat) : Int)) := by
    obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    all_goals rfl
  rw [hup] at hh
  obtain ⟨i, v, D, he⟩ := hh.sig_ (by decide)
  exact ⟨u, xa, i, i', i0, a, v, 16384, hc, h1, hl (by omega), hph, hi, ho, h2, D, by rw [hc] at he; exact he, hp⟩
theorem heard_ks12 (hq : Waits (.kScale c s) m q) (hj : j < m) : ∃ u xa i i' a y, u.1.val = c ∧ wp u = 12 ∧ Lead u ∧ xa.ph = 1 ∧ i' < its k c ∧ Of k c i' (3 * j + s) ∧ xa.n = 128 * sj i' (3 * j + s) + 7 ∧ Doo u xa i 0 y a ∧ tcEv y = false ∧ H.BasePath a q := by
  obtain ⟨u, xa, a, i0, ⟨hph, hc, i', hi, ho, h1, h⟩, hh, hl, -, -, hp⟩ := W.heard hq hj (p := 0) (by simp [Wd.mode, Mode.slots])
  obtain ⟨i, y, D, hy⟩ := Hit.own_ W (arr := 1) (tx := 1536) hh Nat.one_pos (by omega)
  exact ⟨u, xa, i, i', a, y, hc, h1, hl (by omega), hph, hi, ho, by rcases h with h | ⟨_, _, h⟩ <;> omega, D, hy, hp⟩
theorem heard_kscopy (hq : Waits (.kScale c s) m q) (hj : j < m) {b : Nat} (hb : b < 3) : ∃ u xa i i' i0 a v n, u.1.val = c ∧ wp u = 12 ∧ Lead u ∧ xa.ph = 1 ∧ i' < its k c ∧ Of k c i' (3 * j + s) ∧ xa.n = 128 * sj i' (3 * j + s) + 4 + b ∧ Doo u xa i 0 (.issue .bulkMb) i0 ∧
    H.ev a = .unit i0 (.signal (mb c (sfkF s)) (.mb 0 (-(n : Nat))) v) ∧ H.BasePath a q := by
  obtain ⟨u, xa, a, i0, ⟨hph, hc, i', hi, ho, h1, h⟩, hh, hl, -, -, hp⟩ := W.heard hq hj (p := 1 + b) (by change _ < 4; omega)
  have hup : (Wd.kScale c s).mode.upd (1 + b) = .mb 0 (-((512 : Nat) : Int)) := by
    obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    all_goals rfl
  rw [hup] at hh
  obtain ⟨i, v, D, he⟩ := hh.sig_ (by decide)
  exact ⟨u, xa, i, i', i0, a, v, 512, hc, h1, hl (by omega), hph, hi, ho, by rcases h with h | ⟨_, _, h⟩ <;> omega, D, by rw [hc] at he; exact he, hp⟩
theorem heard_kfree (hq : Waits (.kFree c s) m q) (hj : j < m) : ∃ u xa i i' i0 a v, u.1.val = c ∧ wp u = 15 ∧ Lead u ∧ xa.ph = 1 ∧ i' < its k c ∧ Of k c i' (3 * j + s) ∧ xa.n = 128 * sj i' (3 * j + s) + 31 ∧ Doo u xa i 0 (.issue .commit) i0 ∧
    H.ev a = .unit i0 (.signal (mb c (kvE s)) (.mb 1 0) v) ∧ H.Obs a q ∧ H.BasePath a q := by
  obtain ⟨u, xa, a, i0, ⟨hph, hc, i', hi, ho, h1, h2, -⟩, hh, hl, -, hob, hp⟩ := W.heard hq hj (p := 0) Nat.one_pos
  obtain ⟨i, v, D, he⟩ := Hit.com_ W hh h1 (by simp only [Wd.off, kvE]; omega)
  exact ⟨u, xa, i, i', i0, a, v, hc, h1, hl (by omega), hph, hi, ho, h2, D, by rw [hc] at he; exact he, hob, hp⟩
theorem heard_sum (hq : Waits (.sFull c g) m q) (hj : j < m) : ∃ u xa i i' i0 a v, u.1.val = c ∧ wp u = 15 ∧ Lead u ∧ xa.ph = 1 ∧ i' < its k c ∧ Of k c i' j ∧ xa.n = 128 * sj i' j + 10 * g + 10 ∧ Doo u xa i 0 (.issue .commit) i0 ∧
    H.ev a = .unit i0 (.signal (mb c (tF g)) (.mb 1 0) v) ∧ H.Obs a q ∧ H.BasePath a q := by
  obtain ⟨u, xa, a, i0, ⟨hph, hc, i', hi, ho, h1, h2, -⟩, hh, hl, -, hob, hp⟩ := W.heard hq hj (p := 0) Nat.one_pos
  obtain ⟨i, v, D, he⟩ := Hit.com_ W hh h1 (by simp only [Wd.off, tF]; omega)
  exact ⟨u, xa, i, i', i0, a, v, hc, h1, hl (by omega), hph, hi, ho, h2, D, by rw [hc] at he; exact he, hob, hp⟩
theorem heard_read (hq : Waits (.sFree c g) m q) (hj : j < m) (hu : u.1.val = c) (hw : wp u < 12) (hg : wp u / 4 = g) : ∃ xa i i' a y, xa.ph = 1 ∧ i' < its k c ∧ Of k c i' j ∧ xa.n = 128 * sj i' j + 21 ∧ Doo u xa i 0 y a ∧ tcEv y = false ∧ H.Obs a q ∧ H.BasePath a q := by
  have h9 : wp u = u.2.val / 32 := rfl
  obtain ⟨u', xa, a, i0, ⟨hph, hc, i', hi, ho, h1, h2, h3, h4⟩, hh, hl, -, hob, hp⟩ := W.heard hq hj (p := u.2.val - 128 * g) (by change _ < 128; omega)
  have h9' : wp u' = u'.2.val / 32 := rfl
  obtain rfl : u' = u := Prod.ext (Fin.ext (hc.trans hu.symm)) (Fin.ext (by omega))
  have hup : (Wd.sFree c g).mode.upd (u'.2.val - 128 * g) = .mb 1 (0 : Nat) := by
    simp only [Wd.mode, Mode.upd]; split
    · rfl
    · rw [ite_eq_left (by omega)]; rfl
  rw [hup] at hh
  obtain ⟨i, y, D, hy⟩ := Hit.own_ W hh Nat.one_pos (by omega)
  exact ⟨xa, i, i', a, y, hph, hi, ho, h3, D, hy, hob, hp⟩
end Play
end Lachesis.SparseScores.Pf

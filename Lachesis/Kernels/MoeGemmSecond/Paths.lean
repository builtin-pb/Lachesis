import Kernels.MoeGemmSecond.Laws

/-! # What a returned wait has heard

Each returned wait of a barrier hears the arrivals of all its phases, by a path that every operation takes, but for the arrival of the pair's second block at `full`, whose scope is its own block.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

/-- Event `e` is `y`, of stage `j` of the `i`-th record of thread `t`, entry `x`'s. -/
structure Do (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) {E : Type} (H : Exec (ids (Thread k) Nat Nat Loc) E) (t : Thread k) (x : Entry) (i j : Nat) (y : Ev Loc) (e : E) : Prop where
  seen : ∃ r, Seen k d runs P ts t i x r
  ev : H.ev e = .own t (t, i) j y

/-- Whether an event is one of Tensor Memory's instructions, which causality does not order with others. -/
def tcEv : Ev Loc → Bool
  | .issue c => c.tcgen05
  | .asyncWait (.tc _) | .fence .tcBefore | .fence .tcAfter => true
  | .acc ⟨_, .rmw _ u _ _⟩ => (u matches .alloc .. | .dealloc .. | .relinquish _)
  | _ => false
theorem Do.tc {k : KLaunch} {d : KDecoded} {runs P : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {t : Thread k} {x : Entry} {i j : Nat} {y : Ev Loc} {e : E} (D : Do k d runs P ts H t x i j y e) : H.tcgen05 e = tcEv y := by
  unfold tcgen05; rw [D.ev]
  cases y with
  | acc a => obtain ⟨fp, op⟩ := a; cases op <;> first | rfl | (rename_i u _ _; cases u <;> rfl)
  | asyncWait w => cases w <;> rfl
  | fence f => cases f <;> rfl
  | _ => rfl

/-- An entry's time in its thread. -/
abbrev Entry.at_ (k : KLaunch) (c : Nat) (x : Entry) : Nat := x.key (past k c)

theorem thr_ext {k : KLaunch} {t u : Thread k} (h1 : t.1.val = u.1.val) (h2 : wp t = wp u) (h3 : ln t = ln u) : t = u := by
  have a : t.2.val / 32 = u.2.val / 32 := h2
  have b : t.2.val % 32 = u.2.val % 32 := h3
  exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c o m n p : Nat} {x x' : Entry} {r r' : Rec} {e e' a b q i0 i1 : E} {w w' : Wd} {y y' : Ev Loc} {s : Scope}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H
set_option quotPrecheck false in
local notation "Waits" => Plan.wait (bars k d runs P ts H)

/-- What an ordinary event does before another of its thread. -/
theorem path (D : Doo t x i j y e) (D' : Doo t x' i' j' y' e') (h : i < i' ∨ i = i' ∧ j < j') (a : tcEv y = false := by rfl) (b : tcEv y' = false := by rfl) : H.BasePath e e' :=
  W.po_path D.ev D'.ev h (D.tc.trans a) (D'.tc.trans b)

theorem idx (D : Doo t x i j y e) (D' : Doo t x' i' j' y' e') : i < i' ↔ x.at_ k t.1 < x'.at_ k t.1 := by
  obtain ⟨⟨_, h⟩, -⟩ := D; obtain ⟨⟨_, h'⟩, -⟩ := D'; exact W.lt_iff h h'

/-- An entry of the plan before one that has an event has its own, `y` being what its record holds. -/
theorem earlier (D : Doo t x i j y e) (hx : x' ∈ plan t) (hlt : x'.at_ k t.1 < x.at_ k t.1) (h : ∀ r', Is k d t x' r' → (r'.own[j']?).bind (·[p]?) = some y') : ∃ i' e', i' < i ∧ Doo t x' i' j' y' e' := by
  obtain ⟨⟨_, hs⟩, hev⟩ := D
  obtain ⟨i', r', hi, hs'⟩ := W.past_ hs hx hlt
  obtain ⟨e', he'⟩ := W.there hs' hev (.inl hi) (h r' hs'.is)
  exact ⟨i', e', hi, ⟨_, hs'⟩, he'⟩

theorem fence_ (D : Doo t x i j y e) {f : Fence} (hx : x' ∈ plan t) (ha : x'.act = .fence f) (hlt : x'.at_ k t.1 < x.at_ k t.1) : ∃ i' e', i' < i ∧ Doo t x' i' 0 (.fence f) e' :=
  W.earlier D hx hlt (j' := 0) (p := 0) fun r' h => by unfold Is at h; rw [ha] at h; cases h; rfl

/-- A wait earlier in the thread, by the barrier. -/
theorem waited (D : Doo t x i j y e) (hw : w.Ok) (hc : t.1.val = w.blk) (hl : wp t = 0 → ln t = Elected k t.1 (wp t)) (hd : w.Due m t) (hx : ∀ x' : Entry, x'.ph = 1 → x'.n = 64 * w.step m + w.skew → x'.at_ k t.1 < x.at_ k t.1) :
    ∃ q iq xq s v, Waits w m q ∧ iq < i ∧ xq.ph = 1 ∧ xq.n = 64 * w.step m + w.skew ∧ Doo t xq iq 1 (.acc ⟨mb t.1 w.off, .read (.strong .acquire s) (.wait (.parity (odd m))) v⟩) q := by
  obtain ⟨xq, hy, s, ha, hwt, hn⟩ := W.wait_entry hw hl hc hd
  obtain ⟨⟨_, hs⟩, hev⟩ := D
  obtain ⟨q, iq, v, hq, hi, hsq, hev', -⟩ := W.prior hw hy ha hwt hs hev (hx xq hwt.1 hn)
  exact ⟨q, iq, xq, s, v, hq, hi, hwt.1, hn, hsq, hev'⟩

omit W in
theorem _root_.Lachesis.MoeGemmSecond.Play.Hit.do_ {o' : Nat} {up : Upd} (h : Hit k d runs P ts H t x c o' up e i0) : ∃ i y, Doo t x i 0 y i0 := by
  obtain ⟨i, r, y, hs, hi⟩ := h.src; exact ⟨i, y, ⟨r, hs⟩, hi⟩

/-- The scope of a wait on a barrier by its kind. -/
theorem wait_ev (hq : Waits w m q) : w.Ok ∧ ∃ t x i s v, w.Wt m t x ∧ Doo t x i 1 (.acc ⟨mb w.blk w.off, .read (.strong .acquire s) (.wait (.parity (odd m))) v⟩) q ∧
    (s = .cluster ∨ s = .cta ∧ ((∃ c s', w = .sf c s') ∨ (∃ c a, w = .tfull c a) ∨ ∃ c s', w = .empty c s' ∧ c % 2 = 1 ∧ x.n = 64 * (16 * its k c + s'))) := by
  obtain ⟨hw, t, x, s, hwt, i, r, v, hs, ha, hev⟩ := hq
  refine ⟨hw, t, x, i, s, v, hwt, ⟨⟨r, hs⟩, by rw [← hwt.2.1]; exact hev⟩, ?_⟩
  obtain ⟨hph, hc, h⟩ := hwt
  cases stands _ _ _ _ hs.mem with
  | s0 _ _ g hg h' => unfold B0 at h'; rw [ha] at h'; exact .inl h'.2.2.2.2
  | s1 _ _ g hg h' => unfold B1 at h'; rw [ha] at h'; exact .inl (h'.2.elim (·.2.2.2.2) (·.2.2.2))
  | s2 hw2 g hg h' =>
    unfold B2 at h'; rw [ha] at h'
    refine .inr ⟨h'.2.2.2.2, ?_⟩
    cases w <;> simp only at h <;> first | exact .inl ⟨_, _, rfl⟩ | omega
  | s3 hw3 r hr h' =>
    unfold B3 at h'; rw [ha] at h'
    refine .inr ⟨h'.2.2.2.2.2, ?_⟩
    cases w <;> simp only at h <;> first | exact .inr (.inl ⟨_, _, rfl⟩) | omega
  | d0 hw0 _ hc1 i hi h' =>
    subst h'; injection ha with h1 h2 h3; subst h3
    cases w <;> simp only [Wd.blk, Wd.Ok] at h hc hw <;> first | (exfalso; omega) | skip
    exact .inr ⟨rfl, .inr (.inr ⟨_, _, rfl, by omega, by simp only [hc] at h ⊢; omega⟩)⟩
  | d1 _ _ _ h' => subst h'; injection ha with h1 h2 h3; exact .inl h3.symm
  | start h' => unfold BS at h'; rw [ha] at h'; exact h'.2.elim
  | fin h' => unfold BF at h'; rw [ha] at h'; exact h'.2.elim
  | elect _ h' | ptr _ h' => subst h'; cases ha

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
theorem heard (hq : Waits w m q) (hj : j < m) (hp : p < w.mode.slots) : ∃ u xa a i0, w.At j p u xa ∧ Hit k d runs P ts H u xa w.blk w.off (w.mode.upd p) a i0 ∧ (wp u ≤ 1 → ln u = Elected k u.1 (wp u)) ∧ H.Before a q ∧
    ((∀ L s, w = .full L s → p ≠ 1) → H.Obs a q ∧ H.BasePath a q) := by
  obtain ⟨a, ha, hb, hsync⟩ := ((W.rules.good W.ha q).wait hq).reached j hj p hp
  obtain ⟨u, xa, i0, hw, hat, hh, -, hl⟩ := W.arr_upd ha
  refine ⟨u, xa, a, i0, hat, hh, hl, hb, fun hf => ?_⟩
  obtain ⟨-, t, x, i, s, v, hwt, ⟨-, hev⟩, hsc⟩ := W.wait_ev hq
  have hcq : H.ctaOf q = w.blk := by rw [W.cta_own hev]; exact hwt.2.1
  have hclq : H.cluOf q = ld w.blk := by rw [W.clu_own hev, ← hwt.2.1]
  have ne1 : ¬H.IsRestrictedFence q := not_restrictedFence_acc hev
  have hld := Wd.At.ld hw hat
  obtain ⟨_, _, _, _, _, _, hclu, -⟩ := id W.he
  -- a signal, and an arrival whose scope takes the waiting thread in
  have unit_ {up : Upd} {v' : Val} {i : Nat} {y : Ev Loc} (ho : up.obj) (hi : H.ev i0 = .own u (u, i) 0 y) (he : H.ev a = .unit i0 (.signal (mb w.blk w.off) up v')) : H.Obs a q ∧ H.BasePath a q := by
    have hca : H.ctaOf a = w.blk := W.cta_unit he hi rfl
    have hs := hsync ⟨.inr ⟨by simp [ScopeIncludes, scope?, acc?, he, Access.signal, Op.scope?, cluOf, hca, hcq], by rcases hsc with rfl | ⟨rfl, -⟩ <;> simp [ScopeIncludes, scope?, acc?, hev, Op.scope?, cluOf, hca, hcq]⟩, by
      rw [proxy_own hev]; simp [Exec.proxy, he, Access.signal, Op.obj, Op.operand?, ho], fun _ _ => ⟨fun l => by simp [Exec.In, Exec.fp, he, hev, Access.signal, Ev.fp], .inl (by simp [Exec.address, he, hev])⟩⟩
    exact ⟨hs.1, hs.2.base (by rintro ⟨_, _, _, _, h⟩; rw [he] at h; cases h) ne1⟩
  generalize hup : w.mode.upd p = up at hh
  cases hh with
  | sig hs ha hi he => exact unit_ rfl hi he
  | com hs ha hc hi he => exact unit_ rfl hi he
  | @own i r e tx s' v hs ha he =>
    have hca := W.cta_own he
    have h01 : (s' = .cta ∧ wp u = 0 ∧ (xa.n % 64 = 4 ∨ xa.n % 64 = 7)) ∨ s' = .cluster ∧ wp u ≠ 1 := by
      cases stands _ _ _ _ hs.mem with
      | s0 h0 _ _ _ h => unfold B0 at h; rw [ha] at h; exact .inl ⟨h.2.1, h0, by have := h.2.2; omega⟩
      | s1 _ _ _ _ h => unfold B1 at h; rw [ha] at h; exact h.2.elim
      | s2 h0 _ _ h => unfold B2 at h; rw [ha] at h; exact .inr ⟨h.2.2.2.2.2, by omega⟩
      | s3 h0 _ _ h => unfold B3 at h; rw [ha] at h; exact .inr ⟨h.2.2.2.2.2.2, by omega⟩
      | start h => unfold BS at h; rw [ha] at h; exact h.2.elim
      | fin h => unfold BF at h; rw [ha] at h; exact h.2.elim
      | elect _ h | d0 _ _ _ _ _ h | d1 _ _ _ h | ptr _ h => rw [h] at ha; cases ha
    have key : s' = .cluster ∨ s' = .cta ∧ u.1.val = w.blk := by
      obtain ⟨-, hat⟩ := hat
      rcases h01 with ⟨h, h0, h7⟩ | ⟨h, -⟩
      · refine .inr ⟨h, ?_⟩
        cases w <;> simp only [Wd.blk, Wd.Ok] at hw hat ⊢ <;> try omega
        have := hf _ _ rfl; unfold ld at hat; obtain ⟨h1, h2 | h2 | ⟨_, _, h2⟩⟩ := hat <;> omega
      · exact .inl h
    have key' : s = .cta → u.1.val = w.blk := fun h => by
      obtain ⟨-, hat⟩ := hat
      rcases hsc with h' | ⟨-, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl, -⟩⟩
      · rw [h] at h'; cases h'
      all_goals simp only [Wd.blk] at hat ⊢; omega
    have hs := hsync (.of_acc he hev (.inr ⟨?_, ?_⟩))
    · exact ⟨hs.1, hs.2.base (not_restrictedFence_acc he) ne1⟩
    · rcases key with rfl | ⟨rfl, hc⟩ <;> simp [ScopeIncludes, scope?, acc?, he, Op.scope?, W.clu_own he, hclq, hld, hca, hcq, *]
    · rcases hsc with rfl | ⟨rfl, h⟩
      · simp [ScopeIncludes, scope?, acc?, hev, Op.scope?, W.clu_own he, hclq, hld]
      · simp [ScopeIncludes, scope?, acc?, hev, Op.scope?, hca, hcq, key' rfl]

/-! ## Who is heard at each kind of barrier -/

/-- Thread `t` is the lane of its warp that does what one lane does. -/
def _root_.Lachesis.MoeGemmSecond.Lead (t : Thread k) : Prop := ln t = Elected k t.1 (wp t)

theorem lead_ext (h : Lead t) (h' : Lead u) (h1 : t.1.val = u.1.val) (h2 : wp t = wp u) : t = u :=
  thr_ext h1 h2 (by unfold Lead at h h'; rw [h, h', h1, h2])

omit W in
theorem _root_.Lachesis.MoeGemmSecond.Play.Hit.com_ (h : Hit k d runs P ts H t x c o (.mb 1 0) a i0) (hw : wp t = 1) : ∃ i v, Doo t x i 0 (.issue .commit) i0 ∧ H.ev a = .unit i0 (.signal (mb c o) (.mb 1 0) v) := by
  generalize hup : Upd.mb 1 0 = up at h
  cases h with
  | com hs ha hc hi he => exact ⟨_, _, ⟨⟨_, hs⟩, hi⟩, he⟩
  | sig => cases hup
  | own hs ha he =>
    exfalso
    cases stands _ _ _ _ hs.mem with
    | s1 _ _ _ _ h => unfold B1 at h; rw [ha] at h; exact h.2.elim
    | start h => unfold BS at h; rw [ha] at h; exact h.2.elim
    | fin h => unfold BF at h; rw [ha] at h; exact h.2.elim
    | d1 _ _ _ h => rw [h] at ha; cases ha
    | s0 | s2 | s3 | elect | d0 | ptr => omega

theorem heard_empty {s : Nat} (hq : Waits (.empty c s) m q) (hj : j < m) : ∃ u xa i i0 a v, u.1.val = ld c ∧ wp u = 1 ∧ Lead u ∧ xa.ph = 1 ∧ xa.n = 64 * (8 * j + s) + 18 ∧ 8 * j + s < 16 * its k c ∧ Doo u xa i 0 (.issue .commit) i0 ∧
    H.ev a = .unit i0 (.signal (mb c (emptyAt s)) (.mb 1 0) v) ∧ H.Obs a q ∧ H.BasePath a q := by
  obtain ⟨u, xa, a, i0, ⟨hph, h1, h2, h3, h4, -⟩, hh, hl, -, h5⟩ := W.heard hq hj (p := 0) Nat.one_pos
  obtain ⟨i, v, hd, ha⟩ := hh.com_ h2
  obtain ⟨h6, h7⟩ := h5 nofun
  have hlt := (W.hit_lt hh).1
  unfold len at hlt; rw [ite_eq_left (by omega), show its k u.1 = its k c by unfold its; rw [h1]] at hlt
  exact ⟨u, xa, i, i0, a, v, by unfold ld at h1 ⊢; omega, h2, hl (by omega), hph, h4, by omega, hd, ha, h6, h7⟩

theorem heard_tfull {s : Nat} (hq : Waits (.tfull c s) m q) (hj : j < m) : ∃ u xa i i0 a v, u.1.val = ld c ∧ wp u = 1 ∧ Lead u ∧ xa.ph = 1 ∧ xa.n = 64 * (16 * (2 * j + s) + 15) + 20 ∧ Doo u xa i 0 (.issue .commit) i0 ∧
    H.ev a = .unit i0 (.signal (mb c (tfullAt s)) (.mb 1 0) v) ∧ H.BasePath a q := by
  obtain ⟨u, xa, a, i0, ⟨hph, h1, h2, h3, h4, -⟩, hh, hl, -, h5⟩ := W.heard hq hj (p := 0) Nat.one_pos
  obtain ⟨i, v, hd, ha⟩ := hh.com_ h2
  exact ⟨u, xa, i, i0, a, v, by unfold ld at h1 ⊢; omega, h2, hl (by omega), hph, h4, hd, ha, (h5 nofun).2⟩

omit W in
theorem _root_.Lachesis.MoeGemmSecond.Play.Hit.own_ {arr tx : Nat} (h : Hit k d runs P ts H t x c o (.mb arr (tx : Nat)) a i0) (hw : wp t ≠ 1) (h0 : wp t = 0 → x.n % 64 = 4 ∨ x.n % 64 = 7) : a = i0 ∧ ∃ i s v, Doo t x i 0 (.acc ⟨mb c o, .rmw (.strong (.relaxed, .release) s) (.mb 1 (tx : Nat)) (some .ret) v⟩) a := by
  generalize hup : Upd.mb arr (tx : Nat) = up at h
  have h3 {i : Nat} {r : Rec} (hs : Seen k d runs P ts t i x r) (ha : (∃ o, x.act = .commit o) ∨ ∃ n o0 f0, x.act = .load n o0 c o f0) : False := by
    cases stands _ _ _ _ hs.mem with
    | s0 h1 _ g hg h =>
      unfold B0 at h; rcases ha with ⟨_, ha⟩ | ⟨_, _, _, ha⟩ <;> rw [ha] at h <;> simp only at h
      · exact h.2
      · have := h0 h1; rcases h.2 with h | h | h | h <;> have := h.1 <;> omega
    | s1 h => omega
    | s2 _ _ _ h => unfold B2 at h; rcases ha with ⟨_, ha⟩ | ⟨_, _, _, ha⟩ <;> rw [ha] at h <;> exact h.2.elim
    | s3 _ _ _ h => unfold B3 at h; rcases ha with ⟨_, ha⟩ | ⟨_, _, _, ha⟩ <;> rw [ha] at h <;> exact h.2.elim
    | start h => unfold BS at h; rcases ha with ⟨_, ha⟩ | ⟨_, _, _, ha⟩ <;> rw [ha] at h <;> exact h.2.elim
    | fin h => unfold BF at h; rcases ha with ⟨_, ha⟩ | ⟨_, _, _, ha⟩ <;> rw [ha] at h <;> exact h.2.elim
    | elect _ h | d0 _ _ _ _ _ h | d1 _ _ _ h | ptr _ h => rw [h] at ha; rcases ha with ⟨_, ha⟩ | ⟨_, _, _, ha⟩ <;> cases ha
  cases h with
  | com hs ha => exact (h3 hs (.inl ⟨_, ha⟩)).elim
  | sig hs ha => exact (h3 hs (.inr ⟨_, _, _, ha⟩)).elim
  | own hs ha he => cases hup; exact ⟨rfl, _, _, _, ⟨⟨_, hs⟩, he⟩⟩

omit W in
theorem _root_.Lachesis.MoeGemmSecond.Play.Hit.sig_ {n : Nat} (h : Hit k d runs P ts H t x c o (.mb 0 (-(n : Nat))) a i0) : ∃ i v, Doo t x i 0 (.issue .bulkMb) i0 ∧ H.ev a = .unit i0 (.signal (mb c o) (.mb 0 (-(n : Nat))) v) := by
  generalize hup : Upd.mb 0 (-(n : Nat)) = up at h
  cases h with
  | com => cases hup
  | own => cases hup
  | sig hs ha hi he => exact ⟨_, _, ⟨⟨_, hs⟩, hi⟩, he⟩

theorem heard_turn {L s : Nat} (hq : Waits (.full L s) m q) (hj : j < m) (hL : ld u.1 = L) (hw : wp u = 2) : ∃ xa i a y, xa.ph = 1 ∧ xa.n = 64 * (8 * j + s) + 14 ∧ Doo u xa i 0 y a ∧ tcEv y = false ∧ H.BasePath a q := by
  have hln : ln u < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨u', xa, a, i0, ⟨hph, h1, h⟩, hh, hl, -, h5⟩ := W.heard hq hj (p := 2 + 32 * (u.1.val % 2) + ln u) (by change _ < 70; omega)
  obtain ⟨h2, h3, h4⟩ : wp u' = 2 ∧ xa.n = 64 * (8 * j + s) + 14 ∧ 2 + 32 * (u.1.val % 2) + ln u = 2 + 32 * (u'.1.val % 2) + ln u' := by
    rcases h with h | h | ⟨_, _, h⟩
    · omega
    · exact h
    · omega
  clear h
  have hln' : ln u' < 32 := Nat.mod_lt _ (by decide)
  have e1 : u'.1.val = u.1.val := by unfold ld at h1 hL; omega
  have e2 : ln u' = ln u := by omega
  have e3 : u' = u := thr_ext e1 (h2.trans hw.symm) e2
  subst e3
  have hup : (Wd.full L s).mode.upd (2 + 32 * (u'.1.val % 2) + ln u') = .mb 1 (0 : Nat) := by simp only [Wd.mode, Mode.upd]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  rw [hup] at hh
  obtain ⟨rfl, i, s', v, hd⟩ := hh.own_ (by omega) (by omega)
  exact ⟨xa, i, a, _, hph, h3, hd, rfl, (h5 fun _ _ _ => by omega).2⟩

theorem heard_tile {L s : Nat} (hq : Waits (.full L s) m q) (hj : j < m) (hL : ld u.1 = L) (hw : wp u = 0) (hu : Lead u) {b : Nat} (hb : b < 2) : ∃ xa i i0 a v n, xa.ph = 1 ∧ xa.n = 64 * (8 * j + s) + 5 + b ∧ Doo u xa i 0 (.issue .bulkMb) i0 ∧
    H.ev a = .unit i0 (.signal (mb L (fullAt s)) (.mb 0 (-(n : Nat))) v) ∧ H.BasePath a q := by
  obtain ⟨u', xa, a, i0, ⟨hph, h1, h⟩, hh, hl, -, h5⟩ := W.heard hq hj (p := 66 + 2 * (u.1.val % 2) + b) (by change _ < 70; omega)
  have hln : ln u' < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨b', h2, h3, h4, h6⟩ : ∃ j' < 2, wp u' = 0 ∧ xa.n = 64 * (8 * j + s) + 5 + j' ∧ 66 + 2 * (u.1.val % 2) + b = 66 + 2 * (u'.1.val % 2) + j' := by
    rcases h with h | h | h
    · omega
    · omega
    · exact h
  clear h
  have e1 : u'.1.val = u.1.val := by unfold ld at h1 hL; omega
  have e3 : u' = u := W.lead_ext (hl (by omega)) hu e1 (h3.trans hw.symm)
  subst e3
  obtain rfl : b' = b := by omega
  have hup : (Wd.full L s).mode.upd (66 + 2 * (u'.1.val % 2) + b') = .mb 0 (-((8192 * (1 + b') : Nat) : Int)) := by
    obtain rfl | rfl : b' = 0 ∨ b' = 1 := by omega
    all_goals rcases Nat.mod_two_eq_zero_or_one u'.1.val with h | h <;> rw [h] <;> rfl
  rw [hup] at hh
  obtain ⟨i, v, hd, ha⟩ := hh.sig_
  exact ⟨xa, i, i0, a, v, _, hph, h4, hd, ha, (h5 fun _ _ _ => by omega).2⟩

theorem heard_open {s : Nat} (hq : Waits (.sf c s) m q) (hj : j < m) (hc : u.1.val = c) (hw : wp u = 0) (hu : Lead u) : ∃ xa i a y, xa.ph = 1 ∧ xa.n = 64 * (8 * j + s) + 4 ∧ Doo u xa i 0 y a ∧ tcEv y = false ∧ H.BasePath a q := by
  obtain ⟨u', xa, a, i0, ⟨hph, h1, h2, h⟩, hh, hl, -, h5⟩ := W.heard hq hj (p := 0) (by simp only [Wd.mode]; split <;> decide)
  have h3 : xa.n = 64 * (8 * j + s) + 4 := by rcases h with h | ⟨_, _, h⟩ <;> omega
  have e3 : u' = u := W.lead_ext (hl (by omega)) hu (h1.trans hc.symm) (h2.trans hw.symm)
  subst e3
  obtain ⟨tx, hup⟩ : ∃ tx : Nat, (Wd.sf c s).mode.upd 0 = .mb 1 (tx : Nat) := by simp only [Wd.mode]; split <;> exact ⟨_, rfl⟩
  rw [hup] at hh
  obtain ⟨rfl, i, s', v, hd⟩ := hh.own_ (by omega) (by omega)
  exact ⟨xa, i, a, _, hph, h3, hd, rfl, (h5 nofun).2⟩

theorem heard_scale {s : Nat} (hq : Waits (.sf c s) m q) (hj : j < m) (hc : u.1.val = c) (hw : wp u = 0) (hu : Lead u) (hs : s % 4 = 0) {b : Nat} (hb : b < 2) : ∃ xa i i0 a v n, xa.ph = 1 ∧ xa.n = 64 * (8 * j + s) + 2 + b ∧ Doo u xa i 0 (.issue .bulkMb) i0 ∧
    H.ev a = .unit i0 (.signal (mb c (sfAt s)) (.mb 0 (-(n : Nat))) v) ∧ H.BasePath a q := by
  obtain ⟨u', xa, a, i0, ⟨hph, h1, h2, h⟩, hh, hl, -, h5⟩ := W.heard hq hj (p := 1 + b) (by simp only [Wd.mode, hs, ↓reduceIte]; change _ < 3; omega)
  obtain ⟨b', h3, h4, h6⟩ : ∃ j' < 2, xa.n = 64 * (8 * j + s) + 2 + j' ∧ 1 + b = 1 + j' := by
    rcases h with h | ⟨j', h, h'⟩
    · omega
    · exact ⟨j', h, h'.2⟩
  clear h
  have e3 : u' = u := W.lead_ext (hl (by omega)) hu (h1.trans hc.symm) (h2.trans hw.symm)
  subst e3
  obtain rfl : b' = b := by omega
  have hup : (Wd.sf c s).mode.upd (1 + b') = .mb 0 (-((512 : Nat) : Int)) := by
    simp only [Wd.mode, hs, ↓reduceIte]
    obtain rfl | rfl : b' = 0 ∨ b' = 1 := by omega
    all_goals rfl
  rw [hup] at hh
  obtain ⟨i, v, hd, ha⟩ := hh.sig_
  exact ⟨xa, i, i0, a, v, _, hph, h4, hd, ha, (h5 nofun).2⟩

theorem heard_tempty {L s : Nat} (hq : Waits (.tempty L s) m q) (hj : j < m) (hL : ld u.1 = L) (hw : 3 < wp u) : ∃ xa i a y, xa.ph = 1 ∧ xa.n = 64 * (8 * (2 * j + s) + 7) + 13 ∧ Doo u xa i 0 y a ∧ tcEv y = false ∧ H.BasePath a q := by
  have h8 := W.lt8 u; have h9 : wp u = u.2.val / 32 := rfl
  obtain ⟨u', xa, a, i0, ⟨hph, h1, h2, h3, h4⟩, hh, hl, -, h5⟩ := W.heard hq hj (p := 128 * (u.1.val % 2) + (u.2.val - 128)) (by change _ < 256; omega)
  have h8' := W.lt8 u'; have h9' : wp u' = u'.2.val / 32 := rfl
  have e1 : u'.1.val = u.1.val := by unfold ld at h1 hL; omega
  have e2 : u'.2.val = u.2.val := by omega
  have e3 : u' = u := Prod.ext (Fin.ext e1) (Fin.ext e2)
  subst e3
  have hup : (Wd.tempty L s).mode.upd (128 * (u'.1.val % 2) + (u'.2.val - 128)) = .mb 1 (0 : Nat) := by
    simp only [Wd.mode, Mode.upd]; split
    · rfl
    · rw [ite_eq_left (by omega)]; rfl
  rw [hup] at hh
  obtain ⟨rfl, i, s', v, hd⟩ := hh.own_ (by omega) (by omega)
  exact ⟨xa, i, a, _, hph, h3, hd, rfl, (h5 nofun).2⟩
end Play
end Lachesis.MoeGemmSecond

import Kernels.MoeGemmSecond.Laws

/-! # What a returned wait has heard

A returned wait observes the arrivals of all the phases it needs. On the scale barriers, the arrival releases and the wait acquires. At other words the client must still show how the accesses are ordered.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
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
    ∃ q iq xq rd s v, Waits w m q ∧ iq < i ∧ xq.ph = 1 ∧ xq.n = 64 * w.step m + w.skew ∧ Doo t xq iq 1 (.acc ⟨mb t.1 w.off, .read (.strong rd s) (.wait (.parity (odd m))) v⟩) q := by
  obtain ⟨xq, hy, rd, s, ha, hwt, hn⟩ := W.wait_entry hw hl hc hd
  obtain ⟨⟨_, hs⟩, hev⟩ := D
  obtain ⟨q, iq, v, hq, hi, hsq, hev', -⟩ := W.prior hw hy ha hwt hs hev (hx xq hwt.1 hn)
  exact ⟨q, iq, xq, rd, s, v, hq, hi, hwt.1, hn, hsq, hev'⟩

/-- The loader's second wait precedes both kinds of landing. -/
theorem rewaited {s : Nat} (D : Doo t x i j y e) (hs : s < 8) (hw : wp t = 0) (hl : Lead t) (hg : 8 * m + s < 16 * its k t.1)
    (hx : ∀ x' : Entry, x'.ph = 1 → x'.n = 64 * (8 * m + s) + 2 → x'.at_ k t.1 < x.at_ k t.1) :
    ∃ q iq xq v, Waits (.full t.1 s) m q ∧ iq < i ∧ xq.ph = 1 ∧ xq.n = 64 * (8 * m + s) + 2 ∧ Doo t xq iq 1 (.acc ⟨mb t.1 (fullAt s), .read (.strong .relaxed .cluster) (.wait (.parity (odd m))) v⟩) q := by
  obtain ⟨xq, hy, ha, hwt, hn⟩ := W.rewait_entry hs hw hl hg
  obtain ⟨⟨_, hd⟩, hev⟩ := D
  obtain ⟨q, iq, v, hq, hi, hsq, hev', -⟩ := W.prior (w := .full t.1 s) hs hy ha hwt hd hev (hx xq hwt.1 hn)
  exact ⟨q, iq, xq, v, hq, hi, hwt.1, hn, hsq, hev'⟩

/-- The listener acquires the second block's own word. -/
theorem waited_relay {s : Nat} (D : Doo t x i j' y e) (hs : s < 8) (hc : t.1.val % 2 = 1) (hw : wp t = 1) (hl : Lead t) (hg : 8 * j + s < 16 * its k t.1)
    (hx : ∀ x' : Entry, x'.ph = 1 → x'.n = 64 * (8 * j + s) + 5 → x'.at_ k t.1 < x.at_ k t.1) :
    ∃ q iq xq v, Waits (.full t.1 s) (j + 1) q ∧ iq < i ∧ xq.ph = 1 ∧ xq.n = 64 * (8 * j + s) + 5 ∧ Doo t xq iq 1 (.acc ⟨mb t.1 (fullAt s), .read (.strong .acquire .cta) (.wait (.parity (odd (j + 1)))) v⟩) q := by
  obtain ⟨xq, hy, ha, hwt, hn⟩ := W.relay_entry hs hc hw hl hg
  obtain ⟨⟨_, hd⟩, hev⟩ := D
  obtain ⟨q, iq, v, hq, hi, hsq, hev', -⟩ := W.prior (w := .full t.1 s) hs hy ha hwt hd hev (hx xq hwt.1 hn)
  exact ⟨q, iq, xq, v, hq, hi, hwt.1, hn, hsq, hev'⟩

omit W in
theorem _root_.Lachesis.MoeGemmSecond.Play.Hit.do_ {o' : Nat} {up : Upd} (h : Hit k d runs P ts H t x c o' up e i0) : ∃ i y, Doo t x i 0 y i0 := by
  obtain ⟨i, r, y, hs, hi⟩ := h.src; exact ⟨i, y, ⟨r, hs⟩, hi⟩

/-- Only scale transposition and the relay wait at CTA scope. -/
theorem wait_ev (hq : Waits w m q) : w.Ok ∧ ∃ t x i rd s v, w.Wt m t x ∧ Doo t x i 1 (.acc ⟨mb w.blk w.off, .read (.strong rd s) (.wait (.parity (odd m))) v⟩) q ∧
    ((s = .cluster ∧ rd = .relaxed ∧ wp t ≠ 2) ∨ (s = .cta ∧ rd = .acquire ∧ (wp t = 2 ∨ wp t = 1 ∧ t.1.val % 2 = 1))) := by
  obtain ⟨hw, t, x, rd, s, hwt, i, r, v, hs, ha, hev⟩ := hq
  refine ⟨hw, t, x, i, rd, s, v, hwt, ⟨⟨r, hs⟩, by rw [← hwt.2.1]; exact hev⟩, ?_⟩
  cases stands _ _ _ _ hs.mem with
  | s0 h0 _ g hg h => unfold B0 at h; rw [ha] at h; exact .inl ⟨h.2.2.2.1, h.2.2.1, by omega⟩
  | s1 h1 _ g hg h => unfold B1 at h; rw [ha] at h; exact .inl ⟨h.2.2.1, h.2.1, by omega⟩
  | s2 h2 g hg h => unfold B2 at h; rw [ha] at h; exact .inr ⟨h.2.2.2.2.2, h.2.2.2.2.1, .inl h2⟩
  | sR h1 hc _ g hg h => unfold BR at h; rw [ha] at h; exact .inr ⟨h.2.2.2.2.2, h.2.2.2.2.1, .inr ⟨h1, hc⟩⟩
  | s3 h3 r hr h => unfold B3 at h; rw [ha] at h; exact .inl ⟨h.2.2.2.2.2.2, h.2.2.2.2.2.1, by omega⟩
  | d0 h0 _ _ _ h | d1 h0 _ _ _ h =>
    subst h
    have h' := Act.wait.inj ha
    exact .inl ⟨h'.2.2.2.symm, h'.2.2.1.symm, by omega⟩
  | start h => unfold BS at h; rw [ha] at h; exact h.2.elim
  | fin h => unfold BF at h; rw [ha] at h; exact h.2.elim
  | elect _ h | eR _ _ h | d3 _ h | ptr _ h => rw [h] at ha; cases ha

/-- The only releasing arrival by a thread opens the transposition of scales. -/
theorem arrival {tx : Nat} {wr : Wr} (hs : Seen k d runs P ts t i x r) (ha : x.act = .arrive c o tx wr s) :
    (s = .cta ∧ wr = .release ∧ t.1.val = c ∧ wp t = 0 ∧ x.n % 64 = 7) ∨
    (s = .cluster ∧ wr = .relaxed ∧ (wp t = 0 → x.n % 64 = 10) ∧ (wp t = 1 → t.1.val % 2 = 1)) := by
  cases stands _ _ _ _ hs.mem with
  | s0 h0 _ g hg h =>
    unfold B0 at h; rw [ha] at h; simp only at h
    obtain ⟨_, rfl, h | h⟩ := h
    · exact .inl ⟨h.2.2.2.2, h.2.2.2.1, rfl, h0, by omega⟩
    · exact .inr ⟨h.2.2.2.2, h.2.2.2.1, by omega, by omega⟩
  | s1 _ _ _ _ h => unfold B1 at h; rw [ha] at h; exact h.2.elim
  | sR h1 hc _ _ _ h => unfold BR at h; rw [ha] at h; exact .inr ⟨h.2.2.2.2.2.2, h.2.2.2.2.2.1, by omega, fun _ => hc⟩
  | s2 h2 _ _ h => unfold B2 at h; rw [ha] at h; exact .inr ⟨h.2.2.2.2.2.2, h.2.2.2.2.2.1, by omega, by omega⟩
  | s3 h3 _ _ h => unfold B3 at h; rw [ha] at h; exact .inr ⟨h.2.2.2.2.2.2.2, h.2.2.2.2.2.2.1, by omega, by omega⟩
  | start h => unfold BS at h; rw [ha] at h; exact h.2.elim
  | fin h => unfold BF at h; rw [ha] at h; exact h.2.elim
  | elect _ h | eR _ _ h | d0 _ _ _ _ h | d1 _ _ _ _ h | d3 _ h | ptr _ h => rw [h] at ha; cases ha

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

/-- Even a wait with CTA scope counts only home arrivals and home signals. -/
theorem moral {up : Upd} (hq : Waits w m q) (hat : w.At j p u x') (hh : Hit k d runs P ts H u x' w.blk w.off up a i0) : H.MorallyStrong a q := by
  obtain ⟨hw, t, x, i, rd, s, v, hwt, ⟨_, hev⟩, hsc⟩ := W.wait_ev hq
  have hcq : H.ctaOf q = w.blk := by rw [W.cta_own hev]; exact hwt.2.1
  have hclq : H.cluOf q = ld w.blk := by rw [W.clu_own hev, ← hwt.2.1]
  have hld := Wd.At.ld hw hat
  have unit_ {up : Upd} {v' : Val} {i : Nat} {y : Ev Loc} (ho : up.obj) (hi : H.ev i0 = .own u (u, i) 0 y) (he : H.ev a = .unit i0 (.signal (mb w.blk w.off) up v')) : H.MorallyStrong a q := by
    have hca : H.ctaOf a = w.blk := W.cta_unit he hi rfl
    exact ⟨.inr ⟨by simp [ScopeIncludes, scope?, acc?, he, Access.signal, Op.scope?, cluOf, hca, hcq], by rcases hsc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [ScopeIncludes, scope?, acc?, hev, Op.scope?, cluOf, hca, hcq]⟩, by
      rw [proxy_own hev]; simp [Exec.proxy, he, Access.signal, Op.obj, Op.operand?, ho], fun _ _ => ⟨fun l => by simp [Exec.In, Exec.fp, he, hev, Access.signal, Ev.fp], .inl (by simp [Exec.address, he, hev])⟩⟩
  cases hh with
  | sig hs ha hi he => exact unit_ rfl hi he
  | com hs ha hc hi he => exact unit_ rfl hi he
  | @own i r e tx wr s' v hs ha he =>
    have hca := W.cta_own he
    refine .of_acc he hev (.inr ⟨?_, ?_⟩)
    · rcases W.arrival hs ha with ⟨rfl, _, hc, -⟩ | ⟨rfl, -⟩
      · simp [ScopeIncludes, scope?, acc?, he, Op.scope?, hca, hcq, hc]
      · simp [ScopeIncludes, scope?, acc?, he, Op.scope?, W.clu_own he, hclq, hld]
    · rcases hsc with ⟨rfl, -⟩ | ⟨rfl, _, h⟩
      · simp [ScopeIncludes, scope?, acc?, hev, Op.scope?, W.clu_own he, hclq, hld]
      · have hc : u.1.val = w.blk := by
          obtain ⟨-, ht, hw'⟩ := hwt
          obtain ⟨-, ha'⟩ := hat
          cases w <;> simp only [Wd.Ok, Wd.blk] at hw ht ha' hw' ⊢
          · rcases ha' with ha' | ha'
            · exact ha'.1
            · rcases hw' with hw' | hw' <;> omega
          · exact ha'.1
          all_goals omega
        simp [ScopeIncludes, scope?, acc?, hev, Op.scope?, hca, hcq, hc]

/-- Each successful wait observes one arrival at every seat of each phase it needs. -/
theorem heard (hq : Waits w m q) (hj : j < m) (hp : p < w.mode.slots) : ∃ u xa a i0, w.At j p u xa ∧ Hit k d runs P ts H u xa w.blk w.off (w.mode.upd p) a i0 ∧ (wp u ≤ 1 → Lead u) ∧ H.Before a q ∧ H.Obs a q := by
  obtain ⟨a, ha, hb, hobs⟩ := ((W.rules.good W.ha q).wait hq).reached j hj p hp
  obtain ⟨u, xa, i0, _, hat, hh, _, hl⟩ := W.arr_upd ha
  exact ⟨u, xa, a, i0, hat, hh, hl, hb, hobs (W.moral hq hat hh)⟩

/-! ## Who is heard at each kind of barrier -/

theorem lead_ext (h : Lead t) (h' : Lead u) (h1 : t.1.val = u.1.val) (h2 : wp t = wp u) : t = u :=
  thr_ext h1 h2 (by unfold Lead at h h'; rw [h, h', h1, h2])

theorem _root_.Lachesis.MoeGemmSecond.Play.Hit.com_ (h : Hit k d runs P ts H t x c o (.mb 1 0) a i0) (hw : wp t = 1) (hc : t.1.val % 2 = 0) : ∃ i v, Doo t x i 0 (.issue .commit) i0 ∧ H.ev a = .unit i0 (.signal (mb c o) (.mb 1 0) v) := by
  generalize hup : Upd.mb 1 0 = up at h
  cases h with
  | com hs ha hc hi he => exact ⟨_, _, ⟨⟨_, hs⟩, hi⟩, he⟩
  | sig => cases hup
  | own hs ha he =>
    rcases W.arrival hs ha with h | h
    · omega
    · have := h.2.2.2 hw; omega

theorem heard_empty {s : Nat} (hq : Waits (.empty c s) m q) (hj : j < m) : ∃ u xa i i0 a v, u.1.val = ld c ∧ wp u = 1 ∧ Lead u ∧ xa.ph = 1 ∧ xa.n = 64 * (8 * j + s) + 19 ∧ 8 * j + s < 16 * its k c ∧ Doo u xa i 0 (.issue .commit) i0 ∧
    H.ev a = .unit i0 (.signal (mb c (emptyAt s)) (.mb 1 0) v) ∧ H.Before a q ∧ H.Obs a q := by
  obtain ⟨u, xa, a, i0, ⟨hph, h1, h2, h3, h4, -⟩, hh, hl, h6, h5⟩ := W.heard hq hj (p := 0) Nat.one_pos
  obtain ⟨i, v, hd, ha⟩ := hh.com_ W h2 h3
  have hlt := W.hit_lt hh
  unfold len at hlt; rw [ite_eq_left (by omega), show its k u.1 = its k c by unfold its; rw [h1]] at hlt
  exact ⟨u, xa, i, i0, a, v, by unfold ld at h1 ⊢; omega, h2, hl (by omega), hph, h4, by omega, hd, ha, h6, h5⟩

theorem heard_tfull {s : Nat} (hq : Waits (.tfull c s) m q) (hj : j < m) : ∃ u xa i i0 a v, u.1.val = ld c ∧ wp u = 1 ∧ Lead u ∧ xa.ph = 1 ∧ xa.n = 64 * (16 * (2 * j + s) + 15) + 21 ∧ Doo u xa i 0 (.issue .commit) i0 ∧
    H.ev a = .unit i0 (.signal (mb c (tfullAt s)) (.mb 1 0) v) ∧ H.Obs a q := by
  obtain ⟨u, xa, a, i0, ⟨hph, h1, h2, h3, h4, -⟩, hh, hl, h6, h5⟩ := W.heard hq hj (p := 0) Nat.one_pos
  obtain ⟨i, v, hd, ha⟩ := hh.com_ W h2 h3
  exact ⟨u, xa, i, i0, a, v, by unfold ld at h1 ⊢; omega, h2, hl (by omega), hph, h4, hd, ha, h5⟩

theorem _root_.Lachesis.MoeGemmSecond.Play.Hit.own_ {tx : Nat} (h : Hit k d runs P ts H t x c o (.mb 1 (tx : Nat)) a i0) (hw : wp t = 1 → t.1.val % 2 = 1) :
    ∃ i wr s v, Doo t x i 0 (.acc ⟨mb c o, .rmw (.strong (.relaxed, wr) s) (.mb 1 (tx : Nat)) (some .ret) v⟩) a ∧
    ((s = .cta ∧ wr = .release ∧ wp t = 0 ∧ x.n % 64 = 7) ∨ (s = .cluster ∧ wr = .relaxed ∧ (wp t = 0 → x.n % 64 = 10))) := by
  generalize hup : Upd.mb 1 (tx : Nat) = up at h
  cases h with
  | sig => cases hup
  | own hs ha he =>
    cases hup
    refine ⟨_, _, _, _, ⟨⟨_, hs⟩, he⟩, ?_⟩
    rcases W.arrival hs ha with h | h
    · exact .inl ⟨h.1, h.2.1, h.2.2.2⟩
    · exact .inr ⟨h.1, h.2.1, h.2.2.1⟩
  | com hs ha =>
    exfalso
    cases stands _ _ _ _ hs.mem with
    | s1 hw' hc _ _ _ => have := hw hw'; omega
    | s0 _ _ _ _ h => unfold B0 at h; rw [ha] at h; exact h.2.elim
    | s2 _ _ _ h => unfold B2 at h; rw [ha] at h; exact h.2.elim
    | s3 _ _ _ h => unfold B3 at h; rw [ha] at h; exact h.2.elim
    | sR _ _ _ _ _ h => unfold BR at h; rw [ha] at h; exact h.2.elim
    | start h => unfold BS at h; rw [ha] at h; exact h.2.elim
    | fin h => unfold BF at h; rw [ha] at h; exact h.2.elim
    | elect _ h | eR _ _ h | d0 _ _ _ _ h | d1 _ _ _ _ h | d3 _ h | ptr _ h => rw [h] at ha; cases ha

omit W in
theorem _root_.Lachesis.MoeGemmSecond.Play.Hit.sig_ {n : Nat} (h : Hit k d runs P ts H t x c o (.mb 0 (-(n : Nat))) a i0) : ∃ i v, Doo t x i 0 (.issue .bulkMb) i0 ∧ H.ev a = .unit i0 (.signal (mb c o) (.mb 0 (-(n : Nat))) v) := by
  generalize hup : Upd.mb 0 (-(n : Nat)) = up at h
  cases h with
  | com => cases hup
  | own => cases hup
  | sig hs ha hi he => exact ⟨_, _, ⟨⟨_, hs⟩, hi⟩, he⟩

theorem heard_turn {L s : Nat} (hq : Waits (.full L s) m q) (hj : j < m) (hL : u.1.val = L) (hw : wp u = 2) : ∃ xa i a v, xa.ph = 1 ∧ xa.n = 64 * (8 * j + s) + 15 ∧ Doo u xa i 0 (.acc ⟨mb L (fullAt s), .rmw (.strong (.relaxed, .relaxed) .cluster) (.mb 1 0) (some .ret) v⟩) a ∧ H.Obs a q := by
  have hln : ln u < 32 := Nat.mod_lt _ (by decide)
  have hc := Wd.full_count L s
  obtain ⟨u', xa, a, i0, ⟨hph, h⟩, hh, hl, -, ho⟩ := W.heard hq hj (p := 1 + ln u) (by simp only [Wd.mode, Mode.slots, List.length_cons, List.length_nil]; omega)
  rcases h with ⟨h1, h | ⟨h2, h3, h4⟩ | ⟨_, _, h⟩⟩ | h <;> try omega
  have e3 : u' = u := thr_ext (h1.trans hL.symm) (h2.trans hw.symm) (by omega)
  subst e3
  have hup : (Wd.full L s).mode.upd (1 + ln u') = .mb 1 (0 : Nat) := by simp only [Wd.mode, Mode.upd]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  rw [hup] at hh
  obtain ⟨i, wr, s', v, hd, h | ⟨rfl, rfl, _⟩⟩ := hh.own_ W (by omega)
  · omega
  exact ⟨xa, i, a, v, hph, h3, hd, ho⟩

theorem heard_relay {L s : Nat} (hq : Waits (.full L s) m q) (hj : j < m) (hL : L % 2 = 0) : ∃ u xa i a v, u.1.val = L + 1 ∧ wp u = 1 ∧ Lead u ∧ xa.ph = 1 ∧ xa.n = 64 * (8 * j + s) + 7 ∧ Doo u xa i 0 (.acc ⟨mb L (fullAt s), .rmw (.strong (.relaxed, .relaxed) .cluster) (.mb 1 0) (some .ret) v⟩) a ∧ H.Obs a q := by
  obtain ⟨u, xa, a, i0, ⟨hph, h⟩, hh, hl, -, ho⟩ := W.heard hq hj (p := 33) (by simp only [Wd.mode, Wd.count, hL, ↓reduceIte]; decide)
  have hln : ln u < 32 := Nat.mod_lt _ (by decide)
  have hc : (Wd.full L s).count = 34 := ite_eq_left hL
  rcases h with ⟨_, h | h | ⟨_, _, h⟩⟩ | ⟨_, h1, h2, h3, _⟩ <;> try omega
  have hup : (Wd.full L s).mode.upd 33 = .mb 1 (0 : Nat) := by simp only [Wd.mode, hc]; rfl
  rw [hup] at hh
  obtain ⟨i, wr, s', v, hd, h | ⟨rfl, rfl, _⟩⟩ := hh.own_ W (by omega)
  · omega
  exact ⟨u, xa, i, a, v, h1, h2, hl (by omega), hph, h3, hd, ho⟩

theorem heard_tile {L s : Nat} (hq : Waits (.full L s) m q) (hj : j < m) (hL : u.1.val = L) (hw : wp u = 0) (hu : Lead u) {b : Nat} (hb : b < 2) : ∃ xa i i0 a v n, xa.ph = 1 ∧ xa.n = 64 * (8 * j + s) + 8 + b ∧ Doo u xa i 0 (.issue .bulkMb) i0 ∧
    H.ev a = .unit i0 (.signal (mb L (fullAt s)) (.mb 0 (-(n : Nat))) v) ∧ H.Obs a q := by
  have hc : (Wd.full L s).count = if L % 2 = 0 then 34 else 33 := rfl
  have h33 := Wd.full_count L s
  obtain ⟨u', xa, a, i0, ⟨hph, h⟩, hh, hl, -, ho⟩ := W.heard hq hj (p := (Wd.full L s).count + b) (by simp only [Wd.mode, Mode.slots, List.length_cons, List.length_nil]; omega)
  have hln : ln u' < 32 := Nat.mod_lt _ (by decide)
  rcases h with ⟨h1, h | h | ⟨b', _, h2, h3, h4⟩⟩ | h <;> try omega
  have e3 : u' = u := W.lead_ext (hl (by omega)) hu (h1.trans hL.symm) (h2.trans hw.symm)
  subst e3
  obtain rfl : b' = b := by omega
  have hup : (Wd.full L s).mode.upd ((Wd.full L s).count + b') = .mb 0 (-((8192 * (1 + b') : Nat) : Int)) := by
    simp only [Wd.mode, hc]
    obtain rfl | rfl : b' = 0 ∨ b' = 1 := by omega
    all_goals split <;> rfl
  rw [hup] at hh
  obtain ⟨i, v, hd, ha⟩ := hh.sig_
  exact ⟨xa, i, i0, a, v, _, hph, h3, hd, ha, ho⟩

theorem sf_path {s : Nat} (hq : Waits (.sf c s) m q) (ho : H.Obs a q) (ms : H.MorallyStrong a q) (hrel : H.rel a = true) (hr : ¬ H.IsRestrictedFence a) : H.BasePath a q := by
  obtain ⟨_, t, x, i, rd, s', v, hwt, Dq, hsc⟩ := W.wait_ev hq
  have hw : wp t = 2 := hwt.2.2.1
  rcases hsc with ⟨_, _, h⟩ | ⟨rfl, rfl, _⟩
  · exact (h hw).elim
  exact (Sync.of_obs ho hrel (heads_own Dq.ev rfl fun _ => rfl) (by simp [Exec.acq, Exec.acc?, Dq.ev, Op.acq]) ms (by rintro rfl; simp [Exec.rel, Exec.acc?, Dq.ev, Op.rel] at hrel)).base hr (not_restrictedFence_acc Dq.ev)

theorem heard_open {s : Nat} (hq : Waits (.sf c s) m q) (hj : j < m) (hc : u.1.val = c) (hw : wp u = 0) (hu : Lead u) : ∃ xa i a y, xa.ph = 1 ∧ xa.n = 64 * (8 * j + s) + 7 ∧ Doo u xa i 0 y a ∧ tcEv y = false ∧ H.BasePath a q := by
  obtain ⟨u', xa, a, i0, hat, hh, hl, -, ho⟩ := W.heard hq hj (p := 0) (by simp only [Wd.mode]; split <;> decide)
  have ms := W.moral hq hat hh
  obtain ⟨hph, h1, h2, h⟩ := hat
  have h3 : xa.n = 64 * (8 * j + s) + 7 := by rcases h with h | ⟨_, _, h⟩ <;> omega
  have e3 : u' = u := W.lead_ext (hl (by omega)) hu (h1.trans hc.symm) (h2.trans hw.symm)
  subst e3
  obtain ⟨tx, hup⟩ : ∃ tx : Nat, (Wd.sf c s).mode.upd 0 = .mb 1 (tx : Nat) := by simp only [Wd.mode]; split <;> exact ⟨_, rfl⟩
  rw [hup] at hh
  obtain ⟨i, wr, s', v, hd, ⟨rfl, rfl, _⟩ | h⟩ := hh.own_ W (by omega)
  · exact ⟨xa, i, a, _, hph, h3, hd, rfl, W.sf_path hq ho ms (by simp [Exec.rel, Exec.acc?, hd.ev, Op.rel]) (not_restrictedFence_acc hd.ev)⟩
  · have := h.2.2 h2; omega

theorem heard_scale {s : Nat} (hq : Waits (.sf c s) m q) (hj : j < m) (hc : u.1.val = c) (hw : wp u = 0) (hu : Lead u) (hs : s % 4 = 0) {b : Nat} (hb : b < 2) : ∃ xa i i0 a v n, xa.ph = 1 ∧ xa.n = 64 * (8 * j + s) + 5 + b ∧ Doo u xa i 0 (.issue .bulkMb) i0 ∧
    H.ev a = .unit i0 (.signal (mb c (sfAt s)) (.mb 0 (-(n : Nat))) v) ∧ H.BasePath a q := by
  obtain ⟨u', xa, a, i0, hat, hh, hl, -, ho⟩ := W.heard hq hj (p := 1 + b) (by simp only [Wd.mode, hs, ↓reduceIte]; change _ < 3; omega)
  have ms := W.moral hq hat hh
  obtain ⟨hph, h1, h2, h⟩ := hat
  obtain ⟨b', h3, h4, h6⟩ : ∃ j' < 2, xa.n = 64 * (8 * j + s) + 5 + j' ∧ 1 + b = 1 + j' := by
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
  exact ⟨xa, i, i0, a, v, _, hph, h4, hd, ha, W.sf_path hq ho ms (by simp [Exec.rel, Exec.acc?, ha, Access.signal, Op.rel]) (by rintro ⟨_, _, _, _, h⟩; rw [ha] at h; cases h)⟩

theorem heard_tempty {L s : Nat} (hq : Waits (.tempty L s) m q) (hj : j < m) (hL : ld u.1 = L) (hw : 3 < wp u) : ∃ xa i a v, xa.ph = 1 ∧ xa.n = 64 * (8 * (2 * j + s) + 7) + 14 ∧ Doo u xa i 0 (.acc ⟨mb L (temptyAt s), .rmw (.strong (.relaxed, .relaxed) .cluster) (.mb 1 0) (some .ret) v⟩) a ∧ H.Obs a q := by
  have h8 := W.lt8 u; have h9 : wp u = u.2.val / 32 := rfl
  obtain ⟨u', xa, a, i0, ⟨hph, h1, h2, h3, h4⟩, hh, hl, h6, h5⟩ := W.heard hq hj (p := 128 * (u.1.val % 2) + (u.2.val - 128)) (by change _ < 256; omega)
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
  obtain ⟨i, wr, s', v, hd, h | ⟨rfl, rfl, _⟩⟩ := hh.own_ W (by omega)
  · omega
  exact ⟨xa, i, a, v, hph, h3, hd, h5⟩
end Play
end Lachesis.MoeGemmSecond

import Kernels.FA4Causal.In

/-! # The scheduler's answers, and the handle of Tensor Memory

The bytes of the answer are written behind a request, read by all threads behind a wait for that, and written again behind all threads' notes. The handle is written once and read behind barrier 2.
-/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {q : Call} {c : Nat}

/-- Where the rare things stand. -/
def Rare (k : KLaunch) (q : Call) (c : Nat) (W : World) (w l : Nat) (x : Entry) : Prop := match x.act with
  | .told r => ∃ t < W.T, r = W.resp t ∧ x.place = (t + 1, (ansAt w (W.n k q c t)).1, (ansAt w (W.n k q c t)).2 + 1)
  | .ask => w = 14 ∧ l = W.lead 14 ∧ ∃ t < W.T, x.place = (t + 1, W.n k q c t, 3)
  | .alloc _ => w = 12 ∧ x.place = (0, 30, 0)
  | .handle => w = 12 ∧ x.place = (0, 30, 2)
  | _ => True

section
variable {W : World} {w l : Nat}
set_option maxHeartbeats 1000000 in
theorem rare (hw : w < 16) : Each (Rare k q c W w l) (prog k q c W w l) := by
  refine each_prog hw ?_ ?_ ?_ ?_ ?_ ?_
  · unfold start; each
    all_goals trivial
  · intro h; unfold start0; each
    all_goals trivial
  · intro h h'; unfold start8; each
    all_goals trivial
  · intro h; unfold start12; each
    all_goals first | trivial | exact ⟨h, rfl⟩
  · intro t ht m; unfold step
    split_ifs with h1 h2 h3 h4 h5
    · have a1 : (ansAt w (W.n k q c t)) = (W.n k q c t, 3) := by unfold ansAt; rw [ite_eq_left h1]
      unfold step0 part0 soft answer; each
      all_goals first | trivial | exact ⟨t, ht, rfl, by rw [a1]⟩
    · have a1 : (ansAt w (W.n k q c t)) = (W.n k q c t, 102) := by unfold ansAt; rw [ite_eq_right h1, ite_eq_left h2]
      unfold step8 part8 scale_ again layOut answer; each
      all_goals first | trivial | exact ⟨t, ht, rfl, by rw [a1]⟩
    · subst h3; unfold step12 part12 weigh eight six done_ answer; each
      all_goals first | trivial | exact ⟨t, ht, rfl, rfl⟩
    · subst h4; unfold step13 answer; each
      all_goals first | trivial | exact ⟨t, ht, rfl, rfl⟩
    · subst h5; unfold step14 part14 bring bringQ answer; each
      all_goals first | trivial | exact ⟨t, ht, rfl, rfl⟩ | exact ⟨rfl, ‹_›, t, ht, rfl⟩
    · have a1 : (ansAt w (W.n k q c t)) = (0, 0) := by unfold ansAt; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
      unfold step15 answer; each
      all_goals first | trivial | exact ⟨t, ht, rfl, by rw [a1]⟩
  · unfold fin; split_ifs
    · unfold fin0; each
      all_goals trivial
    · unfold fin8; each
      all_goals trivial
    · unfold fin12; each
      all_goals trivial
    · unfold fin14; each
      all_goals trivial
    · exact .nil
end

/-! ## In an execution -/

variable {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

inductive AnsT (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c p : Nat) : Nat → E → Prop
  | ask {t x i op b' i0 r t0 e} (hc : t.1.val = c) (hw : wp t = 14) (hl : ln t = (world runs c).lead 14) (hx : x.act = .ask) (ht : t0 < (world runs c).T) (hp : x.place = (t0 + 1, (world runs c).n k q c t0, 3)) (K : Work k q runs P ts F' H t x i 0 op ⟨by_ c answerAt 16, .write .weak r⟩ b' i0 e) : AnsT k q runs P ts F' H c p (2 * t0) e
  | told {t x i o v t0 r e} (hc : t.1.val = c) (hx : x.act = .told r) (ht : t0 < (world runs c).T) (hp : x.place = (t0 + 1, (ansAt (wp t) ((world runs c).n k q c t0)).1, (ansAt (wp t) ((world runs c).n k q c t0)).2 + 1)) (ho : o ≤ p ∧ p < o + 8) (ho' : o = answerAt ∨ o = answerAt + 8)
      (D : Do k q runs P ts F' H t x i 0 (.acc ⟨by_ c o 8, .read .weak .ret v⟩) e) : AnsT k q runs P ts F' H c p (2 * t0 + 1) e

inductive HanT (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c : Nat) : Nat → E → Prop
  | put {t x i e s} {n : Nat} (hc : t.1.val = c) (hw : wp t = 12) (hl : ln t = 0) (hx : x.act = .alloc s) (hp : x.place = (0, 30, 0)) (D : Do k q runs P ts F' H t x i 4 (.acc ⟨by_ c handleAt 4, .write .weak n⟩) e) : HanT k q runs P ts F' H c 0 e
  | get {t x i v e} (hc : t.1.val = c) (hw : wp t = 12) (hx : x.act = .handle) (hp : x.place = (0, 30, 2)) (D : Do k q runs P ts F' H t x i 0 (.acc ⟨by_ c handleAt 4, .read .weak .ret v⟩) e) : HanT k q runs P ts F' H c 1 e

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t t' : Thread k} {i i' j j' m n p t0 t1 : Nat} {x x' : Item} {e e' i0 e0 a b : E}
include W

/-- What a request writes, by whom, and its signal. -/
theorem ask_is {op : AsyncOp} {r : Nat} {b' : Access Loc E .unit} (hc : t.1.val = c) (hx : x.act = .ask) (K : Work k q runs P ts F' H t x i 0 op ⟨by_ c answerAt 16, .write .weak r⟩ b' i0 e) : H.ev e = .unit i0 ⟨by_ c answerAt 16, .write .weak r⟩ ∧ (∃ r', op = .tryCancel r') ∧ Lc H c e ∧ H.proxy e = .async := by
  have hev : H.ev e = .unit i0 ⟨by_ c answerAt 16, .write .weak r⟩ := by
    have h1 := K.ev; have h2 := K.fp; have h3 := K.write _ _ rfl
    obtain ⟨fp', op'⟩ := b'; simp only at h2 h3; subst h2; subst h3; exact h1
  obtain ⟨r', rfl⟩ : ∃ r', op = .tryCancel r' := by
    obtain ⟨⟨r1, hs1⟩, hev⟩ := K.issue
    obtain ⟨_, r2, h5, h6, j1, h7⟩ := W.V.of_own hev
    cases h5; rw [hs1.rec_] at h6; cases h6
    have hd := hs1.is; unfold Is at hd; rw [hx] at hd
    cases hd; rcases j1 with _ | j1 <;> simp at h7
    exact ⟨_, h7.symm⟩
  have h1 : ∀ l ∈ by_ c answerAt 16, ∃ p, l = sm c p := fun l hl => by obtain ⟨p, h, -⟩ := mem_by.1 hl; exact ⟨p, h⟩
  exact ⟨hev, ⟨_, rfl⟩, W.lc_unit hev h1 (List.ne_nil_of_mem (mem_by.2 ⟨answerAt, rfl, le_rfl, by omega⟩)) (fun a => by simp [Op.operand?]), W.async_unit hev K.issue.ev rfl rfl h1 fun a => by simp [Op.operand?]⟩

/-- **What comes behind a wait for a round's answer comes after the answer's writing.** -/
theorem asked {y : Ev Loc} (D : Do k q runs P ts F' H t x i j y e) (hR : Reachable x t H e) (hc : t.1.val = c) (ht : t1 < (world runs c).T) (hle : t0 ≤ t1) (hlt : Place.lt (t1 + 1, (ansAt (wp t) ((world runs c).n k q c t1)).1, (ansAt (wp t) ((world runs c).n k q c t1)).2) x.place) :
    ∃ (u : Thread k) (xa : Item) (ia : Nat) (r : Nat) (b' : Access Loc E .unit) (i0 a s : E), u.1.val = c ∧ wp u = 14 ∧ ln u = (world runs c).lead 14 ∧ xa.act = .ask ∧ xa.place = (t0 + 1, (world runs c).n k q c t0, 3) ∧ Work k q runs P ts F' H u xa ia 0 (.tryCancel r) ⟨by_ c answerAt 16, .write .weak r⟩ b' i0 a ∧
      H.BaseCause a s ∧ H.Surfaces a s ∧ H.BasePath s e ∧ H.Before i0 e ∧ H.issueOf s = some i0 ∧ H.obj s = true := by
  obtain ⟨u, hcu, hwu, hlu⟩ := W.set.thread (c := c) (w := 14) (l := (world runs c).lead 14) t hc (by omega) (W.lead_lt _ _)
  have ha := arr_at (k := k) (q := q) hcu hwu hlu (.ask (t := t0) rfl rfl (by omega))
  have hwt : Waits_ k q t.1 (wld runs t) (wp t) (ln t) .an (t1 + 1) _ := .an (t := t1) (by rw [wd_c hc]; exact ht)
  obtain ⟨xa, ia, e0, s, hpa, hh, hpath, hbef⟩ := W.hear_ D hR hwt (by rw [wd_c hc, hc]; exact hlt) (by omega) (Fin.ext (hcu.trans hc.symm)) ha
  have hx : xa.act = .ask := hh.does
  obtain ⟨y0, D0, h⟩ := hh.src
  obtain ⟨r, hs⟩ := id D0.seen
  obtain ⟨r0, u0, rfl⟩ : ∃ r0 u0, r = ⟨[[.issue (.tryCancel r0)]], [[⟨by_ u.1 answerAt 16, .write .weak r0⟩, .signal (mb u.1 answered) (.mb 0 (-16)) u0]]⟩ := by
    have hd := hs.is; unfold Is at hd; rw [hx] at hd; cases hd; exact ⟨_, _, rfl⟩
  have hy : y0 = .issue (.tryCancel r0) := by
    obtain ⟨_, r2, h5, h6, j1, h7⟩ := W.V.of_own D0.ev
    cases h5; rw [hs.rec_] at h6; cases h6
    change (([[Ev.issue (.tryCancel r0)]] : List (List (Ev Loc)))[0]?).bind (·[j1]?) = some y0 at h7
    rcases j1 with _ | j1 <;> simp at h7; exact h7.symm
  subst hy
  obtain ⟨h1, -, -, -⟩ := hit_obj hh
  obtain ⟨bs, hs1⟩ : ∃ b, H.ev s = .unit e0 b := by
    rcases h with rfl | ⟨-, h, -⟩
    · simp [Exec.obj, acc?, D0.ev] at h1
    · cases hs : H.ev s <;> simp [issueOf, hs] at h; subst h; exact ⟨_, rfl⟩
  obtain ⟨a, b, hev, hfp, -, hwr, -⟩ := W.V.units D0.ev hs.rec_ rfl (n := 0) (j := 0) (b0 := ⟨by_ u.1 answerAt 16, .write .weak r0⟩) rfl
  obtain ⟨fp, op⟩ := b
  obtain rfl := hfp; obtain rfl := hwr _ _ rfl
  have hcomp : H.CompletedBy a s := ⟨by simp [Exec.obj, acc?, hev, Op.obj], .inl ⟨⟨e0, by simp [issueOf, hev], by simp [issueOf, hs1]⟩, h1⟩⟩
  rcases W.evu hev with ⟨t2, x2, i2, j2, op2, b3, K⟩ | ⟨h, -⟩
  swap
  · obtain ⟨_, _, _, h⟩ := h (sm u.1 answerAt) (mem_by.2 ⟨answerAt, rfl, le_rfl, by omega⟩); rw [sm_eq] at h; cases h
  have h6 := K.issue.ev.symm.trans D0.ev
  injection h6 with h7 h8 _ h10; subst h7; injection h8 with _ h9; subst h9; injection h10 with h10; subst h10
  obtain rfl := W.came_uniq K.issue.seen.choose_spec.came D0.seen.choose_spec.came
  subst hcu
  have hA := K.acc; rw [hx] at hA
  have hK := K
  cases hA with
  | askS =>
    have h9 : sm t2.1 answerAt ∈ mb t2.1 answered := by rw [← show by_ t2.1 answerAt 16 = mb t2.1 answered from K.fp]; exact mem_by.2 ⟨answerAt, rfl, le_rfl, by omega⟩
    have := mem_mb.1 h9; simp only [answered, answerAt] at this; omega
  | @askW r1 =>
    have h9 := K.write _ _ rfl; injection h9 with _ _ h9; subst h9
    refine ⟨t2, x2, i2, r0, _, e0, a, s, rfl, hwu, hlu, hx, hpa, K, hcomp.reach, .inr (.inr (.inr ⟨⟨e0, by simp [issueOf, hev], by simp [Exec.asyncOp, D0.ev, AsyncOp.bulk]⟩, hcomp, .inr (by rintro _ _ _ _ h; rw [hs1] at h; cases h)⟩)), hpath, .trans (.single (.inl (.inr (.inl (by simp [issueOf, hs1]))))) hbef, by simp [issueOf, hs1], h1⟩

theorem ans_ahead (hp : answerAt ≤ p ∧ p < answerAt + 16) (ha : AnsT k q runs P ts F' H c p (2 * t0) a) (hb : AnsT k q runs P ts F' H c p (2 * t1 + 1) b) (hle : t0 ≤ t1) : H.Cause a b := by
  generalize h1 : 2 * t0 = κ at ha
  generalize h2 : 2 * t1 + 1 = κ' at hb
  cases ha with
  | told => omega
  | @ask t x i op b' i0 r t0' a hc hw hl hx ht hpl K =>
    cases hb with
    | ask => omega
    | @told t' x' i' o v t1' r' b hc' hx' ht' hpl' ho ho' D =>
      obtain rfl : t0 = t0' := by omega
      obtain rfl : t1 = t1' := by omega
      obtain ⟨u, xa, ia, r1, b1, i1, a1, s, hcu, hwu, hlu, hxa, hpa, K1, h3, h4, h5, -⟩ := W.asked D (.inl (W.tc_free D.ev rfl)) hc' ht' hle (by rw [hpl']; plt)
      obtain rfl := thr_eq hc hcu (hw.trans hwu.symm) (hl.trans hlu.symm)
      have hi := W.same_ev K.issue K1.issue (hpl.trans hpa.symm) fun r h => by unfold Is at h; rw [hx] at h; cases h; exact ⟨_, rfl⟩
      subst hi
      have he : a1 = a := by
        obtain ⟨j', b1, h6, h7, h⟩ := K.uniq K1.ev
        rw [K1.write _ _ rfl] at h7; rw [hx] at h6
        cases h6 with
        | askW => exact h rfl
        | askS => cases h7
      subst he
      obtain ⟨hev, -, l1, -⟩ := W.ask_is hc hx K
      exact .inl (.cross (by rintro rfl; have := D.ev; rw [hev] at this; cases this) h3 h4 (.inl (proxy_own D.ev (by simp))) h5)
theorem ans_again (ha : AnsT k q runs P ts F' H c p (2 * t0) a) (hb : AnsT k q runs P ts F' H c p (2 * t1) b) (hlt : t0 < t1) : H.Cause a b := by
  generalize h1 : 2 * t0 = κ at ha
  generalize h2 : 2 * t1 = κ' at hb
  cases ha with
  | told => omega
  | @ask t x i op b' i0 r t0' a hc hw hl hx ht hpl K =>
    cases hb with
    | told => omega
    | @ask t' x' i' op' b2' i0' r' t1' b hc' hw' hl' hx' ht' hpl' K' =>
      obtain rfl : t0 = t0' := by omega
      obtain rfl : t1 = t1' := by omega
      obtain ⟨hev', ⟨r2, rfl⟩, l2, l2'⟩ := W.ask_is hc' hx' K'
      obtain ⟨hev, -, l1, l1'⟩ := W.ask_is hc hx K
      obtain ⟨u, xa, ia, r1, b1, i1, a1, s, hcu, hwu, hlu, hxa, hpa, K1, h3, h4, h5, -⟩ := W.asked (t0 := t0) (t1 := t1 - 1) K'.issue (.inl (by simp [tcgen05, K'.issue.ev, AsyncOp.tcgen05, AsyncOp.committed])) hc' (by omega) (by omega) (by rw [hpl']; exact .inl (by simp only; omega))
      obtain rfl := thr_eq hc hcu (hw.trans hwu.symm) (hl.trans hlu.symm)
      have hi := W.same_ev K.issue K1.issue (hpl.trans hpa.symm) fun r h => by unfold Is at h; rw [hx] at h; cases h; exact ⟨_, rfl⟩
      subst hi
      have he : a1 = a := by
        obtain ⟨j', b1, h6, h7, h⟩ := K.uniq K1.ev
        rw [K1.write _ _ rfl] at h7; rw [hx] at h6
        cases h6 with
        | askW => exact h rfl
        | askS => cases h7
      subst he
      refine l1.same l2 (fun h => ?_) (l1'.trans l2'.symm) ((h3.path h5).path (W.unit_after hev' rfl))
      subst h; have h5 := hev.symm.trans hev'; injection h5 with h3 h4; subst h3
      have h6 := K.issue.ev.symm.trans K'.issue.ev
      injection h6 with h7 h8; subst h7; injection h8 with _ h9; subst h9
      obtain rfl := W.came_uniq K.issue.seen.choose_spec.came K'.issue.seen.choose_spec.came
      rw [hpl] at hpl'; simp only [Prod.mk.injEq] at hpl'; omega

theorem ans_back (ha : AnsT k q runs P ts F' H c p (2 * t0 + 1) a) (hb : AnsT k q runs P ts F' H c p (2 * t1) b) (hlt : t0 < t1) : H.Cause a b := by
  generalize h1 : 2 * t0 + 1 = κ at ha
  generalize h2 : 2 * t1 = κ' at hb
  cases ha with
  | ask => omega
  | @told t x i o v t0' r a hc hx ht hpl ho ho' D =>
    cases hb with
    | told => omega
    | @ask t' x' i' op' b2' i0' r' t1' b hc' hw' hl' hx' ht' hpl' K' =>
      obtain rfl : t0 = t0' := by omega
      obtain rfl : t1 = t1' := by omega
      obtain ⟨hev', ⟨r2, rfl⟩, l2, l2'⟩ := W.ask_is hc' hx' K'
      have hop : H.tcgen05 i0' = false := by simp [tcgen05, K'.issue.ev, AsyncOp.tcgen05, AsyncOp.committed]
      have hnt : Arrives_ k q t.1 (wld runs t) (wp t) (ln t) .nt _ _ _ := .nt (t := t0) (by rw [wd_c hc]; exact ht)
      have hwt := wait_at (k := k) (q := q) hc' hw' hl' (.nt (t := t1) rfl ht')
      obtain ⟨xa, ia, e0, a0, hpa, hh, -⟩ := W.hear K'.issue (.inl hop) hwt (by rw [hpl']; plt) hlt (Fin.ext (hc.trans hc'.symm)) hnt
      obtain ⟨y0, D0, -⟩ := hh.src
      obtain ⟨m, jf, f, hjf, Df⟩ := W.was (in_ans (W.wp_lt t) (by rw [wd_c hc]; exact ht) (.tail _ (.tail _ (.head _)))) D0 (by rw [hpa]; plt) (y1 := .fence (.proxy (.sp .shared))) (fun m r h => by unfold Is at h; cases h; rfl)
      have tf : H.tcgen05 f = false := by simp [tcgen05, Df.ev]
      have hff := (W.over Df tf hnt (Wd.own rfl) (by plt) K'.issue (.inl hop) hwt (by rw [hpl']; plt) hlt (Fin.ext (hc.trans hc'.symm))).trans (W.unit_after hev' rfl)
      exact (W.lc_own D (by omega)).cross l2 (by rintro rfl; have := D.ev; rw [hev'] at this; cases this) Df.ev ((W.V.cta_own Df.ev).trans hc) (W.V.path D.ev Df.ev (.inl ((W.idx D Df).2 (Entry.lt_place.2 (by rw [hpl, wd_c hc, hc]; plt)))) (W.tc_free D.ev rfl) tf).reach hff

theorem ans_turns (hp : answerAt ≤ p ∧ p < answerAt + 16) : Turns H c p (AnsT k q runs P ts F' H c p) := by
  have two {κ : Nat} {a : E} (h : AnsT k q runs P ts F' H c p κ a) : ∃ N, κ = 2 * N ∨ κ = 2 * N + 1 := by cases h <;> [exact ⟨_, .inl rfl⟩; exact ⟨_, .inr rfl⟩]
  constructor
  · intro e hi hm hl
    cases W.at_ hi hm hl (by unfold answerAt at hp; omega) (.inr (by unfold answerAt at hp; omega)) with
    | handle _ h => simp only [handleAt, answerAt] at h hp; omega
    | @told t x i n o v hc hx ho h D =>
      have hR := (rare (W.wp_lt t)).all _ (W.ent D.seen.choose_spec.came)
      unfold Rare at hR; rw [hx] at hR
      obtain ⟨t0, ht, -, hpl⟩ := hR
      rw [wd_c hc] at ht hpl; rw [hc] at hpl
      exact ⟨_, .told hc hx ht hpl h ho D⟩
    | @ask t x i op b' i0 r hc hx h K =>
      have hR := (rare (W.wp_lt t)).all _ (W.ent K.issue.seen.choose_spec.came)
      unfold Rare at hR; rw [hx] at hR
      obtain ⟨hw, hl, t0, ht, hpl⟩ := hR
      rw [wd_c hc] at ht hpl hl; rw [hc] at hpl
      exact ⟨_, .ask hc hw hl hx ht hpl K⟩
    | @stv t x i o i' v hc _ hd _ h =>
      have hl := lane_lt t
      generalize x.place = pl at hd
      cases hd with | @piece t0 u i hw ht hu hi => have := pieceAt_ge u (rowOf (wp t) (ln t)) i; dsimp only at h; unfold answerAt at hp; omega
    | @fill t x i j op b b' i0 o o' y col row h' b0 hc hx hd h =>
      rw [hx] at hd; generalize x.place = pl at hd
      cases hd <;> simp only [qAt, kAt, answerAt] at h hp <;> omega
    | @send t x i op b' i0 o col row h' b0 s v hc hx hd h =>
      rw [hx] at hd; generalize x.place = pl at hd
      cases hd; simp only [outAt_, answerAt] at h hp; omega
    | keys _ _ _ ho h => rcases ho with rfl | rfl <;> simp only [qAt, kAt, answerAt] at h hp <;> omega
    | vals _ _ _ h => simp only [kAt, answerAt] at h hp; omega
    | @ld t x i o v hc hd h D | @st t x i o v hc _ hd h D =>
      have hl := lane_lt t
      generalize x.place = pl at hd
      cases hd <;> simp only [scaleAt, maxAt, rowOf, answerAt] at h hp <;> omega
  · rintro κ e (⟨hc, -, -, hx, -, -, K⟩ | ⟨-, -, -, -, ho, -, D⟩)
    · simp only [Exec.In, Exec.fp, (W.ask_is hc hx K).1]; exact mem_by.2 ⟨p, rfl, hp⟩
    · simp only [Exec.In, Exec.fp, D.ev, Ev.fp]; exact mem_by.2 ⟨p, rfl, ho⟩
  · rintro κ e (⟨hc, -, -, hx, -, -, K⟩ | ⟨-, -, -, -, ho, -, D⟩)
    · rintro ⟨_, _, h⟩; rw [K.ev] at h; cases h
    · exact not_init_own D.ev
  · rintro κ e (⟨hc, -, -, hx, -, -, K⟩ | ⟨hc, -, -, -, ho, -, D⟩)
    · exact ⟨.unit_write (W.ask_is hc hx K).1, by simp only [originCta, K.ev]; rw [W.V.cta_own K.issue.ev, hc]⟩
    · exact ⟨.read D.ev, by simp only [originCta, D.ev]; rw [W.V.cta_own D.ev, hc]⟩
  · rintro κ e (⟨hc, -, -, hx, -, -, K⟩ | ⟨hc, -, -, -, ho, -, D⟩)
    · exact ⟨fun _ => by omega, fun h => by simp [Exec.Reads, Exec.acc?, (W.ask_is hc hx K).1, Op.reads] at h⟩
    · exact ⟨fun h => by simp [Exec.Writes, Exec.acc?, D.ev, Op.writes] at h, fun _ => by omega⟩
  · rintro κ e (⟨hc, -, -, hx, -, -, K⟩ | ⟨hc, -, -, -, ho, -, D⟩) hw
    · exact ⟨_, by simp [Exec.wv, (W.ask_is hc hx K).1, Exec.acc?]; rfl⟩
    · simp [Exec.Writes, Exec.acc?, D.ev, Op.writes] at hw
  · intro κ κ' a b ha hb hlt hev
    obtain ⟨N, rfl | rfl⟩ := two ha <;> obtain ⟨N', rfl | rfl⟩ := two hb
    · exact W.ans_again ha hb (by omega)
    · exact W.ans_ahead hp ha hb (by omega)
    · exact W.ans_back ha hb (by omega)
    · omega
  · intro κ a b ha hb hev
    cases ha with
    | told => omega
    | @ask t x i op b' i0 r t0 a hc hw hl hx ht hpl K =>
      generalize h2 : 2 * t0 = κ' at hb
      cases hb with
      | told => omega
      | @ask t' x' i' op' b2' i0' r' t1 b hc' hw' hl' hx' ht' hpl' K' =>
        obtain rfl : t0 = t1 := by omega
        obtain rfl := thr_eq hc hc' (hw.trans hw'.symm) (hl.trans hl'.symm)
        have := W.same_ev K.issue K'.issue (hpl.trans hpl'.symm) fun r h => by unfold Is at h; rw [hx] at h; cases h; exact ⟨_, rfl⟩
        subst this
        exact .inr ⟨_, by simp [issueOf, K.ev]; rfl, by simp [issueOf, K'.ev]⟩
  · intro κ e he hodd
    generalize h2 : κ = κ' at he
    cases he with
    | ask => omega
    | @told t x i o v t0 r e hc hx ht hpl ho ho' D =>
      obtain ⟨u, xa, ia, r1, b1, i1, a1, s, hcu, hwu, hlu, hxa, hpa, K1, h3, h4, h5, -⟩ := W.asked D (.inl (W.tc_free D.ev rfl)) hc ht le_rfl (by rw [hpl]; plt)
      exact ⟨a1, 2 * t0, rfl, .ask hcu hwu hlu hxa ht hpa K1, by simp [Exec.Writes, Exec.acc?, (W.ask_is hcu hxa K1).1, Op.writes]⟩

/-- The handle is written before it is read, across barrier 2. -/
theorem handed {v : Val} (hc : t.1.val = c) (hw : wp t = 12) (hx : x.act = .handle) (hp : x.place = (0, 30, 2)) (D : Do k q runs P ts F' H t x i 0 (.acc ⟨by_ c handleAt 4, .read .weak .ret v⟩) e) : ∃ a, HanT k q runs P ts F' H c 0 a ∧ H.Cause a e := by
  subst hc
  have mem12 {u : Thread k} (hw : wp u = 12) {y : Entry} (h : y ∈ start12) : y ∈ prog k q u.1 (wld runs u) (wp u) (ln u) := by
    refine in_before ?_; unfold before
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]
    exact List.mem_append_right _ h
  obtain ⟨ib, mb', rb, hlb, hsb⟩ := W.done_ D.seen.choose_spec.came (mem12 hw (y := ⟨0, 30, 1, .bar 747 2 416 true⟩) (.tail _ (.head _))) (Entry.lt_place.2 (by rw [hp]; plt))
  obtain ⟨ub, vb, h2, h3⟩ : ∃ u v, rb.own[2]? = some [arrEv t.1 2 416 416 u] ∧ rb.own[3]? = some [waitEv t.1 2 u v] := by have hd := hsb.is; unfold Is at hd; cases hd; exact ⟨_, _, rfl, rfl⟩
  obtain ⟨qb, Dq⟩ := W.there hsb D.ev (.inl hlb) (j := 3) (j1 := 0) (y1 := waitEv t.1 2 ub vb) (by rw [h3]; rfl)
  let u : Thread k := (t.1, ⟨384, by have := W.set.nthreads; omega⟩)
  have hwu : wp u = 12 := show 384 / 32 = 12 by decide
  have hlu : ln u = 0 := show 384 % 32 = 0 by decide
  obtain ⟨ia, ja, ra, ua, a, hra, hA, -, ha, -, hpath⟩ := W.V.gate (uses2 W.V W.L (W.clean 1 t.1) le_rfl) (t := t) rfl hsb.rec_ h2 Dq.ev (t' := u) rfl (show 384 < 416 by decide)
  rcases W.planned ha hra (.inl ⟨⟨[.bar t.1 2], _⟩, rfl, _, .head _, by simp⟩) with h | ⟨y, hy⟩
  · exact (h.no_bar hA).elim
  obtain ⟨s, n', w', hya⟩ := hy.is.at_bar hA
  have hs := (seldom (k := k) (q := q) (c := u.1) (W := wld runs u) (l := ln u) (W.wp_lt u)).all _ (W.ent hy.came)
  unfold Seldom at hs; rw [hya] at hs
  obtain ⟨i1, m1, r1, hl1, hs1⟩ := W.done_ hy.came (mem12 hwu (y := ⟨0, 30, 0, .alloc 746⟩) (.head _)) (by have := (hs.2 rfl).2; unfold Entry.lt; simp only; omega)
  obtain ⟨b1, h4⟩ : ∃ b1 : Nat, r1.own[4]? = some [.acc ⟨by_ u.1 handleAt 4, .write .weak b1⟩] := by
    have hd := hs1.is; unfold Is at hd
    cases hd with
    | allocLane h => exact (h hlu).elim
    | allocLead _ hb => exact ⟨_, rfl⟩
  obtain ⟨wv, Dw⟩ := W.there hs1 ha (.inl hl1) (j := 4) (j1 := 0) (y1 := .acc ⟨by_ u.1 handleAt 4, .write .weak b1⟩) (by rw [h4]; rfl)
  exact ⟨wv, .put (t := u) rfl hwu hlu rfl rfl Dw, W.ha.base_cause (((W.V.path Dw.ev ha (.inl hl1) (by simp [tcgen05, Dw.ev]) (by simp [tcgen05, ha, arrEv])).trans hpath).trans (W.V.path Dq.ev D.ev (.inl hlb) (by simp [tcgen05, Dq.ev, waitEv]) (by simp [tcgen05, D.ev])))
    (proxy_own Dw.ev (by simp)) (proxy_own D.ev (by simp))⟩

theorem han_turns (hp : handleAt ≤ p ∧ p < handleAt + 4) : Turns H c p (HanT k q runs P ts F' H c) := by
  have put_one {a b : E} (ha : HanT k q runs P ts F' H c 0 a) (hb : HanT k q runs P ts F' H c 0 b) : a = b := by
    cases ha with
    | put hc hw hl hx hp D =>
      cases hb with
      | put hc' hw' hl' hx' hp' D' =>
        obtain rfl := thr_eq hc hc' (hw.trans hw'.symm) (hl.trans hl'.symm)
        exact W.same_ev D D' (hp.trans hp'.symm) fun r h => by
          unfold Is at h; rw [hx] at h
          cases h with
          | allocLane h => exact (h hl).elim
          | allocLead _ hb => exact ⟨_, rfl⟩
  constructor
  · intro e hi hm hl
    cases W.at_ hi hm hl (by unfold handleAt at hp; omega) (.inl (by unfold handleAt at hp; omega)) with
    | @handle t x i j b hc h D hb =>
      have hR := (rare (W.wp_lt t)).all _ (W.ent D.seen.choose_spec.came)
      unfold Rare at hR
      rcases hb with ⟨v, hx, rfl, rfl⟩ | ⟨s, n, hx, hl, rfl, rfl⟩ <;> rw [hx] at hR
      · exact ⟨_, .get hc hR.1 hx hR.2 D⟩
      · exact ⟨_, .put hc hR.1 hl hx hR.2 D⟩
    | @told t x i n o v hc hx ho h D => rcases ho with rfl | rfl <;> simp only [handleAt, answerAt] at h hp <;> omega
    | @ask t x i op b' i0 r hc hx h K => simp only [handleAt, answerAt] at h hp; omega
    | @stv t x i o i' v hc _ hd _ h =>
      have hl := lane_lt t
      generalize x.place = pl at hd
      cases hd with | @piece t0 u i hw ht hu hi => have := pieceAt_ge u (rowOf (wp t) (ln t)) i; dsimp only at h; unfold handleAt at hp; omega
    | @fill t x i j op b b' i0 o o' y col row h' b0 hc hx hd h =>
      rw [hx] at hd; generalize x.place = pl at hd
      cases hd <;> simp only [qAt, kAt, handleAt] at h hp <;> omega
    | @send t x i op b' i0 o col row h' b0 s v hc hx hd h =>
      rw [hx] at hd; generalize x.place = pl at hd
      cases hd; simp only [outAt_, handleAt] at h hp; omega
    | keys _ _ _ ho h => rcases ho with rfl | rfl <;> simp only [qAt, kAt, handleAt] at h hp <;> omega
    | vals _ _ _ h => simp only [kAt, handleAt] at h hp; omega
    | @ld t x i o v hc hd h D | @st t x i o v hc _ hd h D =>
      have hl := lane_lt t
      generalize x.place = pl at hd
      cases hd <;> simp only [scaleAt, maxAt, rowOf, handleAt] at h hp <;> omega
  · rintro κ e (⟨-, -, -, -, -, D⟩ | ⟨-, -, -, -, D⟩) <;> · simp only [Exec.In, Exec.fp, D.ev, Ev.fp]; exact mem_by.2 ⟨p, rfl, hp⟩
  · rintro κ e (⟨-, -, -, -, -, D⟩ | ⟨-, -, -, -, D⟩) <;> exact not_init_own D.ev
  · rintro κ e (⟨hc, -, -, -, -, D⟩ | ⟨hc, -, -, -, D⟩)
    · exact ⟨.write D.ev, by simp only [originCta, D.ev]; rw [W.V.cta_own D.ev, hc]⟩
    · exact ⟨.read D.ev, by simp only [originCta, D.ev]; rw [W.V.cta_own D.ev, hc]⟩
  · rintro κ e (⟨-, -, -, -, -, D⟩ | ⟨-, -, -, -, D⟩)
    · exact ⟨fun _ => rfl, fun h => by simp [Exec.Reads, Exec.acc?, D.ev, Op.reads] at h⟩
    · exact ⟨fun h => by simp [Exec.Writes, Exec.acc?, D.ev, Op.writes] at h, fun _ => rfl⟩
  · rintro κ e (⟨-, -, -, -, -, D⟩ | ⟨-, -, -, -, D⟩) hw
    · exact ⟨_, by simp [Exec.wv, D.ev, Exec.acc?]; rfl⟩
    · simp [Exec.Writes, Exec.acc?, D.ev, Op.writes] at hw
  · intro κ κ' a b ha hb hlt hev
    have h0 : κ = 0 := by cases ha <;> cases hb <;> omega
    have h1 : κ' = 1 := by cases ha <;> cases hb <;> omega
    subst h0; subst h1
    obtain ⟨a', ha', h⟩ : ∃ a, HanT k q runs P ts F' H c 0 a ∧ H.Cause a b := by cases hb with | get hc hw hx hp D => exact W.handed hc hw hx hp D
    rwa [put_one ha ha']
  · intro κ a b ha hb hev
    have h0 : κ = 0 := by cases ha <;> omega
    subst h0; exact .inl (put_one ha hb)
  · intro κ e he hodd
    have h0 : κ = 1 := by cases he <;> omega
    subst h0
    cases he with
    | get hc hw hx hp D =>
      obtain ⟨a, ha, -⟩ := W.handed hc hw hx hp D
      exact ⟨a, 0, rfl, ha, by cases ha with | put _ _ _ _ _ D => simp [Exec.Writes, Exec.acc?, D.ev, Op.writes]⟩
end Play
end Lachesis.FA4Causal

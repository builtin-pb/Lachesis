import Kernels.FA4Causal.Heaps
import Kernels.FA4Causal.Whole

/-! # Every admitted execution is right -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-! ## A thread ends by its exit -/

noncomputable def stays (p : Nat) : Bool := match line p with
  | (g, .exit) => g == none
  | (_, .bra q) => Nat.ble (q + 1) 5840 && Nat.ble (p + 2) 5840
  | (_, .brx ..) => false
  | _ => Nat.ble (p + 2) 5840
set_option maxRecDepth 20000 in
theorem all_stay : ∀ p < 5840, stays p = true := by
  have : (List.range 5840).all stays = true := by decide +kernel
  exact fun p hp => List.all_eq_true.1 this p (List.mem_range.2 hp)

theorem last_exit (h : Setup k d q) {t : Thread k} {rs : List Rec} {z : State} (hr : Run (env k d t) (env k d t).start rs z) (hx : Exited (env k d t) z) (hq : ∀ r ∈ rs, r.fails = false) : ∃ i, i + 1 = rs.length ∧ rs[i]? = some ⟨[[.exit]], []⟩ := by
  rcases List.eq_nil_or_concat rs with rfl | ⟨rs', r, rfl⟩
  · obtain rfl : z = (env k d t).start := hr
    have := h.code t (i := 0) rfl
    unfold Exited at hx
    have h0 : (env k d t).start.pc = 0 := rfl
    rw [h0, this] at hx; cases hx
  · refine ⟨rs'.length, by simp, ?_⟩
    have hf := hq r (by simp)
    clear hq
    obtain ⟨s, hs, hv⟩ : ∃ s, Run (env k d t) (env k d t).start rs' s ∧ Valid (env k d t) s r z := by
      rw [List.concat_eq_append] at hr
      revert hr; generalize (env k d t).start = s0
      induction rs' generalizing s0 with
      | nil => rintro ⟨u, hv, rfl⟩; exact ⟨s0, rfl, hv⟩
      | cons a rs' ih => rintro ⟨u, hv, hr⟩; obtain ⟨s, h1, h2⟩ := ih u hr; exact ⟨s, ⟨u, hv, h1⟩, h2⟩
    obtain ⟨g, i, hc, hF⟩ := Warp.stepFacts hv
    have hl : s.pc < 5840 := by have := (List.getElem?_eq_some_iff.1 hc).1; rwa [h.length t] at this
    have hln : line s.pc = (g, i) := Option.some.inj ((h.code t (Nat.ble_eq_true_of_le hl)).symm.trans hc)
    have hst := all_stay s.pc hl
    have hpc := hF.pc hf
    have hz : ¬z.pc < 5840 := fun hlt => by
      have := h.code t (Nat.ble_eq_true_of_le hlt)
      unfold Exited at hx; rw [this] at hx; cases hx
    unfold stays at hst; rw [hln] at hst
    have key : (g, i) = (none, .exit) := by
      cases i with
      | exit => simp only [beq_iff_eq] at hst; rw [hst]
      | bra q =>
        exfalso
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hst
        have h1 := Nat.le_of_ble_eq_true h1
        have h2 := Nat.le_of_ble_eq_true h2
        unfold Warp.nextPc at hpc
        split at hpc <;> simp_all <;> omega
      | brx => simp at hst
      | _ =>
        exfalso
        have hst := Nat.le_of_ble_eq_true hst
        rcases Warp.nextPc_plain rfl hpc with h1 | h1
        · omega
        · unfold Warp.nextPc at hpc
          split at hpc <;> simp_all <;> omega
    cases key
    rw [(valid_exit hc hv).1]; simp

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' m n p c : Nat} {x x' : Item} {r r' : Rec} {e e' i0 e0 a b : E} {y y' : Ev Loc} {l : Loc}
include W

/-- In runs that are all as they should be, what a unit does is an entry's. -/
theorem all_work (hP : ∀ t, P t = runs t) {b' : Access Loc E .unit} (hev : H.ev e = .unit i0 b') : ∃ t x i j c b, Work k q runs P ts F' H t x i j c b b' i0 e := by
  rcases W.evu hev with h | ⟨-, t, i, y, r, h0, hr, hs⟩
  · exact h
  exfalso
  obtain ⟨t', i', n, j, r', y', b0, h0', hr', hy, hb, -⟩ := W.V.of_unit hev
  rw [h0] at h0'; injection h0' with h1 h2; subst h1; injection h2 with _ h2; subst h2
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  rcases (W.L t).path.at (show (P t)[i]? = some r by rw [hP]; exact hr) with ⟨-, h, -⟩ | ⟨x, -, h1, h2, -⟩
  · rw [h.1] at hb; cases hb
  · exact hs ⟨x, .inl h1, hr, h2⟩

omit W in
/-- Whatever a record issues it issues first. -/
theorem _root_.Lachesis.FA4Causal.Did.issue_first {c w l m : Nat} {a : Act} {r : Rec} {op : AsyncOp} (h : Did k q c w l m a r) (hb : (r.own[j]?).bind (·[j']?) = some (.issue op)) : j = 0 := by
  let mute : Ev Loc → Bool := fun | .issue _ => false | _ => true
  have h1 : (r.own.drop 1).all (·.all mute) = true := by
    cases h with
    | bar => rename_i w _ _ _; cases w <;> rfl
    | relinq | dealloc => by_cases h0 : l = 0 <;> simp only [met, h0, ↓reduceIte] <;> rfl
    | _ => rfl
  rcases j with _ | j
  · rfl
  obtain ⟨st, h2, h3⟩ := Option.bind_eq_some_iff.1 hb
  have h4 : st ∈ r.own.drop 1 := List.mem_of_getElem? (i := j) (by rw [List.getElem?_drop, Nat.add_comm]; exact h2)
  have := List.all_eq_true.1 (List.all_eq_true.1 h1 st h4) _ (List.mem_of_getElem? h3)
  cases this
theorem issue_first {op : AsyncOp} (D : Do k q runs P ts F' H t x i j (.issue op) i0) : j = 0 := by
  obtain ⟨⟨r1, hs1⟩, hev⟩ := D
  obtain ⟨_, r2, h5, h6, j1, h7⟩ := W.V.of_own hev
  cases h5; rw [hs1.rec_] at h6; cases h6
  exact Did.issue_first hs1.is h7

/-- The one entry that issues requests. -/
theorem ask_of {r0 : Nat} (D : Do k q runs P ts F' H t x i 0 (.issue (.tryCancel r0)) i0) : x.act = .ask ∧ wp t = 14 ∧ ln t = (wld runs t).lead 14 ∧ ∃ t0 < (wld runs t).T, x.place = (t0 + 1, (wld runs t).n k q t.1 t0, 3) := by
  have hx : x.act = .ask := by
    obtain ⟨⟨r1, hs1⟩, hev⟩ := D
    obtain ⟨_, r2, h5, h6, j1, h7⟩ := W.V.of_own hev
    cases h5; rw [hs1.rec_] at h6; cases h6
    have hd := hs1.is; unfold Is at hd
    generalize x.act = a at hd
    cases hd <;> first | rfl | (exfalso; rcases j1 with _ | _ | j1 <;> simp [met] at h7; done) | (exfalso; simp at h7; done)
  have hR := (rare (W.wp_lt t)).all _ (W.ent D.seen.choose_spec.came)
  unfold Rare at hR; rw [hx] at hR
  exact ⟨hx, hR⟩

/-- **What the scheduler's unit writes for a request lands while the block runs.** -/
theorem life (hX : (k.prog d).Executes runs H) (hP : ∀ t, P t = runs t) (hR : ∀ t, Run (env k d t) (env k d t).start (runs t) (z t)) (hD : Done k d runs F' z) (h : H.CancelIn e l) : H.InLifetime (H.home l) e := by
  obtain ⟨hl, i0, r0, hi, ho⟩ := h
  obtain ⟨b', hev⟩ : ∃ b', H.ev e = .unit i0 b' := by cases he : H.ev e <;> simp [Exec.issueOf, he] at hi; subst hi; exact ⟨_, rfl⟩
  obtain ⟨t, x, i, j, op, b, K⟩ := W.all_work hP hev
  obtain rfl : op = .tryCancel r0 := by simpa [Exec.asyncOp, K.issue.ev] using ho
  obtain ⟨hx, hw, hln, t0, ht0, hp⟩ := W.ask_of K.issue
  have hloc : ∃ p, l = sm t.1 p := by
    have hl' : l ∈ b.fp := by rw [← K.fp]; simpa [Exec.In, Exec.fp, hev] using hl
    have hA := K.acc; rw [hx] at hA
    cases hA <;> · obtain ⟨p, h, -⟩ := mem_by.1 hl'; exact ⟨p, h⟩
  obtain ⟨p, rfl⟩ := hloc
  rw [(W.home_sm _ _).2]
  refine ⟨⟨i0, ⟨_, _, _, _, K.issue.ev⟩, W.V.cta_own K.issue.ev, .inr (.single (.inl (.inr (.inl hi))))⟩, ?_⟩
  -- the thread itself reads the answer, and then exits
  obtain ⟨hF, hxd⟩ := hD.over t (W.ran K.issue)
  obtain ⟨i1, m1, r1, hs1⟩ := W.seen_all hF (in_ans (W.wp_lt t) ht0 (.tail _ (.head _)))
  obtain ⟨v, v', hown⟩ : ∃ v v', r1.own = [[.acc ⟨by_ t.1 answerAt 8, .read .weak .ret v⟩, .acc ⟨by_ t.1 (answerAt + 8) 8, .read .weak .ret v'⟩]] := by have hd := hs1.is; unfold Is at hd; cases hd; exact ⟨_, _, rfl⟩
  obtain ⟨e1, he1⟩ := hX.own_event (t := t) (i := i1) (k := 0) (j := 0) (x := .acc ⟨by_ t.1 answerAt 8, .read .weak .ret v⟩) (by simp [ownAt, hs1.rec_, hown])
  have D1 : Do k q runs P ts F' H t _ i1 0 _ e1 := ⟨⟨_, hs1⟩, he1⟩
  obtain ⟨u, xa, ia, r2, b2, i2, a, s, hcu, hwu, hlu, hxa, hpa, K1, h3, -, h5, -, h6, h7⟩ := W.asked (t0 := t0) (t1 := t0) D1 (.inl (W.tc_free he1 rfl)) rfl ht0 le_rfl (.inr ⟨rfl, .inr ⟨rfl, Nat.lt_succ_self _⟩⟩)
  obtain rfl := thr_eq (c := t.1.val) rfl hcu (hw.trans hwu.symm) (hln.trans hlu.symm)
  obtain rfl := W.same_ev K.issue K1.issue (hp.trans hpa.symm) fun r h => by unfold Is at h; rw [hx] at h; cases h; exact ⟨_, rfl⟩
  have hcause : H.BaseCause e s ∨ e = s := by
    have hA := K.acc; rw [hx] at hA
    cases hA with
    | askW =>
      left
      obtain ⟨j', b3, h8, h9, h10⟩ := K.uniq K1.ev
      rw [K1.write _ _ rfl] at h9; rw [hx] at h8
      cases h8 with
      | askW => rw [← h10 rfl]; exact h3
      | askS => cases h9
    | askS =>
      right
      obtain ⟨bs, hs⟩ : ∃ bs, H.ev s = .unit i0 bs := by cases he : H.ev s <;> simp [Exec.issueOf, he] at h6; subst h6; exact ⟨_, rfl⟩
      obtain ⟨j', b3, h8, h9, h10⟩ := K.uniq hs
      rw [show bs.op.obj = true by simpa [Exec.obj, acc?, hs] using h7] at h9; rw [hx] at h8
      cases h8 with
      | askW => cases h9
      | askS => exact (h10 rfl).symm
  obtain ⟨ix, h8, h9⟩ := last_exit W.set (hR t) hxd fun r hr => (W.L t).path.passes r (by rw [hP]; exact hr)
  obtain ⟨ex, hex⟩ := hX.own_event (t := t) (i := ix) (k := 0) (j := 0) (x := .exit) (by simp [ownAt, h9])
  have hlt : i1 < ix := by
    have := (List.getElem?_eq_some_iff.1 hs1.rec_).1
    rcases Nat.lt_or_eq_of_le (show i1 ≤ ix by omega) with h | h
    · exact h
    · subst h; rw [hs1.rec_] at h9; cases h9; cases hown
  have hpe := h5.trans (W.V.path he1 hex (.inl hlt) (W.tc_free he1 rfl) (by simp [tcgen05, hex]))
  refine ⟨ex, ⟨_, _, _, hex⟩, W.V.cta_own hex, .inl ?_⟩
  rcases hcause with h | rfl
  · exact h.path hpe
  · exact BasePath.reach hpe

/-- In runs that are all as they should be, what is no reading of a parameter and no exit is an entry's. -/
theorem all_do (hP : ∀ t, P t = runs t) (hev : H.ev e = .own t (t, i) j y) (hy : ¬QuietEv y) : ∃ x, Do k q runs P ts F' H t x i j y e := by
  obtain ⟨_, r, h1, hr, j', hj⟩ := W.V.of_own hev
  cases h1
  rcases (W.L t).path.at (show (P t)[i]? = some r by rw [hP]; exact hr) with ⟨-, h, -⟩ | ⟨x, -, h1, h2, -⟩
  · exfalso
    obtain ⟨-, h | ⟨st, h, hq⟩⟩ := h
    · rw [h] at hj; simp at hj
    · rw [h] at hj; rcases j with _ | j <;> simp at hj
      exact hy (hq _ (List.mem_of_getElem? hj))
  · exact ⟨x, ⟨r, .inl h1, hr, h2⟩, hev⟩

/-- A request is answered by what the block learns. -/
theorem ask_resp {r0 t0 : Nat} (D : Do k q runs P ts F' H t x i 0 (.issue (.tryCancel r0)) i0) (ht : t0 < (wld runs t).T) (hp : x.place = (t0 + 1, (wld runs t).n k q t.1 t0, 3)) : r0 = (wld runs t).resp t0 := by
  obtain ⟨hx, -⟩ := W.ask_of D
  obtain ⟨⟨r1, hs1⟩, hev⟩ := id D
  obtain ⟨u, rfl⟩ : ∃ u, r1 = askRec t.1 r0 u := by
    obtain ⟨_, r2, h5, h6, j1, h7⟩ := W.V.of_own hev
    cases h5; rw [hs1.rec_] at h6; cases h6
    have hd := hs1.is; unfold Is at hd; rw [hx] at hd
    cases hd; rcases j1 with _ | j1 <;> simp at h7
    subst h7; exact ⟨_, rfl⟩
  obtain ⟨hle, F, hF⟩ := W.came_split hs1.came
  have hR := (upto W.V W.L (u := t) hle).1.round
  rw [notes_at W.set hF] at hR
  have hxt : x.t = t0 + 1 := by simp only [Entry.place, Prod.mk.injEq] at hp; exact hp.1
  have hrd : round_ t.1 (runs t) i = t0 := by rw [hR, hxt]; unfold wld at ht; omega
  have := (asked_ W.V W.L (W.clean _ t.1) (m := t0) ht rfl hs1.rec_ hev hrd.le).2
  rw [hrd] at this; exact this

/-- **After a refusal is read nobody asks again.** -/
theorem no_retry (hP : ∀ t, P t = runs t) : ¬H.RetryCancel := by
  rintro ⟨i1, w, l, rd, i2, hiw, hnr, hrf, ⟨t, rr, j, y, hrd⟩, hcc, hnb, t1, q1, k1, r1, t2, q2, k2, r2, h1, hans, h2, hne⟩
  obtain ⟨hww, hrr, hwl, hrl⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨b', hw⟩ : ∃ b', H.ev w = .unit i1 b' := by cases he : H.ev w <;> simp [Exec.issueOf, he] at hiw; subst hiw; exact ⟨_, rfl⟩
  obtain ⟨tw, x, i, j', op, b, K⟩ := W.all_work hP hw
  have h3 := K.issue.ev.symm.trans h1
  injection h3 with h4 h5 h6 h7; subst h4; subst h5; subst h6; injection h7 with h7; subst h7
  obtain ⟨hx, -⟩ := W.ask_of K.issue
  -- the byte is one of the answer's, and its reader a thread that reads the answer
  obtain ⟨p, rfl, hp⟩ : ∃ p, l = sm tw.1 p ∧ answerAt ≤ p ∧ p < answerAt + 16 := by
    have hl' : l ∈ b.fp := by rw [← K.fp]; simpa [Exec.In, Exec.fp, hw] using hwl
    have hA := K.acc; rw [hx] at hA
    cases hA with
    | askW => exact mem_by.1 hl'
    | askS => have := K.rmw _ _ _ _ rfl; exact (hnr (by simp [Exec.Reads, acc?, hw, this, Op.reads])).elim
  have S := W.ans_turns (c := tw.1.val) hp
  have hni : ¬H.IsInit rd := not_init_own hrd
  obtain ⟨κ, hκ⟩ := S.cls hni (.inl hrr) hrl
  have hodd := (S.even hκ).2 hrr
  obtain ⟨m, rfl⟩ : ∃ m, κ = 2 * m + 1 := ⟨κ / 2, by omega⟩
  have hTw := S.reads W.ha hκ (by omega) hrf
  generalize hk : 2 * m + 1 = κ at hκ
  cases hκ with
  | ask => omega
  | @told t' xr ir o v m' r' _ hc hxr hm hpr ho ho' D =>
  obtain rfl : m = m' := by omega
  generalize hk' : 2 * m = κ at hTw
  cases hTw with
  | told => omega
  | @ask t3 x3 i3 op3 b3 i9 r3 m3 _ hc3 hw3 hl3 hx3 hm3 hp3 K3 =>
  obtain rfl : m = m3 := by omega
  have h3 := K3.ev.symm.trans hw; injection h3 with h3 _; subst h3
  have h3 := K3.issue.ev.symm.trans h1
  injection h3 with h4 h5 _ h7; subst h4; injection h5 with _ h5; subst h5; injection h7 with h7; subst h7
  have hr1 := W.ask_resp K3.issue hm3 hp3
  -- so it was the last tile
  have hlast : (wld runs t3).T = m + 1 := by
    have hL := W.lawful K3.issue.seen.choose_spec.rec_
    by_contra hne
    obtain ⟨c', -, h⟩ := hL.yes m (by change m < (world runs t3.1).T at hm3; change ¬(world runs t3.1).T = m + 1 at hne; change m + 1 < (world runs t3.1).T; omega)
    have hans' : clcAnswer k.clusters r1 = some none := by
      obtain ⟨_, _, _, _, _, _, _, _, _, h9⟩ := id W.he; rw [h9] at hans; exact hans
    rw [← hr1, hans'] at h; cases h
  -- the other request
  obtain ⟨i4, _, rfl, -⟩ := W.V.of_own h2
  obtain ⟨x4, D4⟩ := W.all_do hP h2 (fun h => h)
  obtain rfl := W.issue_first D4
  obtain ⟨hx4, hw4, hl4, n, hn, hp4⟩ := W.ask_of D4
  have hcb : t2.1.val = t3.1.val := by rw [W.V.cta_own h2, W.V.cta_own D.ev, hc] at hcc; exact hcc.symm
  have hnm : n ≤ m := by rw [wd_c hcb] at hn; change n < (wld runs t3).T at hn; omega
  rw [wd_c hcb] at hn hp4 hl4; rw [hcb] at hp4
  rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
  · obtain rfl := thr_eq hcb rfl (hw4.trans hw3.symm) (hl4.trans hl3.symm)
    obtain ⟨rfl, -⟩ := W.one D4.seen.choose_spec.came K3.issue.seen.choose_spec.came (hp4.trans hp3.symm)
    exact hne rfl
  · obtain ⟨u, xa, ia, r5, b5, i5, a5, s5, hcu, hwu, hlu, hxa, hpa, K5, -, -, -, hbef, -⟩ := W.asked (t0 := n) (t1 := m) D (.inl (W.tc_free D.ev rfl)) hc hm hnm (by rw [hpr]; plt)
    obtain rfl := thr_eq hcb hcu (hw4.trans hwu.symm) (hl4.trans hlu.symm)
    obtain rfl := W.same_ev D4 K5.issue (hp4.trans hpa.symm) fun r h => by unfold Is at h; rw [hx4] at h; cases h; exact ⟨_, rfl⟩
    exact hnb (.inr hbef)

/-! ## All that is done -/

omit W in
theorem _root_.Lachesis.FA4Causal.by_ne {c o n : Nat} (hn : 0 < n) : by_ c o n ≠ [] := List.ne_nil_of_mem (mem_by.2 ⟨o, rfl, le_rfl, by omega⟩)

/-- What updates a barrier arrives there. -/
theorem updates (hP : ∀ t, P t = runs t) (h : H.mbUpdate a) : ∃ c wd, (bars k q runs P ts F' H c).Arr wd a := by
  -- an arrival at a word of memory
  have key {t : Thread k} {x : Item} {i o : Nat} (hs : Came P ts F' t i x) (hcm : comes x.act = true) (hd : ∀ (wd : Wd) p, wd.Does p x.act → p < wd.mode.slots → wd.isBar = false ∧ o = wd.off) (hi : ¬H.IsInit a) (hw : H.Writes a) (hr : H.Reads a) (hf : H.fp a = mb t.1 o) : ∃ c wd, (bars k q runs P ts F' H c).Arr wd a := by
    obtain ⟨wd, m, p, h3, h4⟩ := (W.ent_arrives hs).all hcm
    have h5 := h3.ok (W.wp_lt t) (lane_lt _) fun w => W.lead_lt _ w
    obtain ⟨h6, rfl⟩ := hd wd p h4 h5.2
    have e2 : wd.fp t.1 = mb t.1 wd.off := by cases wd <;> first | rfl | cases h6
    rcases W.live (c := t.1.val) h5.1 hi (.inr hw) ⟨sm t.1 wd.off, by rw [e2]; exact mem_mb.2 (by omega), by rw [Exec.In, hf]; exact mem_mb.2 (by omega)⟩ with ⟨_, _, _, _, -, -, -, D⟩ | h
    · simp [Exec.Reads, acc?, D.ev, Op.reads] at hr
    · exact ⟨_, _, h.arr hw⟩
  cases hev : H.ev a with
  | init l v => simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h
  | own t rr j y =>
    obtain ⟨i, r, rfl, hr, j', hj⟩ := W.V.of_own hev
    cases y with
    | acc b =>
      obtain ⟨x, D⟩ := W.all_do hP hev (by
        intro hq; obtain ⟨fp, op⟩ := b
        unfold QuietEv at hq; split at hq
        · rename_i heq; cases heq; simp [Exec.mbUpdate, Exec.upd?, acc?, hev, Op.mapR] at h
        · rename_i heq; cases heq
        · exact hq)
      obtain ⟨⟨r', hs⟩, -⟩ := D
      have hA := hs.is.oacc (Option.some.inj (hr.symm.trans hs.rec_) ▸ hj)
      have ky := fun {o} => key (o := o) hs.came
      generalize x.act = act at hA ky
      cases hA with
      | arrive => exact ky rfl (fun wd p h hp => ⟨(h.arrive hp).1, (h.arrive hp).2.1⟩) (not_init_own hev) (by simp [Exec.Writes, acc?, hev, Op.writes]) (by simp [Exec.Reads, acc?, hev, Op.reads]) (by simp [Exec.fp, hev, Ev.fp])
      | _ => simp [Exec.mbUpdate, Exec.upd?, acc?, hev, Op.mapR] at h
    | _ => simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h
  | unit i0 b' =>
    obtain ⟨t, x, i, j, op, b, K⟩ := W.all_work hP hev
    have hA := K.acc
    have ky := fun {o} => key (o := o) K.issue.seen.choose_spec.came
    have hr := K.read; have hwr := K.write; have hcp := K.copy; have hrm := K.rmw; have hfp := K.fp
    have hi : ¬H.IsInit a := by rintro ⟨_, _, h⟩; rw [hev] at h; cases h
    generalize x.act = act at hA ky hcp
    obtain ⟨fp, op'⟩ := b'
    simp only at hr hwr hcp hrm hfp
    have rd {s : Strength Rd} {u : Use .unit} {v : Val} (h' : op' = .read s u v) : False := by subst h'; simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h
    have cp {q : E} (h' : op' = .copy q) : False := by subst h'; simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h
    have wt {s : Strength Wr} {n : Nat} (h' : op' = .write s n) : False := by subst h'; simp [Exec.mbUpdate, Exec.upd?, acc?, hev] at h
    have sig {o : Nat} {s : Strength (Rd × Wr)} {u : Upd} {w : Option (Use .unit)} {v : Val} (h' : op' = .rmw s u w v) (hf : fp = mb t.1 o) (hcm : comes act = true) (hd : ∀ (wd : Wd) p, wd.Does p act → p < wd.mode.slots → wd.isBar = false ∧ o = wd.off) : ∃ c wd, (bars k q runs P ts F' H c).Arr wd a := by
      subst h'
      exact ky hcm hd hi (by simp [Exec.Writes, acc?, hev, Op.writes]) (by simp [Exec.Reads, acc?, hev, Op.reads]) (by simp [Exec.fp, hev, hf])
    cases hA with
    | loadR | storeR | tcld => exact (rd (hr _ _ _ rfl)).elim
    | loadW | storeW => obtain ⟨_, _, _, h1, -⟩ := hcp _ rfl; exact (cp h1).elim
    | loadZ | tcst | askW => exact (wt (hwr _ _ rfl)).elim
    | loadS => exact sig (hrm _ _ _ _ rfl) hfp rfl fun wd p h hp => ⟨(h.load hp).1, (h.load hp).2.1⟩
    | commit => exact sig (hrm _ _ _ _ rfl) hfp rfl fun wd p h hp => ⟨(h.commit hp).1, (h.commit hp).2.1⟩
    | askS => exact sig (hrm _ _ _ _ rfl) hfp rfl fun wd p h hp => by obtain ⟨rfl, rfl⟩ := h.ask hp; exact ⟨rfl, rfl⟩
    | scores hU ha | sums hU ha =>
      rcases hU.cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨-, _, rfl⟩ | ⟨_, rfl⟩
      · exact (rd (hr _ _ _ rfl)).elim
      · exact (rd (hr _ _ _ rfl)).elim
      · exact (rd (hr _ _ _ rfl)).elim
      · exact (wt (hwr _ _ rfl)).elim

/-- No barrier is updated in a phase that nobody waited for. -/
theorem no_window (hP : ∀ t, P t = runs t) : ¬H.UnwaitedPhase := by
  rintro ⟨a, hmb, hpos, hn⟩
  obtain ⟨c, w, m, p, ha⟩ := W.updates hP hmb
  have R := W.rules c
  have hd : ∀ e, (bars k q runs P ts F' H c).dom e := fun _ => trivial
  have hp := ((R.good W.ha a).arr ha).phase
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨q', hq, hbef, heq⟩ := R.return_path W.ha ha
    have ha' : (bars k q runs P ts F' H c).Arr w a := ⟨_, _, ha⟩
    have hq' : (bars k q runs P ts F' H c).Wait w q' := ⟨_, hq⟩
    obtain ⟨z0, hw⟩ := R.word w ⟨a, .inl ha'⟩
    have hr := R.waiting W.ha hw hq'
    have hfp : H.SameFp q' a := fun l => (hr.fp l).trans (hw.arr a ha' l).symm
    rcases R.test hq with ⟨_, hc⟩ | ⟨hnamed, _⟩
    · exact hn ⟨q', (hc.returns W.ha).query _ rfl, hfp, heq.trans hp.symm, .inr hbef, hw.no_reset hd R W.ha ha' hr⟩
    have hu := ((R.update ha).modifies (Mode.upd_obj ..)).update
    cases he : (bars k q runs P ts F' H c).mode w <;> simp [he, Mode.named] at hnamed
    simp [Exec.mbUpdate, hu, he, Mode.upd] at hmb

/-- An access of no place at all is one of data. -/
theorem empties (hP : ∀ t, P t = runs t) (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hfp : H.fp e = []) : H.Data e ∧ (H.Writes e → (H.wv e).owed = false) := by
  cases hev : H.ev e with
  | init l v => exact (hi ⟨_, _, hev⟩).elim
  | own t rr j y =>
    exfalso
    obtain ⟨i, r, rfl, hr, j', hj⟩ := W.V.of_own hev
    obtain ⟨b, rfl⟩ : ∃ b, y = .acc b := by cases y <;> simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hm ⊢
    have hf : b.fp = [] := by simpa [Exec.fp, hev, Ev.fp] using hfp
    obtain ⟨x, ⟨r', hs⟩, -⟩ := W.all_do hP hev (by
      intro hq; obtain ⟨fp, op⟩ := b
      unfold QuietEv at hq; split at hq
      · rename_i heq; cases heq; exact hq.1 hf
      · rename_i heq; cases heq
      · exact hq)
    have hA := hs.is.oacc (Option.some.inj (hr.symm.trans hs.rec_) ▸ hj)
    have nc : cells t.1 ≠ [] := List.ne_nil_of_mem (a := .cell t.1 0 0) (in_cells.2 ⟨0, by decide, 0, by decide, rfl⟩)
    generalize x.act = act at hA
    cases hA with
    | meetA | meetW | barA | barW | wg | room | relinq | free => cases hf
    | grant | freeCells => exact nc hf
    | stl hg => exact absurd ((congrArg List.length hf).symm.trans hg.1) (by simp)
    | _ => exact by_ne (by decide) hf
  | unit i0 b' =>
    obtain ⟨t, x, i, j, op, b, K⟩ := W.all_work hP hev
    have hf : b.fp = [] := by rw [← K.fp]; simpa [Exec.fp, hev] using hfp
    have hA := K.acc
    have hr := K.read; have hwr := K.write
    have rd {o : AsyncOperand} {v : Val} (h' : b.op = .read .weak (.feed o) v) : H.Data e ∧ (H.Writes e → (H.wv e).owed = false) := by
      have := hr _ _ _ h'; obtain ⟨fp, op'⟩ := b'; simp only at this; subst this
      exact ⟨.unit_read hev, by simp [Exec.Writes, acc?, hev, Op.writes]⟩
    have wt {n : Nat} (h' : b.op = .write .weak n) : H.Data e ∧ (H.Writes e → (H.wv e).owed = false) := by
      have := hwr _ _ h'; obtain ⟨fp, op'⟩ := b'; simp only at this; subst this
      exact ⟨.unit_write hev, fun _ => by simp [Exec.wv, acc?, hev, Val.owed]⟩
    generalize hx : x.act = act at hA
    cases hA with
    | loadR | storeR | tcld => exact rd rfl
    | loadZ | tcst | askW => exact wt rfl
    | loadW =>
      obtain ⟨-, -, -, -, h1, n, hn⟩ := W.fill_acc rfl ⟨_, _, _, _, _, _, _, hx⟩ K rfl rfl
      exact ⟨h1, fun _ => by rw [hn]; rfl⟩
    | loadS | commit | askS => exact (by_ne (by decide) hf).elim
    | storeW hm =>
      obtain ⟨e1, b1', b1, hop, hev1, hA1, hf1, hr1⟩ := K.copy _ rfl
      rw [hx] at hA1
      obtain ⟨fp, op'⟩ := b'; simp only at hop; subst hop
      cases hA1 with
      | storeR hm1 =>
        have hop1 := hr1 _ _ _ rfl
        obtain ⟨n, hn⟩ : ∃ n, H.rv e1 = .num n := by
          refine (W.ha.wf.rv_wf e1 (by simp [Exec.Reads, acc?, hev1, hop1, Op.reads])).number fun w l hrf => ?_
          have hl := (W.ha.wf.rf_wf _ _ _ hrf).2.2.2
          have h0 : b1'.fp = [] := by
            rw [hf1]; refine List.eq_nil_of_length_eq_zero ?_
            have h1 : (_ : Fp).length = _ := congrArg List.length (hm1.fixed.1.trans hm.fixed.1.symm)
            rw [h1, hm.length]; exact congrArg List.length hf
          simp [Exec.In, Exec.fp, hev1, h0] at hl
        exact ⟨.copy hev, fun _ => by simp [Exec.wv, acc?, hev, hn, Val.owed]⟩
    | scores hU ha | sums hU ha =>
      rcases hU.cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨-, _, rfl⟩ | ⟨_, rfl⟩
      · exact rd rfl
      · exact rd rfl
      · exact rd rfl
      · exact wt rfl

/-- **Every place is used well.** -/
theorem kept (hX : (k.prog d).Executes runs H) (hP : ∀ t, P t = runs t) (hL : (k.prog d).Complete runs → Done k d runs F' z) (hi : ¬H.IsInit e) (hm : H.IsMemOp e) (hl : H.In e l) : H.Protected l ((k.prog d).Complete runs) := by
  by_cases h1 : ∃ c p, l = sm c p
  · obtain ⟨c, p, rfl⟩ := h1; exact W.protect_shared hi hm hl
  by_cases h2 : ∃ c r p, l = .cell c r p
  · obtain ⟨c, r, p, rfl⟩ := h2
    obtain ⟨h3, h4, -⟩ := W.cel_at hP hi hl
    exact W.protect_cell hP h3 h4
  by_cases h3 : ∃ i o, l = .heap i o
  · obtain ⟨n, o, h3⟩ := h3; exact W.kept_heap hX h3
  by_cases h4 : Fixed l
  · obtain ⟨v, -, j, -, h4⟩ := id h4; exact W.kept_par hX hi hm hl h4
  by_cases h5 : ∃ c w m, l = .meet c w full m
  · obtain ⟨c, w, m, rfl⟩ := h5; exact W.protect_meeting c w m
  push Not at h1 h2 h3 h5
  obtain ⟨t, x, i, j, b, D, hA, hf⟩ := W.word_use hi hl h1 h2 h3 h4 h5 hm
  have nb {c' o n : Nat} (h : l ∈ by_ c' o n) : False := by obtain ⟨p, h, -⟩ := mem_by.1 h; exact h1 _ _ h
  have nc {c' : Nat} (h : l ∈ cells c') : False := by obtain ⟨_, _, h⟩ := mem_cells h; exact h2 _ _ _ h
  have bar {b' : BarId} (hx : ∃ s n w', x.act = .bar s b' n w') (h : l = .bar t.1 b') : H.Protected l ((k.prog d).Complete runs) := by
    subst h
    by_cases h0 : b' = 0
    · subst h0; exact W.protect_bar0 _
    by_cases h2 : b' = 2
    · subst h2; exact W.protect_bar2 _
    obtain ⟨s, n, w', hx⟩ := hx
    obtain ⟨wd, m, p, h6, h7⟩ := (W.ent_arrives D.seen.choose_spec.came).all (by rw [hx]; simp only [comes, Bool.and_eq_true, bne_iff_ne]; exact ⟨h0, h2⟩)
    obtain ⟨z', rfl, rfl, -⟩ := (hx ▸ h7 : wd.Does p _).bar
    exact W.protect_word (wd := .bar z') (h6.ok (W.wp_lt t) (lane_lt _) fun w => W.lead_lt _ w).1 (.head _)
  generalize hx : x.act = act at hA bar
  cases hA with
  | meetA | meetW => exact (h5 _ _ _ (List.mem_singleton.1 hf)).elim
  | barA | barW => exact bar ⟨_, _, _, rfl⟩ (List.mem_singleton.1 hf)
  | wg => rw [List.mem_singleton.1 hf]; exact W.protect_wg hX (fun h => (hL h).over) fun h => (hL h).all
  | room | relinq | free => rw [List.mem_singleton.1 hf]; exact W.protect_alloc hP hX fun h => (hL h).over
  | grant | freeCells => exact (nc hf).elim
  | stl hg =>
    obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 hf
    obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte (hg.2 j' _ hj'); exact (h3 _ _ h).elim
  | _ => exact (nb hf).elim

/-- **Every admitted execution is right**: nothing goes wrong, and it leaves no fault when it is over. -/
theorem right (hX : (k.prog d).Executes runs H) (hP : ∀ t, P t = runs t) (hR : ∀ t, Run (env k d t) (env k d t).start (runs t) (z t)) (hL : (k.prog d).Complete runs → Done k d runs F' z) : ¬H.Wrong ∧ ((k.prog d).Complete runs → ¬H.Faulty) := by
  obtain ⟨hRa, hF, hI, hC⟩ := hX.checked_of_lifetime W.ha (k.init_owed d) (fun hd {e l} h => W.life hX hP hR (hL hd) h) (fun _ {e} hi hm hfp => W.empties hP hi hm hfp) fun hi hm hl => W.kept hX hP hL hi hm hl
  have ok : ¬H.Wrong := by
    rintro (h | ⟨r, hobj, w, l, hrf, hleft⟩ | h | h | h | h)
    · exact hRa h
    · obtain ⟨_, hv⟩ := hF.source W.ha hobj hrf
      rw [hv] at hleft; cases hleft.1
    · exact W.no_window hP h
    · exact hI h
    · exact W.no_retry hP h
    · obtain ⟨t, r, hm, h⟩ := hX.failed_iff.1 h
      exact Bool.noConfusion (((W.L t).path.passes r (by rw [hP]; exact hm)).symm.trans (StepOut.fails_iff.2 h))
  exact ⟨ok, fun hdone h => h.elim ok fun h => h.elim (hC hdone).1 (hC hdone).2⟩
end Play

/-- **Every admitted execution of runs is right.** -/
theorem admitted (h : Setup k d q) (hr : (k.prog d).Runs runs) (he : (k.prog d).Executes runs H) (ha : H.Admitted) :
    (∀ t, (runs t).length ≤ enough q + 400) ∧ ¬H.Wrong ∧ ((k.prog d).Complete runs → ¬H.Faulty) := by
  obtain ⟨P, Q, ts, F', z, W, hP, hb, hz, hL⟩ := plays h hr he ha
  exact ⟨hb, W.right he hP hz hL⟩
end Lachesis.FA4Causal

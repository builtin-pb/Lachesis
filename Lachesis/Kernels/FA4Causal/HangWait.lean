import Kernels.FA4Causal.HangGo
import Kernels.FA4Causal.Laws
import Kernels.FA4Causal.Ring.Last

/-! # The barriers of the tiles let the first of their waits go -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call}

/-- The thread of a block at a warp's lane. -/
theorem thread_at (h : Setup k d q) (t : Thread k) {w l : Nat} (hw : w < 16) (hl : l < 32) : ∃ u : Thread k, u.1 = t.1 ∧ wp u = w ∧ ln u = l :=
  ⟨(t.1, ⟨32 * w + l, by rw [h.nthreads]; omega⟩), rfl, by change (32 * w + l) / 32 = w; omega, by change (32 * w + l) % 32 = l; omega⟩

/-- At `bar.sync` a lane's own arrival is of the phase whose end it waits for. -/
theorem Waits_.own_bar {c : Nat} {W : World} {w l z m : Nat} {en : Entry} (h : Waits_ k q c W w l (.bar z) m en) : ∃ n p, m = n + 1 ∧ Arrives_ k q c W w l (.bar z) n p en.place := by
  cases h with
  | bar0 hw ht ha => exact ⟨_, _, rfl, .bar0' hw ht ha⟩
  | bar hw ht h1 hj ha => exact ⟨_, _, rfl, .bar' hw ht h1 hj ha⟩

namespace Hang
variable {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (A : Hang k d q runs G D P Q ts F' z) {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) (hH : H.Admitted)
  {t u : Thread k} {i i' j j' m n c p : Nat} {x x' : Item} {en : Entry} {b e : E} {v : Ev Loc} {acc : Access Loc Empty .thread} {wd : Wd}
include A hp hH

/-- An update of a barrier by an entry that the table has is its seat's. -/
theorem seat_of (hO : wd.Ok) {pl : Place} (hA : Arrives_ k q u.1 (wld runs u) (wp u) (ln u) wd n p pl) (hx : x.place = pl) (hc : Came P ts F' u i x) {a : {e // D e}} (hw : H.Writes a) (hr : H.Reads a) (hi : ¬H.IsInit a) (hl : ∃ l ∈ wd.fp u.1, H.In a l)
    (hs : (∃ j v, H.ev a = .own u (u, i) j v) ∨ ∃ i0 j v, H.issueOf a = some i0 ∧ H.ev i0 = .own u (u, i) j v) : (bars k q runs P ts F' H u.1).arr wd n p a := by
  have W := A.play hp hH
  obtain ⟨l, hl1, hl2⟩ := hl
  have rd {t : Thread k} {x : Item} {i j : Nat} {b : Access Loc Empty .thread} (D' : Do k q runs P ts F' H t x i j (.acc b) a) (h : b.op.writes = false) : False := by simp [Exec.Writes, acc?, D'.ev] at hw; rw [h] at hw; cases hw
  cases W.at_word hO hi (.inr hw) hl1 hl2 with
  | init _ _ _ D' => simp [Exec.Reads, acc?, D'.ev, Op.reads] at hr
  | test _ _ _ D' => simp [Exec.Writes, acc?, D'.ev, Op.writes] at hw
  | wait _ _ D' => simp [Exec.Writes, acc?, D'.ev, Op.writes] at hw
  | @hit t' x' i' n' p' e0 hct h =>
    -- it is of this record
    obtain ⟨y, D0, hsrc⟩ := h.src
    have h1 : t' = u ∧ i' = i := by
      rcases hsrc with rfl | ⟨-, hiss, -⟩
      · rcases hs with ⟨j, v, he⟩ | ⟨i0, j, v, he, -⟩
        · have := D0.ev.symm.trans he
          simp only [Event.own.injEq, Prod.mk.injEq] at this
          exact ⟨this.1, this.2.1.2⟩
        · simp [issueOf, D0.ev] at he
      · rcases hs with ⟨j, v, he⟩ | ⟨i0, j, v, he, he'⟩
        · simp [issueOf, he] at hiss
        · rw [hiss] at he; cases he
          have := D0.ev.symm.trans he'
          simp only [Event.own.injEq, Prod.mk.injEq] at this
          exact ⟨this.1, this.2.1.2⟩
    obtain ⟨rfl, rfl⟩ := h1
    obtain rfl := A.came_one D0.seen.choose_spec.came hc
    have h2 := h.seat
    rw [hx] at h2
    obtain ⟨rfl, rfl⟩ := h2.fun_ (W.wp_lt t') hA
    exact ⟨hO, t', x', i', e0, rfl, h⟩

/-- **Who waits for a phase stands before what the next one's arrivals have behind them**, so there is none of these. -/
theorem no_next (h : Halt k q runs G D P ts F' t x i j acc b) {w l : Nat} {pl : Place} (hN : Needs k q t.1 (wld runs t) (wp t) (ln t) x.place w l pl) :
    ∀ {u : Thread k} {x' : Item} {i' j' : Nat} {v : Ev Loc} {e : {e // D e}}, u.1 = t.1 → wp u = w → ln u = l → x'.place = pl → Do k q runs P ts F' H u x' i' j' v e → False := by
  have W := A.play hp hH
  induction hN with
  | @here pl h0 =>
    intro u x' i' j' v e hc hw hl hx Dx
    obtain rfl : u = t := thr_ext (congrArg Fin.val hc) hw hl
    exact A.not_past hp hH h (hx ▸ h0) Dx.seen.choose_spec.came Dx.ev
  | @meet l' pl en hen hs h0 hlt =>
    intro u x' i' j' v e hc hw hl hx Dx
    have hwd : wld runs u = wld runs t := Play.wld_eq hc
    obtain ⟨⟨_, hs'⟩, hev⟩ := Dx
    obtain ⟨ib, mb', rb, hib, hsb⟩ := W.done_ hs'.came (by rw [hwd, hc, hw]; exact hen (ln u)) (show en.lt x'.toEntry from by rw [Entry.lt_place, hx]; exact hlt)
    -- the wait of the meeting is over in this lane, so the other had come
    obtain ⟨sm, v', hv'⟩ : ∃ sm v', (rb.own[en.act.at_ + 1]?).bind (·[0]?) = some (.acc ⟨[.meet u.1 (wp u) full mb'], .read sm (.wait (.reached 32)) v'⟩) := by
      have hd := hsb.is
      unfold Is at hd
      generalize en.act = a at hd hs
      clear hsb hen
      cases hd <;> first | (cases hs; done) | exact ⟨_, _, rfl⟩
    obtain ⟨b', Db⟩ := W.there hsb hev (.inl hib) hv'
    obtain ⟨-, -, -, a, ⟨i2, k2, s', v2, ha, -⟩, -⟩ := Warp.joined (u := t) (.unpaired A.set.dec.paired) W.V.later W.he (fun ha hlt hw => W.V.back ha (.inr ⟨rfl, hlt⟩) hw) W.ha (A.set.peers _ ▸ Db.ev) (congrArg Fin.val hc.symm) hw.symm (full_names _)
    have hge := (ev_iff hp a).1 ha
    have hxm : (⟨en, mb'⟩ : Item) ∈ plan q runs t := mem_mate (W.mem hsb.came) hs hc.symm hw.symm
    -- its record is the one it is in, or before
    have hi2 : i2 ≤ i := by
      by_contra hn
      exact h.waits.1 (A.he.before A.hh _ _ a.2 (A.po h.ev hge (.inl (by omega))))
    have end_ {x2 : Item} (hc2 : Came P ts F' t i2 x2) (hm : x2.m = mb') (hs2 : x2.act.site.isSome) : False := by
      have h3 : x2 = ⟨en, mb'⟩ := same_meet (W.mem hc2) hxm hs2 hs hm
      have h4 : x.place.lt x2.place := by rw [h3]; exact h0
      have := (W.lt_iff h.came hc2).2 h4
      omega
    rcases Nat.lt_or_eq_of_le hi2 with hlt2 | rfl
    · obtain ⟨_, m1, r2, h5, h6, h7⟩ := A.he.upTo.own_at hge
      cases h5
      have hle : i ≤ (P t).length := (W.came_split h.came).1
      have hP2 : (P t)[i2]? = some r2 := by rw [(A.L t).eq, List.getElem?_append_left (by omega)] at h6; exact h6
      rcases (A.L t).path.at hP2 with ⟨-, hq, -⟩ | ⟨x2, -, h3, hd, -⟩
      · obtain ⟨-, h8 | ⟨y, h8, hq⟩⟩ := hq
        · simp [h8] at h7
        · rw [h8] at h7; rcases k2 with _ | k2 <;> simp at h7
          exact hq _ (List.mem_of_getElem? h7)
      · have ho := hd.oacc h7
        rw [hc, hw] at ho
        have hn := ho.num
        exact end_ (.inl h3) hn.1 hn.2
    · rw [hc, hw] at hge
      have hn := h.num a.2 hge
      exact end_ h.came hn.1 hn.2
  | @hop w' l' pl en wd m n p hW hlt hn hp' hb ih =>
    intro u x' i' j' v e hc hw hl hx Dx
    have hwd : wld runs u = wld runs t := Play.wld_eq hc
    subst hw hl
    have hW' : Waits_ k q u.1 (wld runs u) (wp u) (ln u) wd m en := by rw [hwd, hc]; exact hW
    obtain ⟨xw, iw, yw, q', hxw, hi, Dw, -⟩ := W.waited Dx hW' (show en.lt x'.toEntry from by rw [Entry.lt_place, hx]; exact hlt)
    obtain ⟨u2, xa, ia, e0, a, hc2, hh, -, -⟩ := W.heard (by rw [hxw]; exact hW') Dw hn hp'
    obtain ⟨y, D0, -⟩ := hh.src
    have hs := hh.seat
    have hct : u2.1 = t.1 := hc2.trans hc
    rw [show wld runs u2 = wld runs t from Play.wld_eq hct, hct] at hs
    exact ih _ _ _ (W.wp_lt u2) (Play.lane_lt u2) hs hct rfl rfl rfl D0

variable (hb : G.WaitsAt D b) (hmin : ∀ b', G.WaitsAt D b' → rk k q runs P ts F' G b ≤ rk k q runs P ts F' G b')
include hb hmin

/-- An entry whose time is before the first wait's is done. -/
theorem past_ (hbt : ∃ t : Thread k, t.1 = u.1 ∧ runs t ≠ []) (hy : en ∈ prog k q u.1 (wld runs u) (wp u) (ln u)) (h : 4 * tau k q u.1 (wld runs u) (wp u) en.place + 2 < rk k q runs P ts F' G b) : ∃ i m r, Seen k q runs P ts F' u i ⟨en, m⟩ r ∧ ∀ e j v, G.ev e = .own u (u, i) j v → D e := by
  rcases A.reach hp hH hb hmin hbt hy (by omega) with h | ⟨i, j, m, acc, b', -, h'⟩
  · exact h
  · have := sub_le acc.op; omega

/-- **A seat whose entry's time is before the first wait's has its arrival.** -/
theorem seat_done (hbt : ∃ t : Thread k, t.1 = u.1 ∧ runs t ≠ []) (hA : Arrives_ k q u.1 (wld runs u) (wp u) (ln u) wd n p en.place) (hen : en ∈ prog k q u.1 (wld runs u) (wp u) (ln u)) (hd : wd.Does p en.act)
    (h : 4 * tau k q u.1 (wld runs u) (wp u) en.place + 2 < rk k q runs P ts F' G b) : ∃ a, (bars k q runs P ts F' H u.1).arr wd n p a := by
  have W := A.play hp hH
  obtain ⟨hO, hp'⟩ := hA.ok (W.wp_lt u) (Play.lane_lt u) fun w => W.lead_lt _ w
  obtain ⟨i, m, r, hs, hall⟩ := A.past_ hp hH hb hmin hbt hen h
  have hdd := hs.is
  unfold Is at hdd
  -- its own event, or its unit's signal
  have own {j : Nat} {s0 : Strength (Rd × Wr)} {up : Upd} {bl : Option (Use .thread)} {w : Val} (hv : (r.own[j]?).bind (·[0]?) = some (.acc ⟨wd.fp u.1, .rmw s0 up bl w⟩)) : ∃ a, (bars k q runs P ts F' H u.1).arr wd n p a := by
    obtain ⟨e, he⟩ := A.he.own_event (t := u) (i := i) (k := j) (j := 0) (by simp only [ownAt, hs.rec_, Option.bind_some]; exact hv)
    have he' := (ev_iff hp ⟨e, hall _ _ _ he⟩).2 he
    obtain ⟨l, hl⟩ := Play.fp_mem wd u.1
    exact ⟨_, A.seat_of hp hH hO hA rfl hs.came (by simp [Exec.Writes, acc?, he', Op.writes]) (by simp [Exec.Reads, acc?, he', Op.reads]) (not_init_own he') ⟨l, hl, by simpa [Exec.In, Exec.fp, he', Ev.fp] using hl⟩ (.inl ⟨_, _, he'⟩)⟩
  have sig {op : AsyncOp} {j : Nat} {up : Upd} {w : Val} (h0 : r.own[0]? = some [.issue op]) (h1 : (r.unit[0]?).bind (·[j]?) = some (.signal (wd.fp u.1) up w)) : ∃ a, (bars k q runs P ts F' H u.1).arr wd n p a := by
    obtain ⟨e, he⟩ := A.he.own_event (t := u) (i := i) (k := 0) (j := 0) (by simp only [ownAt, hs.rec_, Option.bind_some, h0]; rfl)
    have he' := (ev_iff hp ⟨e, hall _ _ _ he⟩).2 he
    obtain ⟨a, b1, ha, hfp, -, -, hrm⟩ := A.units hp he' hs.rec_ h0 h1
    obtain ⟨fp1, op1⟩ := b1
    have hop := hrm _ _ _ _ rfl
    simp only [Access.signal] at hfp hop
    subst hfp hop
    obtain ⟨l, hl⟩ := Play.fp_mem wd u.1
    exact ⟨a, A.seat_of hp hH hO hA rfl hs.came (by simp [Exec.Writes, acc?, ha, Op.writes]) (by simp [Exec.Reads, acc?, ha, Op.reads]) (by rintro ⟨_, _, h⟩; rw [ha] at h; cases h) ⟨l, hl, by simpa [Exec.In, Exec.fp, ha] using hl⟩ (.inr ⟨_, _, _, by simp [issueOf, ha], he'⟩)⟩
  have hfp {o : Nat} (hb : wd.isBar = false) (ho : o = wd.off) : mb u.1 o = wd.fp u.1 := by subst ho; cases wd <;> first | rfl | cases hb
  obtain ⟨et, ej, es, act⟩ := en
  simp only at hd hdd
  cases act with
  | arrive o tx =>
    obtain ⟨h1, h2, -⟩ := hd.arrive hp'
    cases hdd; exact own (j := 0) (by rw [← hfp h1 h2]; rfl)
  | load o o' x col row h b =>
    obtain ⟨h1, h2, -⟩ := hd.load hp'
    cases hdd; exact sig (j := 2) rfl (by rw [← hfp h1 h2]; rfl)
  | commit o =>
    obtain ⟨h1, h2, -⟩ := hd.commit hp'
    cases hdd; exact sig (j := 0) rfl (by rw [← hfp h1 h2]; rfl)
  | ask =>
    obtain ⟨rfl, rfl⟩ := hd.ask hp'
    cases hdd; exact sig (j := 1) rfl rfl
  | bar s b n ws =>
    obtain ⟨z, rfl, rfl, rfl⟩ := hd.bar
    cases hdd; exact own (j := 2) rfl
  | _ => exfalso; cases wd <;> simp only [Wd.Does] at hd <;> (try split at hd) <;> first | (cases hd; done) | (obtain ⟨_, _, _, _, _, _, hd⟩ := hd; cases hd; done) | (obtain ⟨_, _, hd⟩ := hd; cases hd)

/-- **The phase that the first wait asks for is full.** -/
theorem full (h : Halt k q runs G D P ts F' t x i j acc b) (hsub : sub acc.op = 1) (hW : Waits_ k q t.1 (wld runs t) (wp t) (ln t) wd (n + 1) x.toEntry) (hbar : wd.isBar = true → 2 < j) : (bars k q runs P ts F' H t.1).Filled wd n := by
  have W := A.play hp hH
  intro p hp'
  obtain ⟨w, l, pl, hw, hl, hA⟩ := seat_ex (fun w => W.lead_lt _ w) (hW.ok (W.wp_lt t)) hW.due hp'
  obtain ⟨u, hc, rfl, rfl⟩ := thread_at A.set t hw hl
  have hwd : wld runs u = wld runs t := Play.wld_eq hc
  obtain ⟨en, hen, hpl, hd⟩ := hA.mem hw
  have hr := A.rk_halt h
  rw [hsub] at hr
  subst hpl
  have hA' : Arrives_ k q u.1 (wld runs u) (wp u) (ln u) wd n p en.place := by rw [hwd, hc]; exact hA
  have hen' : en ∈ prog k q u.1 (wld runs u) (wp u) (ln u) := by rw [hwd, hc]; exact hen
  have hbt : ∃ t : Thread k, t.1 = u.1 ∧ runs t ≠ [] := ⟨t, hc.symm, A.ne_nil h⟩
  rcases need_lt (W.wp_lt t) hw hW hA with hlt | ⟨hb1, hww, hpl⟩
  · have := A.seat_done hp hH hb hmin hbt hA' hen' hd (by rw [hr, hwd, hc]; change _ < 4 * tau k q t.1 (wld runs t) (wp t) x.toEntry.place + 1; omega)
    rwa [hc] at this
  · -- a lane of the warp itself, at the same entry
    obtain ⟨z, rfl⟩ : ∃ z, wd = .bar z := by cases wd <;> first | (cases hb1; done) | exact ⟨_, rfl⟩
    have htau : tau k q u.1 (wld runs u) (wp u) en.place = tau k q t.1 (wld runs t) (wp t) x.place := by rw [hwd, hc, hww, hpl]
    obtain ⟨hO, -⟩ := hA'.ok (W.wp_lt u) (Play.lane_lt u) fun w => W.lead_lt _ w
    obtain ⟨s, ws, hact⟩ : ∃ s ws, en.act = .bar s (bar_ z) 64 ws := hd
    suffices hg : ∃ a, (bars k q runs P ts F' H u.1).arr (.bar z) n p a by rwa [hc] at hg
    have fin {i m : Nat} {r : Rec} (hs : Seen k q runs P ts F' u i ⟨en, m⟩ r) (hall : ∀ e v, G.ev e = .own u (u, i) 2 v → D e) : ∃ a, (bars k q runs P ts F' H u.1).arr (.bar z) n p a := by
      have hdd := hs.is
      unfold Is at hdd
      obtain ⟨w, hv⟩ : ∃ w, (r.own[2]?).bind (·[0]?) = some (.acc ⟨[.bar u.1 (bar_ z)], .rmw (.strong (.relaxed, .release) .cta) (.bar (64, none) 0 64 1) none w⟩) := by
        simp only at hdd; rw [hact] at hdd; cases hdd; exact ⟨_, rfl⟩
      obtain ⟨e, he⟩ := A.he.own_event (t := u) (i := i) (k := 2) (j := 0) (by simp only [ownAt, hs.rec_, Option.bind_some]; exact hv)
      have he' := (ev_iff hp ⟨e, hall _ _ he⟩).2 he
      refine ⟨⟨e, hall _ _ he⟩, ?_⟩
      have := A.seat_of hp hH hO hA' rfl hs.came (by simp [Exec.Writes, acc?, he', Op.writes]) (by simp [Exec.Reads, acc?, he', Op.reads]) (not_init_own he') ⟨.bar u.1 (bar_ z), .head _, by simp [Exec.In, Exec.fp, he', Ev.fp]⟩ (.inl ⟨_, _, he'⟩)
      exact this
    rcases A.reach hp hH hb hmin hbt hen' (by rw [htau, hr]; omega) with ⟨i', m, r, h1, h2⟩ | ⟨i', j', m, acc', b', h1, h2⟩
    · exact fin h1 fun e v he => h2 _ _ _ he
    · rw [htau, hr] at h2
      have h3 : 1 ≤ sub acc'.op := by omega
      rcases h1.what with ⟨r, m', hs', hm, ha⟩ | ⟨-, -, s, v, rfl⟩
      · refine fin hs' fun e v he => A.done_before h1.waits h1.ev he (.inr ⟨rfl, ?_⟩)
        have hbl := h1.blocks
        have ha' := ha
        simp only at ha'
        rw [hact] at ha'
        cases ha' <;> first | (cases hbl; done) | decide | skip
        obtain ⟨-, -, -, h4 | ⟨-, -, p1, h4⟩⟩ := hs'.is.waits hm
        · subst h4; simp [sub] at h3
        · simp only at h4; rw [hact] at h4; cases h4
      · simp [sub] at h3

/-- **A barrier of the ring.** -/
theorem wait_goes {o : Nat} {bb : Bool} {v : Val} (h : Halt k q runs G D P ts F' t x i 1 ⟨mb t.1 o, .read (.strong .acquire .cta) (.wait (.parity bb)) v⟩ b) {rc : Rec} (hs : Seen k q runs P ts F' t i x rc) (hx : x.act = .wait o bb) : G.AnswersLast H b := by
  have W := A.play hp hH
  have hE := W.ent_waits h.came
  unfold WaitsAll at hE; rw [hx] at hE
  obtain ⟨wd, m, hnb, hW⟩ := hE
  have hO := hW.ok (W.wp_lt t)
  have hact := hW.act hnb
  rw [hx] at hact; injection hact with ho hbb
  subst ho hbb
  have hfp : wd.fp t.1 = mb t.1 wd.off := by cases wd <;> first | rfl | cases hnb
  -- the test before the wait is done
  have hdd := hs.is
  unfold Is at hdd; rw [hx] at hdd
  obtain ⟨v0, hv0⟩ : ∃ v0, (rc.own[0]?).bind (·[0]?) = some (Ev.acc ⟨mb t.1 wd.off, .read (.strong .relaxed .cta) (.test (.parity (odd m))) v0⟩) := by cases hdd; exact ⟨_, rfl⟩
  obtain ⟨e0, he0⟩ := A.he.own_event (t := t) (i := i) (k := 0) (j := 0) (by simp only [ownAt, hs.rec_, Option.bind_some]; exact hv0)
  have hd0 := A.done_before hb h.ev he0 (.inr ⟨rfl, by decide⟩)
  have he0' := (ev_iff hp ⟨e0, hd0⟩).2 he0
  obtain ⟨l0, hl0⟩ := Play.fp_mem wd t.1
  have hlive : Play.Live k q runs P ts F' H t.1 wd ⟨e0, hd0⟩ := by
    rcases W.live (e := ⟨e0, hd0⟩) hO (not_init_own he0') (.inl (by simp [Exec.Reads, acc?, he0', Op.reads])) ⟨l0, hl0, by simp only [Exec.In, Exec.fp, he0', Ev.fp]; rw [← hfp]; exact hl0⟩ with ⟨_, _, _, _, -, -, -, D'⟩ | h
    · have := he0'.symm.trans D'.ev; simp at this
    · exact h
  obtain ⟨z0, hz, hin, -⟩ := W.word hO hlive
  refine Plan.Rules.parity_answer (m := m) (fun _ => trivial) (W.rules t.1) hH hz (by change wd.mode.named = false; cases wd <;> first | rfl | cases hnb) (fun l => ?_) ⟨t, (t, i), 1, mb t.1 wd.off, .cta, v, h.ev⟩ (fun j hj => ?_) fun hf => ?_
  · rw [hin l, hfp]; simp [Exec.In, Exec.fp, h.ev, Ev.fp]
  · subst hj; exact A.full hp hH hb hmin h rfl hW (fun h' => by rw [hnb] at h'; cases h')
  · -- the next phase is not, or this thread would have gone on
    obtain ⟨p, hp', hN⟩ := hW.next (W.wp_lt t) (Play.lane_lt t) hnb
    obtain ⟨a, -, u, xa, ia, e1, hc, hh⟩ := hf p hp'
    obtain ⟨y, D0, -⟩ := hh.src
    have hct : u.1 = t.1 := Fin.ext hc
    have hs' := hh.seat
    rw [show wld runs u = wld runs t from Play.wld_eq hct, hct] at hs'
    exact A.no_next hp hH h (hN _ _ _ (W.wp_lt u) (Play.lane_lt u) hs') hct rfl rfl rfl D0

/-- **A barrier between two warps.** -/
theorem bar_goes {s n0 : Nat} {bz : BarId} {w w' : Val} (h : Halt k q runs G D P ts F' t x i 3 ⟨[.bar t.1 bz], .read (.strong .acquire .cta) (.wait (.past w.phase)) w'⟩ b) {rc : Rec} (hs : Seen k q runs P ts F' t i x rc) (hx : x.act = .bar s bz n0 true) (hz0 : bz ≠ 0) (hz2 : bz ≠ 2)
    (hw : (rc.own[2]?).bind (·[0]?) = some (.acc ⟨[.bar t.1 bz], .rmw (.strong (.relaxed, .release) .cta) (.bar (n0, none) 0 (if n0 = 0 then 512 else n0) 1) none w⟩)) : G.AnswersLast H b := by
  have W := A.play hp hH
  have hE := W.ent_waits h.came
  unfold WaitsAll at hE; rw [hx] at hE
  obtain ⟨wd, m, hbar, hW⟩ := (hE.resolve_left hz0).resolve_left hz2
  obtain ⟨z, rfl⟩ : ∃ z, wd = .bar z := by cases wd <;> first | (cases hbar; done) | exact ⟨_, rfl⟩
  have hO := hW.ok (W.wp_lt t)
  obtain ⟨s', hact⟩ := hW.act_bar
  rw [hx] at hact; injection hact with h1 h2 h3
  subst h2 h3
  obtain ⟨n, p, rfl, hA⟩ := hW.own_bar
  -- its own arrival
  obtain ⟨a, ha⟩ := A.he.own_event (t := t) (i := i) (k := 2) (j := 0) (by simp only [ownAt, hs.rec_, Option.bind_some]; exact hw)
  have hda := A.done_before hb h.ev ha (.inr ⟨rfl, by decide⟩)
  have ha' := (ev_iff hp ⟨a, hda⟩).2 ha
  have harr := A.seat_of hp hH hO hA rfl h.came (a := ⟨a, hda⟩) (by simp [Exec.Writes, acc?, ha', Op.writes]) (by simp [Exec.Reads, acc?, ha', Op.reads]) (not_init_own ha') ⟨.bar t.1 (bar_ z), .head _, by simp [Exec.In, Exec.fp, ha', Ev.fp]⟩ (.inl ⟨_, _, ha'⟩)
  obtain ⟨-, e, hl⟩ := W.active ⟨_, .inl ⟨n, p, harr⟩⟩
  obtain ⟨z0, hz, hin, -⟩ := W.word hO hl
  have hrv : H.rv ⟨a, hda⟩ = w := by simp [Exec.rv, acc?, ha', Op.rv?]
  refine Plan.Rules.bar_answer (m := n) (fun _ => trivial) (W.rules t.1) hH hz rfl (fun l => ?_) harr ⟨t, (t, i), 3, [.bar t.1 (bar_ z)], .cta, w', by rw [hrv]; exact h.ev⟩ (A.full hp hH hb hmin h rfl hW fun _ => by decide)
  rw [hin l]; simp [Exec.In, Exec.fp, h.ev, Ev.fp, Wd.fp]
end Hang
end Lachesis.FA4Causal

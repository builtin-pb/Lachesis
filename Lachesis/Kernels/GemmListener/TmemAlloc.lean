import Kernels.GemmListener.TmemGrant

/-! # The allocators -/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded}

namespace World
/-- What is done to the word of a pair's allocators: the pair's first lane grants all columns of both; each block's first lane relinquishes its right to more and gives its columns back; and lanes look whether the other block has. -/
inductive Alo {E : Type} (W : World k d E) (c : Nat) (e : E) : Prop
  | grant {t i} {b : Nat} {v : Val} (D : W.Do t i grantAt 2 (.acc ⟨[.alloc c 2], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩) e) (hw : wp t = 0) (h0 : ln t = 0) (hc : t.1.val = c) (he : rk k c % 2 = 0) (hf : (Cond.room 16).eval v = some true → v.fits b 16)
  | relinquish {t i x} {v : Val} (D : W.Do t i x 2 (.acc ⟨[.alloc c 2], .rmw .weak (.relinquish (rk k t.1 % 2)) none v⟩) e) (hx : x.act = .relinquish) (hw : wp t = 0) (h0 : ln t = 0) (hc : fst k t.1 = c)
  | free {t i x} {v : Val} (D : W.Do t i x 2 (.acc ⟨[.alloc c 2], .rmw .weak (.dealloc (rk k t.1 % 2) 0 16) none v⟩) e) (hx : x.act = .dealloc) (hw : wp t = 0) (h0 : ln t = 0) (hc : fst k t.1 = c)
  | look {t i x j s} {co : Cond} {v : Val} (D : W.Do t i x j (.acc ⟨[.alloc c 2], .read .weak (.wait co) v⟩) e) (hs : s < 2) (hc : co = .relinquished s ∨ co = .freed s 0 16)

variable {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' m n c s : Nat} {x x' : Entry} {y : Ev Loc} {e a b q w : E} {v v' : Val}

theorem alo_at (R : W.Right) (hi : ¬W.H.IsInit e) (hl : W.H.In e (.alloc c n)) : n = 2 ∧ W.Alo c e := by
  have h1 : ∀ c' o, Loc.alloc c n ≠ sm c' o := fun _ _ h => by unfold sm at h; cases h
  have h2 : ∀ c' r q, Loc.alloc c n ≠ .cell c' r q := nofun
  obtain ⟨t, i, x, j, b, D, hT, hl⟩ := word_at R hi hl .alloc h2
  have hm := (R.mem D).1
  generalize hx : x.act = a at hT
  cases hT <;> simp only [pool_fst] at D hl
  case room h0 hr hf =>
    obtain ⟨hw, rfl⟩ := alloc_at R D hx
    rw [fst_even W.set t.1.isLt hr] at D hl
    cases List.mem_singleton.1 hl; exact ⟨rfl, .grant D hw h0 rfl hr hf⟩
  case relinquish h0 => cases List.mem_singleton.1 hl; exact ⟨rfl, .relinquish D hx (at_relinquish hm hx).1 h0 rfl⟩
  case free h0 => cases List.mem_singleton.1 hl; exact ⟨rfl, .free D hx (at_dealloc hm hx).1 h0 rfl⟩
  case left => cases List.mem_singleton.1 hl; exact ⟨rfl, .look D (by omega) (.inl rfl)⟩
  case freed => cases List.mem_singleton.1 hl; exact ⟨rfl, .look D (by omega) (.inr rfl)⟩
  case cells => exact ((List.mem_append.1 hl).elim (not_cells h2) (not_cells h2)).elim
  case freeCells => exact (not_cells h2 hl).elim
  case ptrE | ptrO | ptr => exact (not_bytes h1 hl).elim
  all_goals cases List.mem_singleton.1 hl

theorem Alo.op (h : W.Alo c e) : W.H.fp e = [.alloc c 2] ∧ W.H.Reads e ∧ W.H.obj e = true ∧ W.H.proxy e = .generic := by
  have key {t : Thread k} {x : Entry} {i j : Nat} {op : Op Empty .thread} (D : W.Do t i x j (.acc ⟨[.alloc c 2], op⟩) e) (h1 : op.reads = true) (h2 : op.obj = true) (h3 : ∀ v, op ≠ .nc v) : W.H.fp e = [.alloc c 2] ∧ W.H.Reads e ∧ W.H.obj e = true ∧ W.H.proxy e = .generic := by
    have r_ {f : Empty → E} : (op.mapR f).reads = op.reads := by cases op <;> rfl
    have o_ {f : Empty → E} : (op.mapR f).obj = op.obj := by cases op with | read _ u => cases u <;> rfl | _ => rfl
    exact ⟨by simp [Exec.fp, D.ev, Ev.fp], by simp [Exec.Reads, acc?, D.ev, r_, h1], by simp [Exec.obj, acc?, D.ev, o_, h2], proxy_own D.ev fun _ v h => h3 v (by cases h; rfl)⟩
  cases h with
  | grant D => exact key D (by simp [Op.reads, Op.rv?]) (by simp [Op.obj, Upd.obj, Cond.obj]) (by simp)
  | relinquish D => exact key D (by simp [Op.reads, Op.rv?]) (by simp [Op.obj, Upd.obj, Cond.obj]) (by simp)
  | free D => exact key D (by simp [Op.reads, Op.rv?]) (by simp [Op.obj, Upd.obj, Cond.obj]) (by simp)
  | look D _ hc => rcases hc with rfl | rfl <;> exact key D (by simp [Op.reads, Op.rv?]) (by simp [Op.obj, Upd.obj, Cond.obj]) (by simp)

theorem end_lt (h : x.v = n + 1) : grantAt.lt x := .inl (by rw [h]; exact Nat.succ_pos n)

/-- The lane of a pair that has side `s` of it. -/
theorem same_side {t u : Thread k} (h : Setup k d) (hc : fst k t.1 = fst k u.1) (hr : rk k t.1 % 2 = rk k u.1 % 2) (hw : wp t = wp u) (hl : ln t = ln u) : t = u := by
  have h0 := congrArg (fun c => bl k c 0) hc
  simp only [bl_fst h t.1.isLt (show 0 < 4 by decide), bl_fst h u.1.isLt (show 0 < 4 by decide)] at h0
  have h1 := congrArg (rk k) hc
  rw [rk_fst h t.1.isLt, rk_fst h u.1.isLt] at h1
  exact thread_ext (block_ext h t.1.isLt u.1.isLt h0 (by unfold lead at h1; omega)) hw hl

/-- The grant comes first, and is one. -/
theorem grant_first (R : W.Right) {b0 : Nat} (D : W.Do t i grantAt 2 (.acc ⟨[.alloc c 2], .rmw .weak (.alloc b0 16) (some (.wait (.room 16))) v⟩) a) (hw : wp t = 0) (h0 : ln t = 0) (hc : t.1.val = c) (hb : W.Alo c b) (hwr : W.H.Writes b) (hne : b ≠ a) : W.H.Cause a b := by
  have ga : W.H.proxy a = .generic := proxy_own D.ev
  obtain ⟨-, -, -, gb⟩ := hb.op
  have G {u : Thread k} (hu : fst k u.1 = c) : W.Grant u.1 a := ⟨_, _, _, _, _, _, _, D, hc.trans hu.symm, hw, h0, by omega⟩
  cases hb with
  | look D' => simp [Exec.Writes, acc?, D'.ev, Op.writes] at hwr
  | relinquish D' hx hw' h0' hc' => exact ((G hc').own R D' rfl hw' h0' (end_lt (at_relinquish (R.mem D').1 hx).2.1)).cause hne.symm ga gb
  | free D' hx hw' h0' hc' => exact ((G hc').own R D' rfl hw' h0' (end_lt (at_dealloc (R.mem D').1 hx).2.1)).cause hne.symm ga gb
  | grant D' hw' h0' hc' =>
    obtain rfl := thread_ext (hc'.trans hc.symm) (hw'.trans hw.symm) (h0'.trans h0.symm)
    exact (hne (alloc_one R D' D (by omega) (fun h => by cases h))).elim

theorem init_tmem (hy : W.H.IsInit e) (hl : W.H.In e (.alloc c n)) : W.H.wv e = .tmem (List.replicate n .init) := by rw [W.init_val hy hl]; rfl

/-- **A grant is of all columns**, there being no other, and at 0. -/
theorem grant_val (R : W.Right) {b0 : Nat} (D : W.Do t i grantAt 2 (.acc ⟨[.alloc c 2], .rmw .weak (.alloc b0 16) (some (.wait (.room 16))) v⟩) a) (hw : wp t = 0) (h0 : ln t = 0) (hc : t.1.val = c) (hf : (Cond.room 16).eval v = some true → v.fits b0 16) : v = .tmem [.init, .init] ∧ b0 = 0 := by
  have hr := W.ha.read_initial (r := a) (v := .tmem [.init, .init]) (by simp [Exec.Reads, acc?, D.ev, Op.reads]) (not_init_own D.ev) ⟨.alloc c 2, by simp [Exec.In, Exec.fp, D.ev, Ev.fp]⟩ rfl
    (fun {y l} hy hl hl' => by
      obtain rfl : l = .alloc c 2 := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl'
      exact init_tmem hy hl)
    (fun {y l} hwr hy hl hl' hne => by
      obtain rfl : l = .alloc c 2 := by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using hl'
      exact grant_first R D hw h0 hc (alo_at R hy hl).2 hwr hne)
  obtain rfl : v = .tmem [.init, .init] := by simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hr
  have hf := hf (by decide)
  simp only [Val.fits, List.all_cons, TmemState.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
  have h16 : allocUnits = 16 := rfl
  exact ⟨rfl, by omega⟩

/-- A block's lane relinquishes once, and gives back once: the word, and the cells. -/
theorem back_one (R : W.Right) {fp : Fp} {o o' : Op Empty .thread} (D : W.Do t i x 2 (.acc ⟨fp, o⟩) a) (D' : W.Do u i' x' 2 (.acc ⟨fp, o'⟩) b) (hx : x.act = .relinquish ∧ x'.act = .relinquish ∨ x.act = .dealloc ∧ x'.act = .dealloc) (h0 : ln t = 0) (h0' : ln u = 0) (hc : t.1.val = u.1.val) (hm : ∀ c w m, fp ≠ [.meet c w full m]) : a = b := by
  have hp : wp t = wp u ∧ (t = u → x.v = x'.v ∧ x.j = x'.j ∧ x.i = x'.i) := by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 := at_relinquish (R.mem D).1 h1; have e2 := at_relinquish (R.mem D').1 h2
      exact ⟨e1.1.trans e2.1.symm, fun h => by subst h; exact ⟨e1.2.1.trans e2.2.1.symm, e1.2.2.1.trans e2.2.2.1.symm, e1.2.2.2.trans e2.2.2.2.symm⟩⟩
    · have e1 := at_dealloc (R.mem D).1 h1; have e2 := at_dealloc (R.mem D').1 h2
      exact ⟨e1.1.trans e2.1.symm, fun h => by subst h; exact ⟨e1.2.1.trans e2.2.1.symm, e1.2.2.1.trans e2.2.2.1.symm, e1.2.2.2.trans e2.2.2.2.symm⟩⟩
  obtain rfl := thread_ext hc hp.1 (h0.trans h0'.symm)
  obtain ⟨rfl, rfl⟩ := R.once D D' (hp.2 rfl)
  obtain ⟨r, n, hr, -⟩ := D.rcd R fun _ => (hm _ _ _)
  obtain ⟨n1, n2, h1, h2, h3⟩ := W.number hr.rec_ D.ev D'.ev
  obtain ⟨_, _, _, h, hd⟩ := hr.said
  have hcl : ∀ z, cells t.1 ≠ [z] := fun z h => by
    have a1 : Loc.cell t.1 0 0 ∈ cells t.1 := mem_cells.2 ⟨0, by decide, 0, by decide, rfl⟩
    have a2 : Loc.cell t.1 0 1 ∈ cells t.1 := mem_cells.2 ⟨0, by decide, 1, by decide, rfl⟩
    rw [h, List.mem_singleton] at a1 a2
    rw [← a2] at a1; cases a1
  refine h3 ?_
  rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rw [hx] at hd <;> cases hd <;> try exact absurd h ‹_›
  case inl.relinquish blk => cases blk <;> rcases n1 with _ | n1 <;> rcases n2 with _ | n2 <;> simp [met, h0] at h1 h2 ⊢
  case inr.dealloc blk _ =>
    cases blk <;> rcases n1 with _ | _ | n1 <;> rcases n2 with _ | _ | n2 <;> simp [met, h0] at h1 h2 ⊢
    all_goals first | exact (hcl _ (h1.1.trans h2.1.symm)).elim | exact (hcl _ (h2.1.trans h1.1.symm)).elim
  all_goals rcases n1 with _ | n1 <;> simp at h1

/-! ## What the word holds -/

theorem not_meet_alloc : ∀ c' w m, [Loc.alloc c 2] ≠ [.meet c' w full m] := fun _ _ _ h => by cases h

/-- Event `e` makes update `up` of the word. -/
def Makes (W : World k d E) (c : Nat) (up : Upd) (e : E) : Prop := ∃ t r j bk v, W.H.ev e = .own t r j (.acc ⟨[.alloc c 2], .rmw .weak up bk v⟩)
theorem Makes.write {up : Upd} (h : W.Makes c up e) : W.H.Writes e ∧ W.H.In e (.alloc c 2) ∧ ¬W.H.IsInit e := by
  obtain ⟨_, _, _, _, _, h⟩ := h; exact ⟨by simp [Exec.Writes, acc?, h, Op.writes], by simp [Exec.In, Exec.fp, h, Ev.fp], not_init_own h⟩

/-- `e` is `b`, or before it. -/
def Upto (W : World k d E) (e b : E) : Prop := e = b ∨ W.H.co e b

open Classical in
/-- What side `s` holds once `b` is made: all columns, granted; the right given up; or nothing more. -/
noncomputable def now (W : World k d E) (c s : Nat) (b : E) : TmemState :=
  if ∃ e, W.Makes c (.dealloc s 0 16) e ∧ W.Upto e b then { TmemState.init with cap := 0 }
  else ⟨TmemState.init.sizes.set 0 16, if ∃ e, W.Makes c (.relinquish s) e ∧ W.Upto e b then 0 else 16⟩

/-- A side relinquishes once, and then frees, once. -/
theorem side_order (R : W.Right) : (W.Makes c (.relinquish s) a → W.Makes c (.relinquish s) b → a = b) ∧ (W.Makes c (.dealloc s 0 16) a → W.Makes c (.dealloc s 0 16) b → a = b) ∧ (W.Makes c (.relinquish s) a → W.Makes c (.dealloc s 0 16) b → W.H.co a b) := by
  have rel {e : E} (h : W.Makes c (.relinquish s) e) : ∃ t i x v, W.Do t i x 2 (.acc ⟨[.alloc c 2], .rmw .weak (.relinquish s) none v⟩) e ∧ x.act = .relinquish ∧ wp t = 0 ∧ ln t = 0 ∧ fst k t.1 = c ∧ rk k t.1 % 2 = s := by
    obtain ⟨_, h1, h2⟩ := h.write; obtain ⟨_, _, _, _, _, h⟩ := h
    cases (alo_at R h2 h1).2 with
    | relinquish D hx hw h0 hc => have := D.ev; rw [h] at this; cases this; exact ⟨_, _, _, _, D, hx, hw, h0, hc, rfl⟩
    | grant D | free D | look D => have := D.ev; rw [h] at this; cases this
  have fre {e : E} (h : W.Makes c (.dealloc s 0 16) e) : ∃ t i x v, W.Do t i x 2 (.acc ⟨[.alloc c 2], .rmw .weak (.dealloc s 0 16) none v⟩) e ∧ x.act = .dealloc ∧ wp t = 0 ∧ ln t = 0 ∧ fst k t.1 = c ∧ rk k t.1 % 2 = s := by
    obtain ⟨_, h1, h2⟩ := h.write; obtain ⟨_, _, _, _, _, h⟩ := h
    cases (alo_at R h2 h1).2 with
    | free D hx hw h0 hc => have := D.ev; rw [h] at this; cases this; exact ⟨_, _, _, _, D, hx, hw, h0, hc, rfl⟩
    | grant D | relinquish D | look D => have := D.ev; rw [h] at this; cases this
  refine ⟨fun h h' => ?_, fun h h' => ?_, fun h h' => ?_⟩
  · obtain ⟨t, i, x, v, D, hx, hw, h0, hc, hr⟩ := rel h; obtain ⟨t', i', x', v', D', hx', hw', h0', hc', hr'⟩ := rel h'
    obtain rfl := same_side W.set (hc.trans hc'.symm) (hr.trans hr'.symm) (hw.trans hw'.symm) (h0.trans h0'.symm)
    exact back_one R D D' (.inl ⟨hx, hx'⟩) h0 h0 rfl not_meet_alloc
  · obtain ⟨t, i, x, v, D, hx, hw, h0, hc, hr⟩ := fre h; obtain ⟨t', i', x', v', D', hx', hw', h0', hc', hr'⟩ := fre h'
    obtain rfl := same_side W.set (hc.trans hc'.symm) (hr.trans hr'.symm) (hw.trans hw'.symm) (h0.trans h0'.symm)
    exact back_one R D D' (.inr ⟨hx, hx'⟩) h0 h0 rfl not_meet_alloc
  · obtain ⟨t, i, x, v, D, hx, hw, h0, hc, hr⟩ := rel h; obtain ⟨t', i', x', v', D', hx', hw', h0', hc', hr'⟩ := fre h'
    obtain rfl := same_side W.set (hc.trans hc'.symm) (hr.trans hr'.symm) (hw.trans hw'.symm) (h0.trans h0'.symm)
    have e1 := at_relinquish (R.mem D).1 hx; have e2 := at_dealloc (R.mem D').1 hx'
    have hne : a ≠ b := by rintro rfl; have := D.ev.symm.trans D'.ev; simp at this
    exact W.ha.co_of_cause h.write.1 h'.write.1 ⟨_, h.write.2.1, h'.write.2.1⟩ hne ((BaseCause.of_po_acc (do_po R D D' (.inl (lt_line (e1.2.1.trans e2.2.1.symm) (e1.2.2.1.trans e2.2.2.1.symm) (by omega)))) D.ev D'.ev).cause hne (proxy_own D.ev) (proxy_own D'.ev))

/-- Nothing is done to the word before the grant. -/
theorem pool_made (R : W.Right) (hw : W.H.Writes b) (hl : W.H.In b (.alloc c 2)) (hi : ¬W.H.IsInit b) : ∃ g i b0 v a, W.Do g i grantAt 2 (.acc ⟨[.alloc c 2], .rmw .weak (.alloc b0 16) (some (.wait (.room 16))) v⟩) a ∧ g.1.val = c ∧ wp g = 0 ∧ ln g = 0 := by
  have key {t : Thread k} {i j : Nat} {x : Entry} {y : Ev Loc} (D : W.Do t i x j y b) (hw : wp t = 0) (h0 : ln t = 0) (hc : fst k t.1 = c) (hv : grantAt.lt x) : ∃ g i b0 v a, W.Do g i grantAt 2 (.acc ⟨[.alloc c 2], .rmw .weak (.alloc b0 16) (some (.wait (.room 16))) v⟩) a ∧ g.1.val = c ∧ wp g = 0 ∧ ln g = 0 := by
    obtain ⟨g, ig, b0, v, u, a, a', h1, h2, h3, A, -⟩ := (made R D hw h0 hv).ex
    rw [pool_fst, hc] at A; exact ⟨g, ig, b0, v, a, A, h1.trans hc, h2, h3⟩
  cases (alo_at R hi hl).2 with
  | grant D hw h0 hc => exact ⟨_, _, _, _, _, D, hc, hw, h0⟩
  | relinquish D hx hw' h0 hc => exact key D hw' h0 hc (end_lt (at_relinquish (R.mem D).1 hx).2.1)
  | free D hx hw' h0 hc => exact key D hw' h0 hc (end_lt (at_dealloc (R.mem D).1 hx).2.1)
  | look D => simp [Exec.Writes, acc?, D.ev, Op.writes] at hw

/-- An update behind the grant reads what the one before it has left. -/
theorem before_ (R : W.Right) {up : Upd} {bk : Option (Use .thread)} {v : Val} {r : Thread k × Nat} (he : W.H.ev b = .own t r j (.acc ⟨[.alloc c 2], .rmw .weak up bk v⟩)) (hg : ∀ b0, up ≠ .alloc b0 16) :
    ∃ a, W.H.Writes a ∧ W.H.In a (.alloc c 2) ∧ ¬W.H.IsInit a ∧ W.H.co a b ∧ ((W.H.wv a).obj = true → v = W.H.wv a) ∧ ∀ {up' q}, W.Makes c up' q → q ≠ b → (W.Upto q b ↔ W.Upto q a) := by
  have hb : W.Makes c up b := ⟨_, _, _, _, _, he⟩
  obtain ⟨hw, hl, hi⟩ := hb.write
  obtain ⟨hfb, hrd, hob, -⟩ := (alo_at R hi hl).2.op
  obtain ⟨a, hrf⟩ := W.ha.wf.rf_total b _ hrd hl
  obtain ⟨haw, -, hal, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨hab, hbet⟩ := W.ha.rmw_source hrf hw
  have none_ {q : E} (hql : W.H.In q (.alloc c 2)) (hqi : ¬W.H.IsInit q) (h1 : W.H.co a q) (h2 : W.H.co q b) : False := by
    obtain ⟨hfq, -, hoq, -⟩ := (alo_at R hqi hql).2.op
    exact hbet q (.inr ⟨hoq, hob, fun l => by simp [Exec.In, hfq, hfb]⟩) ⟨h1, h2⟩
  have hai : ¬W.H.IsInit a := fun h => by
    obtain ⟨g, i, b0, v', q, Q, g1, g2, g3⟩ := pool_made R hw hl hi
    obtain ⟨q1, q2, q3⟩ := Makes.write (W := W) (e := q) ⟨_, _, _, _, _, Q.ev⟩
    have hne : q ≠ b := by rintro rfl; have := he.symm.trans Q.ev; simp only [Event.own.injEq, Ev.acc.injEq, Access.mk.injEq, Op.rmw.injEq] at this; exact hg _ this.2.2.2.2.2.1
    refine none_ q2 q3 (W.ha.wf.co_init _ _ h q1 ⟨_, hal, q2⟩ (by rintro rfl; exact q3 h)) (W.ha.co_of_cause q1 hw ⟨_, q2, hl⟩ hne (grant_first R Q g2 g3 g1 (alo_at R hi hl).2 hw hne.symm))
  refine ⟨a, haw, hal, hai, hab, fun ho => ?_, fun {up' q} hq hne => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := W.ha.rv_one (l := .alloc c 2) (fun e l h1 h2 => by
      by_cases h : W.H.IsInit e
      · obtain ⟨z, v, hz⟩ := h
        simp only [Exec.In, Exec.fp, hz, List.mem_singleton] at h1 h2; rw [h1, h2]
      · obtain ⟨hf, -⟩ := (alo_at R h h1).2.op
        rw [Exec.In, hf] at h2; exact List.mem_singleton.1 h2) hrf ho
    simpa [Exec.rv, acc?, he, Op.mapR, Op.rv?] using this
  · obtain ⟨q1, q2, q3⟩ := hq.write
    by_cases h' : q = a
    · exact .inl h'
    · exact .inr ((W.ha.wf.co_total _ _ q1 haw ⟨_, q2, hal⟩ h').resolve_right fun h' => none_ q2 q3 h' (h.resolve_left hne))
  · rcases h with rfl | h
    · exact .inr hab
    · exact .inr (W.ha.wf.co_trans _ _ _ h hab ⟨_, hq.write.2.1, hl⟩)

/-- No update comes both before another and after it. -/
theorem not_upto (hab : W.H.co a b) : ¬W.Upto b a := fun h => h.elim (fun h => by subst h; exact W.ha.wf.co_irrefl _ hab) fun h => W.ha.co_cycle hab h

/-- Who frees finds its columns granted still, and its right given up. -/
theorem free_now (R : W.Right) (D : W.Do t i x 2 (.acc ⟨[.alloc c 2], .rmw .weak (.dealloc (rk k t.1 % 2) 0 16) none v⟩) b) (hx : x.act = .dealloc) (hw : wp t = 0) (h0 : ln t = 0) (hc : fst k t.1 = c)
    (hu : ∀ {up' q}, W.Makes c up' q → q ≠ b → (W.Upto q b ↔ W.Upto q a)) (hab : W.H.co a b) : W.now c (rk k t.1 % 2) a = ⟨TmemState.init.sizes.set 0 16, 0⟩ := by
  have hb : W.Makes c (.dealloc (rk k t.1 % 2) 0 16) b := ⟨_, _, _, _, _, D.ev⟩
  have e2 := at_dealloc (R.mem D).1 hx
  obtain ⟨⟨m, hm⟩, -⟩ := in_end (k := k) (c := t.1) (l := ln t) (W := el t) (a := W.ans (clu t)) (V := W.sq (clu t)) hw
  obtain ⟨i', q, _, ⟨va, rfl⟩, A⟩ := D.earlier R (j' := 2) (S := fun y => ∃ v, y = .acc ⟨[.alloc c 2], .rmw .weak (.relinquish (rk k t.1 % 2)) none v⟩) hm (fun h => by cases h) (lt_line e2.2.1.symm e2.2.2.1.symm (by simp only; omega)) fun hp hf h => by
    cases h with
    | relinquish => exact ⟨0, _, by simp [met, h0]; rfl, _, by rw [pool_fst, hc]⟩
    | bad => simp [StepOut.fails] at hf
    | loose hp' => exact (hp' hp).elim
  have hq : W.Makes c (.relinquish (rk k t.1 % 2)) q := ⟨_, _, _, _, _, A.ev⟩
  have hqb := (side_order R).2.2 hq hb
  unfold now
  rw [ite_eq_right (fun ⟨e, h1, h2⟩ => by obtain rfl := (side_order R).2.1 h1 hb; exact not_upto hab h2), ite_eq_left ⟨q, hq, (hu hq fun h => by subst h; exact W.ha.wf.co_irrefl _ hqb).1 (.inr hqb)⟩]

/-- **What the word holds**: after any update what each side then has. -/
theorem pool_val (R : W.Right) : ∀ b, W.H.Writes b → W.H.In b (.alloc c 2) → ¬W.H.IsInit b → W.H.wv b = .tmem [W.now c 0 b, W.now c 1 b] := by
  classical
  suffices key : ∀ n b, (W.he.finite_noninitial.toFinset.filter (W.H.co · b)).card = n → W.H.Writes b → W.H.In b (.alloc c 2) → ¬W.H.IsInit b → W.H.wv b = .tmem [W.now c 0 b, W.now c 1 b] from fun b => key _ b rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro b hn hb hbl hbi
  have less {a : E} (hal : W.H.In a (.alloc c 2)) (hai : ¬W.H.IsInit a) (hab : W.H.co a b) (haw : W.H.Writes a) : W.H.wv a = .tmem [W.now c 0 a, W.now c 1 a] := by
    refine ih _ ?_ a rfl haw hal hai
    rw [← hn]
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      have hxi : ¬W.H.IsInit x := by simpa using h1
      have hxl : W.H.In x (.alloc c 2) := by
        obtain ⟨l, h3, h4⟩ := (W.ha.wf.co_wf _ _ h2).2.2
        obtain ⟨hf, -⟩ := (alo_at R hai hal).2.op
        rw [Exec.In, hf, List.mem_singleton] at h4; exact h4 ▸ h3
      exact Finset.mem_filter.2 ⟨h1, W.ha.wf.co_trans x a b h2 hab ⟨_, hxl, hbl⟩⟩
    · exact W.ha.wf.co_irrefl a (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨by simpa using hai, hab⟩))).2
  -- another update than `b`'s own is made by then if it was made before
  have step {up : Upd} {a : E} (hup : W.Makes c up b) (hu : ∀ {up' q}, W.Makes c up' q → q ≠ b → (W.Upto q b ↔ W.Upto q a)) {up' : Upd} (hne : up' ≠ up) : (∃ e, W.Makes c up' e ∧ W.Upto e b) = ∃ e, W.Makes c up' e ∧ W.Upto e a := by
    refine propext (exists_congr fun e => and_congr_right fun he => hu he ?_)
    rintro rfl
    obtain ⟨_, _, _, _, _, h1⟩ := hup; obtain ⟨_, _, _, _, _, h2⟩ := he
    rw [h1] at h2; cases h2; exact hne rfl
  cases (alo_at R hbi hbl).2 with
  | look D => simp [Exec.Writes, acc?, D.ev, Op.writes] at hb
  | grant D hw h0 hc he hf =>
    obtain ⟨rfl, rfl⟩ := grant_val R D hw h0 hc hf
    have no {up : Upd} (hup : ∀ b0, up ≠ .alloc b0 16) : ¬∃ e, W.Makes c up e ∧ W.Upto e b := fun ⟨e, h1, h2⟩ => by
      obtain ⟨e1, e2, e3⟩ := h1.write
      have hne : e ≠ b := by rintro rfl; obtain ⟨_, _, _, _, _, h⟩ := h1; rw [D.ev] at h; cases h; exact hup _ rfl
      exact not_upto (W.ha.co_of_cause hb e1 ⟨_, hbl, e2⟩ hne.symm (grant_first R D hw h0 hc (alo_at R e3 e2).2 e1 hne)) h2
    simp only [now, no (up := .dealloc 0 0 16) nofun, no (up := .dealloc 1 0 16) nofun, no (up := .relinquish 0) nofun, no (up := .relinquish 1) nofun, ↓reduceIte, Exec.wv, acc?, D.ev]
    rfl
  | @relinquish t i x v D hx hw h0 hc =>
    obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := before_ R D.ev nofun
    have h7 := less h2 h3 h4 h1
    obtain rfl := h5 (by rw [h7]; rfl)
    have hup : W.Makes c (.relinquish (rk k t.1 % 2)) b := ⟨_, _, _, _, _, D.ev⟩
    have hs : W.now c (rk k t.1 % 2) b = { W.now c (rk k t.1 % 2) a with cap := 0 } := by
      have no : ¬∃ e, W.Makes c (.dealloc (rk k t.1 % 2) 0 16) e ∧ W.Upto e a := fun ⟨e, g1, g2⟩ =>
        not_upto ((side_order R).2.2 hup g1) ((h6 g1 (by rintro rfl; exact W.ha.wf.co_irrefl _ ((side_order R).2.2 hup g1))).2 g2)
      have yes : ∃ e, W.Makes c (.relinquish (rk k t.1 % 2)) e ∧ W.Upto e b := ⟨b, hup, .inl rfl⟩
      simp only [now, step hup h6 (up' := .dealloc (rk k t.1 % 2) 0 16) nofun, no, yes, ↓reduceIte]
    have ho {s : Nat} (hs : s ≠ rk k t.1 % 2) : W.now c s b = W.now c s a := by unfold now; rw [step hup h6 (up' := .dealloc s 0 16) nofun, step hup h6 (up' := .relinquish s) fun h => hs (Upd.relinquish.inj h)]
    have hwv : W.H.wv b = (Upd.eval (.relinquish (rk k t.1 % 2)) (.tmem [W.now c 0 a, W.now c 1 a])).getD (W.H.wv a) := by rw [← h7]; simp [Exec.wv, acc?, D.ev, Op.mapR]
    rw [hwv]
    rcases Nat.mod_two_eq_zero_or_one (rk k t.1) with e | e <;> rw [e] at hs ho ⊢
    · rw [hs, ho (by decide)]; rfl
    · rw [hs, ho (by decide)]; rfl
  | @free t i x v D hx hw h0 hc =>
    obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := before_ R D.ev nofun
    have h7 := less h2 h3 h4 h1
    obtain rfl := h5 (by rw [h7]; rfl)
    have hup : W.Makes c (.dealloc (rk k t.1 % 2) 0 16) b := ⟨_, _, _, _, _, D.ev⟩
    have hn := free_now R D hx hw h0 hc h6 h4
    have hs : W.now c (rk k t.1 % 2) b = { TmemState.init with cap := 0 } := by unfold now; rw [ite_eq_left ⟨b, hup, .inl rfl⟩]
    have ho {s : Nat} (hs : s ≠ rk k t.1 % 2) : W.now c s b = W.now c s a := by unfold now; rw [step hup h6 (up' := .dealloc s 0 16) fun h => hs (Upd.dealloc.inj h).1, step hup h6 (up' := .relinquish s) nofun]
    have hwv : W.H.wv b = (Upd.eval (.dealloc (rk k t.1 % 2) 0 16) (.tmem [W.now c 0 a, W.now c 1 a])).getD (W.H.wv a) := by rw [← h7]; simp [Exec.wv, acc?, D.ev, Op.mapR]
    rw [hwv]
    rcases Nat.mod_two_eq_zero_or_one (rk k t.1) with e | e <;> rw [e] at hs ho hn ⊢
    · rw [hs, ho (by decide), hn]; rfl
    · rw [hs, ho (by decide), hn]; rfl

/-- Once a side has given up its right, the word says so, -/
theorem pool_left (R : W.Right) (h : W.Makes c (.relinquish s) e) (hs : s < 2) (hw : W.H.Writes b) (hl : W.H.In b (.alloc c 2)) (hb : W.Upto e b) : (W.H.wv b).obj = true ∧ (Cond.relinquished s).eval (W.H.wv b) = some true := by
  have hi : ¬W.H.IsInit b := fun hi => hb.elim (fun h' => by subst h'; exact h.write.2.2 hi) fun h' => W.ha.co_cycle h' (W.ha.wf.co_init _ _ hi h.write.1 ⟨_, hl, h.write.2.1⟩ (by rintro rfl; exact h.write.2.2 hi))
  have hc : (W.now c s b).cap = 0 := by unfold now; split; · rfl
                                        · rw [ite_eq_left ⟨e, h, hb⟩]
  rw [pool_val R b hw hl hi]
  refine ⟨rfl, ?_⟩
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [Cond.eval, hc]
/-- and so once it has freed its columns. -/
theorem pool_freed (R : W.Right) (h : W.Makes c (.dealloc s 0 16) e) (hs : s < 2) (hw : W.H.Writes b) (hl : W.H.In b (.alloc c 2)) (hb : W.Upto e b) : (W.H.wv b).obj = true ∧ (Cond.freed s 0 16).eval (W.H.wv b) = some true := by
  have hi : ¬W.H.IsInit b := fun hi => hb.elim (fun h' => by subst h'; exact h.write.2.2 hi) fun h' => W.ha.co_cycle h' (W.ha.wf.co_init _ _ hi h.write.1 ⟨_, hl, h.write.2.1⟩ (by rintro rfl; exact h.write.2.2 hi))
  have hc : W.now c s b = { TmemState.init with cap := 0 } := by unfold now; rw [ite_eq_left ⟨e, h, hb⟩]
  rw [pool_val R b hw hl hi]
  refine ⟨rfl, ?_⟩
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp only [Cond.eval, hc] <;> rfl
/-- Until the grant there is room. -/
theorem pool_room (hi : W.H.IsInit b) (hl : W.H.In b (.alloc c 2)) : (W.H.wv b).obj = true ∧ (Cond.room 16).eval (W.H.wv b) = some true := by rw [init_tmem hi hl]; exact ⟨rfl, by decide⟩

/-- In the end each block's first lane has given back. -/
theorem freed (R : W.Right) (hd : W.Done) (D : W.Do u i x j y e) (hu : clu u = clu t) (hw : wp t = 0) (h0 : ln t = 0) : ∃ i x v v' b b', W.Do t i x 2 (.acc ⟨[pool k t.1], .rmw .weak (.dealloc (rk k t.1 % 2) 0 16) none v⟩) b ∧ W.Do t i x 2 (.acc ⟨cells t.1, .rmw .weak (.dealloc (rk k t.1 % 2) 0 16) none v'⟩) b' ∧ x.act = .dealloc := by
  obtain ⟨-, -, -, -, -, ⟨m, hm⟩⟩ := in_end (k := k) (c := t.1) (l := ln t) (W := el t) (a := W.ans (clu t)) (V := W.sq (clu t)) hw
  obtain ⟨i, r, O⟩ := hd.all t ⟨u, e, _, _, _, hu, D.ev⟩ _ hm (fun h => by cases h)
  obtain ⟨v, v', h1, h2⟩ : ∃ v v', (r.own[2]?).bind (·[0]?) = some (Ev.acc ⟨[pool k t.1], .rmw .weak (.dealloc (rk k t.1 % 2) 0 16) none v⟩) ∧ (r.own[2]?).bind (·[1]?) = some (Ev.acc ⟨cells t.1, .rmw .weak (.dealloc (rk k t.1 % 2) 0 16) none v'⟩) := by
    refine O.holds (S := fun r => ∃ v v', (r.own[2]?).bind (·[0]?) = some (Ev.acc ⟨[pool k t.1], .rmw .weak (.dealloc (rk k t.1 % 2) 0 16) none v⟩) ∧ (r.own[2]?).bind (·[1]?) = some (Ev.acc ⟨cells t.1, .rmw .weak (.dealloc (rk k t.1 % 2) 0 16) none v'⟩)) fun hp hf h => ?_
    cases h with
    | dealloc => exact ⟨_, _, by simp [met, h0]; rfl, by simp [met, h0]; rfl⟩
    | bad => simp [StepOut.fails] at hf
    | loose hp' => exact (hp' hp).elim
  obtain ⟨b, h1⟩ := O.all h1; obtain ⟨b', h2⟩ := O.all h2
  exact ⟨i, _, v, v', b, b', ⟨O.tag, h1⟩, ⟨O.tag, h2⟩, rfl⟩
end World

theorem held_alloc {E : Type} {W : World k d E} {c n : Nat} (R : W.Right) : Held W.H (.alloc c n) W.Done := by
  refine ⟨fun _ _ _ hi hi' hl hl' _ => ?_, fun hr hi ho hl _ _ => ?_, fun _ e hi _ hl op hop => ?_, fun _ _ _ hw hi _ hl => ?_, fun _ _ _ _ _ _ => by rw [(W.place_space _).1]; exact nofun, fun _ hd {a} hw hi hl hlast => ?_⟩
  · obtain ⟨rfl, h⟩ := World.alo_at R hi hl
    obtain ⟨h1, -, h2, -⟩ := h.op
    obtain ⟨h1', -, h2', -⟩ := (World.alo_at R hi' hl').2.op
    exact .inl (.inr ⟨h2, h2', fun l => by simp [Exec.In, h1, h1']⟩)
  · obtain ⟨-, -, h2, -⟩ := (World.alo_at R hi hl).2.op
    rw [h2] at ho; cases ho
  · obtain ⟨rfl, h⟩ := World.alo_at R hi hl
    obtain ⟨hfp, hrd, -⟩ := h.op
    have tm {q : E} (hqw : W.H.Writes q) (hql : W.H.In q (.alloc c 2)) : ∃ t0 t1, W.H.wv q = .tmem [t0, t1] := by
      by_cases hqi : W.H.IsInit q
      · exact ⟨_, _, World.init_tmem hqi hql⟩
      · exact ⟨_, _, World.pool_val R q hqw hql hqi⟩
    have rd : ∃ t0 t1, W.H.rv e = .tmem [t0, t1] := by
      obtain ⟨w, hrf⟩ := W.ha.wf.rf_total e _ hrd hl
      obtain ⟨hw, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
      obtain ⟨t0, t1, ht⟩ := tm hw hwl
      refine ⟨t0, t1, ht ▸ W.ha.rv_one (l := .alloc c 2) (fun a l' h1 h2 => ?_) hrf (by rw [ht]; rfl)⟩
      by_cases hi : W.H.IsInit a
      · obtain ⟨z, v, hz⟩ := hi
        simp only [Exec.In, Exec.fp, hz, List.mem_singleton] at h1 h2; rw [h1, h2]
      · obtain ⟨h, -⟩ := (World.alo_at R hi h1).2.op
        rw [Exec.In, h] at h2; exact List.mem_singleton.1 h2
    cases h with
    | grant D hw h0 hc he hf => obtain ⟨rfl, rfl⟩ := World.grant_val R D hw h0 hc hf; simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
    | @relinquish t i x v D =>
      obtain ⟨t0, t1, hv⟩ := rd
      obtain rfl : v = .tmem [t0, t1] := by simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hv
      simp [acc?, D.ev, Op.mapR] at hop; subst hop; rfl
    | @free t i x v D hx hw h0 hc =>
      obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := World.before_ R D.ev nofun
      have h7 := World.pool_val R a h1 h2 h3
      have hv := h5 (by rw [h7]; rfl)
      have hn := World.free_now R D hx hw h0 hc h6 h4
      rw [h7] at hv; subst hv
      simp [acc?, D.ev, Op.mapR] at hop; subst hop
      rcases Nat.mod_two_eq_zero_or_one (rk k t.1) with e | e <;> rw [e] at hn ⊢ <;> rw [hn] <;> rfl
    | @look t i x j s co v D hs hco =>
      obtain ⟨t0, t1, hv⟩ := rd
      obtain rfl : v = .tmem [t0, t1] := by simpa [Exec.rv, acc?, D.ev, Op.mapR, Op.rv?] using hv
      simp [acc?, D.ev, Op.mapR] at hop; subst hop
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> rcases hco with rfl | rfl <;> simp [Op.defined, Cond.eval]
  · obtain ⟨-, h, -⟩ := (World.alo_at R hi hl).2.op
    exact hw.2 h
  · -- both blocks have given back, and nothing is behind `a`
    obtain ⟨rfl, h⟩ := World.alo_at R hi hl
    obtain ⟨t, i, x, j, y, D, hc⟩ : ∃ t i x j y, W.Do t i x j y a ∧ fst k t.1 = c := by
      cases h with
      | grant D hw h0 hc he => exact ⟨_, _, _, _, _, D, (fst_even W.set (Fin.isLt _) (hc ▸ he)).trans hc⟩
      | relinquish D hx hw h0 hc | free D hx hw h0 hc => exact ⟨_, _, _, _, _, D, hc⟩
      | look D => simp [Exec.Writes, acc?, D.ev, Op.writes] at hw
    subst hc
    have free {c' : Nat} (hc' : c' < k.nctas) (h1 : fst k c' = fst k t.1) (h2 : bl k c' 0 = bl k t.1 0) : W.now (fst k t.1) (rk k c' % 2) a = { TmemState.init with cap := 0 } := by
      obtain ⟨g, rfl, g2, g3⟩ := W.set.thread (w := 0) (l := 0) hc' (by decide) (by decide)
      obtain ⟨_, _, _, _, b, _, B, -⟩ := World.freed R hd D h2.symm g2 g3
      rw [pool_fst, h1] at B
      have hb : W.Makes (fst k t.1) (.dealloc (rk k g.1 % 2) 0 16) b := ⟨_, _, _, _, _, B.ev⟩
      unfold World.now
      refine ite_eq_left ⟨b, hb, ?_⟩
      by_cases hne : b = a
      · exact .inl hne
      · exact .inr ((W.ha.wf.co_total _ _ hb.write.1 hw ⟨_, hb.write.2.1, hl⟩ hne).resolve_right (hlast b))
    have hlt := fst_lt W.set t.1.isLt
    have h0 := free hlt (fst_fst W.set t.1.isLt) (bl_fst W.set t.1.isLt (by decide))
    have h1 := free (oth_lt W.set hlt) ((fst_oth W.set hlt).trans (fst_fst W.set t.1.isLt)) ((bl_oth W.set hlt (by decide)).trans (bl_fst W.set t.1.isLt (by decide)))
    rw [oth_parity W.set hlt, even_fst W.set t.1.isLt] at h1
    rw [even_fst W.set t.1.isLt] at h0
    rw [World.pool_val R a hw hl hi, h0, h1]; rfl
end Lachesis.GemmListener

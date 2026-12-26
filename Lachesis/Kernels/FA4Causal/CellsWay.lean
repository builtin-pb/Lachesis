import Kernels.FA4Causal.Cells
import Proofs.Kit.Matrix.Handoff

/-! # The ways from one use of Tensor Memory to the next -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- Whether an event is one of Tensor Memory's instructions, which causality does not order with others. -/
def tcEv : Ev Loc → Bool
  | .issue c => c.tcgen05
  | .asyncWait (.tc _) | .fence .tcBefore | .fence .tcAfter => true
  | .acc ⟨_, .rmw _ u _ _⟩ => (u matches .alloc .. | .dealloc .. | .relinquish _)
  | _ => false
theorem Do.tc {P : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {t : Thread k} {x : Item} {i j : Nat} {y : Ev Loc} {e : E} (D : Do k q runs P ts F' H t x i j y e) : H.tcgen05 e = tcEv y := by
  unfold tcgen05; rw [D.ev]
  cases y with
  | acc a => obtain ⟨fp, op⟩ := a; cases op <;> first | rfl | (rename_i u _ _; cases u <;> rfl)
  | asyncWait w => cases w <;> rfl
  | fence f => cases f <;> rfl
  | _ => rfl

theorem thr_ext {t u : Thread k} (h1 : t.1.val = u.1.val) (h2 : wp t = wp u) (h3 : ln t = ln u) : t = u := by
  have a : t.2.val / 32 = u.2.val / 32 := h2
  have b : t.2.val % 32 = u.2.val % 32 := h3
  exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))

/-- A unit's event comes after its issue. -/
theorem work_edge {b i0 : E} {b1 : Access Loc E .unit} (he : H.ev b = .unit i0 b1) (ho : b1.op.obj = false) : H.BasePath i0 b := IssueEdge.base ⟨by simp [Exec.obj, acc?, he, ho], by simp [issueOf, he]⟩

/-- An arrival at a counted word, up to the one that a wait there reads. -/
theorem Counted.hear {I : Ids} [I.One] {E : Type} {G : Exec I E} (ha : G.Admitted) {l : I.Loc} (hC : G.Counted l) {A : Finset E} (hA : ∀ a, a ∈ A ↔ G.Arrival l a) {a b z : E} {t : I.Th} {r : I.Rec} {k n : Nat} {s : Strength Rd} {v : Val}
    (hb : G.ev b = .own t r k (.acc ⟨[l], .read s (.wait (.reached n)) v⟩)) (hra : G.Arrival l a) (hz : G.Arrival l z) (hrf : G.rf z l b) (hco : a = z ∨ G.co a z) :
    G.Before a b ∧ (G.rel a → G.acq b → G.MorallyStrong a b → G.Sync a b) := by
  have hd : G.Before z b := .single (.inr (.inr ⟨l, hrf⟩))
  refine ⟨hco.elim (fun h => h ▸ hd) fun h => .trans (Warp.arrive_before ha hC hA a ((hA a).2 hra) z ((hA z).2 hz) h) hd, fun hr hq hms => ?_⟩
  have hfp : G.CountedFp [l] A := Exec.CountedFp.of_word ha (fun w hw hl => (hC.writes hw hl).imp_right (hA w).2) fun a ha => by
    obtain ⟨_, _, _, _, u, he⟩ := (hA a).1 ha
    exact ⟨_, _, _, _, _, u, he, rfl, fun v => by cases v <;> simp [Upd.eval]⟩
  have hz' : G.AtomicWith z b := by
    obtain ⟨_, _, _, _, _, he'⟩ := hz
    exact Exec.AtomicWith.of_obj he' hb rfl rfl
  have hne : a ≠ b := by rintro rfl; obtain ⟨_, _, _, _, _, he⟩ := hra; rw [he] at hb; cases hb
  have hhop : G.ReadsFrom z b ∧ G.AtomicWith z b := ⟨.of_lone hrf fun _ => hC.one (ha.wf.rf_wf _ _ _ hrf).2.2.2, hz'⟩
  have hobs : Relation.TransGen (fun a b => G.ReadsFrom a b ∧ G.AtomicWith a b) a b := by
    rcases hco with rfl | hco
    · exact .single hhop
    · exact .tail (hfp.chain ha a ((hA a).2 hra) z ((hA z).2 hz) hco) hhop
  exact Exec.Sync.of_obs (.inr ⟨hobs, hms⟩) hr (Exec.heads_own hb rfl (by simp [Op.query])) hq hms hne

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' m n p c g : Nat} {x x' : Item} {r r' : Rec} {e e' i0 i1 a b : E} {y y' : Ev Loc} {en en' : Entry} {op op' : AsyncOp} {b1 b2 : Access Loc E .unit}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k q runs P ts F' H
set_option quotPrecheck false in
local notation "Pr" t => prog k q (Fin.val (Prod.fst t)) (wld runs t) (wp t) (ln t)

theorem po_ (D : Doo t x i j y e) (D' : Doo t x' i' j' y' e') (h : i < i' ∨ i = i' ∧ j < j') : H.po e e' := W.V.po D.ev D'.ev h
theorem lt_ (D : Doo t x i j y e) (D' : Doo t x' i' j' y' e') (h : x.toEntry.lt x'.toEntry) : i < i' := (W.idx D D').2 h
theorem way (D : Doo t x i j y e) (D' : Doo t x' i' j' y' e') (h : x.toEntry.lt x'.toEntry) (a : tcEv y = false := by rfl) (b : tcEv y' = false := by rfl) : H.BasePath e e' :=
  W.path D D' (.inl (W.lt_ D D' h)) (D.tc.trans a) (D'.tc.trans b)

/-- An entry of the plan before one that has an event has its own, `y` being what its record holds. -/
theorem sooner (D : Doo t x i j y e) (hx : en ∈ Pr t) (hlt : en.lt x.toEntry) {p : Nat} (h : ∀ m r', Is k q t ⟨en, m⟩ r' → (r'.own[j']?).bind (·[p]?) = some y') : ∃ m i' e', i' < i ∧ Doo t ⟨en, m⟩ i' j' y' e' := by
  obtain ⟨⟨_, hs⟩, hev⟩ := D
  obtain ⟨i', m, r', hi, hs'⟩ := W.done_ hs.came hx hlt
  obtain ⟨e', he'⟩ := W.there hs' hev (.inl hi) (h m r' hs'.is)
  exact ⟨m, i', e', hi, he'⟩
theorem fence_ (D : Doo t x i j y e) {f : Fence} {a1 a2 a3 : Nat} (hx : (⟨a1, a2, a3, .fence f⟩ : Entry) ∈ Pr t) (hlt : (⟨a1, a2, a3, .fence f⟩ : Entry).lt x.toEntry) : ∃ m i' e', i' < i ∧ Doo t ⟨⟨a1, a2, a3, .fence f⟩, m⟩ i' 0 (.fence f) e' :=
  W.sooner D hx hlt (j' := 0) (p := 0) fun m r' h => by unfold Is at h; cases h; rfl
theorem tcwait_ (D : Doo t x i j y e) {w : Bool} {a1 a2 a3 s : Nat} (hx : (⟨a1, a2, a3, .tcwait s w⟩ : Entry) ∈ Pr t) (hlt : (⟨a1, a2, a3, .tcwait s w⟩ : Entry).lt x.toEntry) : ∃ m i' e', i' < i ∧ Doo t ⟨⟨a1, a2, a3, .tcwait s w⟩, m⟩ i' 2 (.asyncWait (.tc w)) e' :=
  W.sooner D hx hlt (j' := 2) (p := 0) fun m r' h => by unfold Is at h; cases h; rfl

/-- **Into the work**: an ordinary event before an after-fence comes before the work issued behind the fence. -/
theorem into_work (D : Doo t x i j y e) (he : tcEv y = false) (D' : Doo t x' i' 0 (.issue op) i0) (hc : op.tcgen05 = true) {a1 a2 a3 : Nat} (hx : (⟨a1, a2, a3, .fence .tcAfter⟩ : Entry) ∈ Pr t)
    (h1 : x.toEntry.lt ⟨a1, a2, a3, .fence .tcAfter⟩) (h2 : (⟨a1, a2, a3, .fence .tcAfter⟩ : Entry).lt x'.toEntry) : H.BasePath e i0 := by
  obtain ⟨m, jf, f, hj, hf⟩ := W.fence_ D' hx h2
  exact path_after hf.ev (W.po_ D hf (.inl (W.lt_ D hf h1))) (W.po_ hf D' (.inl hj)) (by simp [tcgen05, D'.ev, hc]) (not_allocator (D.tc.trans he))

/-- **Out of a lane's work**: a load or store is over at a `tcgen05.wait` of its kind, and the before-fence behind that hands it on. -/
theorem out {w : Bool} (D : Doo t x i 0 (.issue (if w then .tcSt else .tcLd)) i0) (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false) {a1 a2 a3 b3 s : Nat} (hw : (⟨a1, a2, a3, .tcwait s w⟩ : Entry) ∈ Pr t) (hf : (⟨a1, a2, b3, .fence .tcBefore⟩ : Entry) ∈ Pr t)
    (h1 : x.toEntry.lt ⟨a1, a2, a3, .tcwait s w⟩) (h2 : a3 < b3) (D' : Doo t x' i' j' y' b) (hy : tcEv y' = false) (h3 : (⟨a1, a2, b3, .fence .tcBefore⟩ : Entry).lt x'.toEntry) : H.BaseCause e b := by
  obtain ⟨m, jf, f, hj, Df⟩ := W.fence_ D' hf h3
  obtain ⟨m', js, s, hjs, Ds⟩ := W.tcwait_ Df hw (.inr ⟨rfl, .inr ⟨rfl, h2⟩⟩)
  obtain ⟨s', h4, h5⟩ : H.ReportedTo e f := Issued.wait_before (w := w) ⟨by simp [issueOf, he], by simp [asyncOp, D.ev]⟩ (by simp [Exec.obj, acc?, he, ho]) Ds.ev Df.ev (W.po_ D Ds (.inl (W.lt_ D Ds h1))) (W.po_ Ds Df (.inl hjs))
  exact h4.reach.path (h5.trans (path_plain (W.po_ Df D' (.inl hj)) (.inr ⟨_, _, _, Df.ev⟩) (D'.tc.trans hy)))

/-- **Two works of a thread whose operands follow each other in the pipe** (S:41190–41206) are in order. -/
theorem piped (D : Doo t x i 0 (.issue op) i0) (D' : Doo t x' i' 0 (.issue op') i1) (h : x.toEntry.lt x'.toEntry) (he : H.ev e = .unit i0 b1) (he' : H.ev e' = .unit i1 b2) (hp : pipes (op, b1.op.operand?) (op', b2.op.operand?) = true) (hn : op ≠ .tcCp true) : H.BasePath e e' :=
  Pipe.base ⟨i0, i1, op, op', ⟨by simp [issueOf, he], by simp [asyncOp, D.ev]⟩, ⟨by simp [issueOf, he'], by simp [asyncOp, D'.ev]⟩, W.po_ D D' (.inl (W.lt_ D D' h)), by simpa [Exec.operand?, acc?, he, he'] using hp, fun h => (hn h).elim⟩

/-- The lane that has a warp's products made. -/
def _root_.Lachesis.FA4Causal.Lead (runs : Thread k → List Rec) (t : Thread k) : Prop := wp t = 12 ∧ ln t = (wld runs t).lead (wp t)
omit W in
theorem lead_ext (h : Lead runs t) (h' : Lead runs u) (hc : u.1 = t.1) : u = t := by
  refine thr_ext (congrArg Fin.val hc) (h'.1.trans h.1.symm) ?_
  rw [h.2, h'.2, h.1, h'.1]; unfold wld; rw [hc]

/-- **A commit heard**: who is past a wait for a phase that a commit ends comes after its signal, and the commit is the leading lane's. -/
theorem commit_of {wd : Wd} (hw : Waits_ k q u.1 (wld runs u) (wp u) (ln u) wd m x'.toEntry) (D' : Doo u x' i' wd.stW y' b) (hn : n < m) (hk : (∃ s, wd = .sc s) ∨ ∃ s, wd = .sd s) :
    ∃ (t : Thread k) (xa : Item) (ia : Nat) (e0 a : E), t.1 = u.1 ∧ Lead runs t ∧ Arrives_ k q t.1 (wld runs t) (wp t) (ln t) wd n 0 xa.place ∧ Doo t xa ia 0 (.issue .commit) e0 ∧ H.issueOf a = some e0 ∧ H.BasePath a b := by
  obtain ⟨u', xa, ia, e0, a, hu', hh, hb, hp⟩ := W.heard hw D' hn (p := 0) (by rcases hk with ⟨s, rfl⟩ | ⟨s, rfl⟩ <;> exact Nat.one_pos)
  obtain ⟨ya, Da, hsrc⟩ := hh.src
  have hs := hh.seat; have hd := hh.does; have hup := hh.upd
  have hlu : Lead runs u' ∧ (∃ o, xa.act = .commit o) ∧ wd.stA = 0 := by
    generalize xa.place = pl at hs
    rcases hk with ⟨s, rfl⟩ | ⟨s, rfl⟩ <;> cases hs <;> exact ⟨⟨‹_›, ‹_›⟩, ⟨_, hd⟩, rfl⟩
  obtain ⟨hlu, ⟨o, hact⟩, hst⟩ := hlu
  rw [hst] at Da
  obtain ⟨⟨rc, hsn⟩, hev⟩ := id Da
  have hi := hsn.is
  unfold Is at hi; rw [hact] at hi
  obtain ⟨_, _, heq, hr1, j1, hj1⟩ := W.V.of_own hev
  cases heq
  rw [hsn.rec_] at hr1; cases hr1
  have hya : ya = .issue .commit := by
    cases hi
    rcases j1 with _ | j1 <;> simp at hj1
    exact hj1.symm
  subst hya
  have hiss : H.issueOf a = some e0 := by
    rcases hsrc with rfl | ⟨-, h, -⟩
    · obtain ⟨_, _, _, _, h, _⟩ := hup
      simp [acc?, hev] at h
    · exact h
  exact ⟨u', xa, ia, e0, a, hu', hlu, hs, Da, hiss, hp⟩

/-- **Out of the products**: who is past a wait for the phase that a commit behind a product ends comes after the product. -/
theorem made {wd : Wd} (hl : Lead runs t) (D : Doo t x i 0 (.issue op) i0) (hop : op.committed = true) (he : H.ev e = .unit i0 b1) (ho : b1.op.obj = false) (hu : u.1 = t.1)
    (hw : Waits_ k q u.1 (wld runs u) (wp u) (ln u) wd m x'.toEntry) (D' : Doo u x' i' wd.stW y' b) (hn : n < m) (hk : (∃ s, wd = .sc s) ∨ ∃ s, wd = .sd s)
    (hpl : ∀ w l pl, Arrives_ k q t.1 (wld runs t) w l wd n 0 pl → x.t < pl.1 ∨ x.t = pl.1 ∧ (x.j < pl.2.1 ∨ x.j = pl.2.1 ∧ x.s < pl.2.2)) : H.BaseCause e b := by
  obtain ⟨u', xa, ia, e0, a, hu', hlu, hs, Da, hiss, hp⟩ := W.commit_of hw D' hn hk
  obtain rfl := lead_ext hl hlu (hu'.trans hu)
  exact (Issued.reported ⟨by simp [issueOf, he], by simp [asyncOp, D.ev]⟩ (by simp [Exec.obj, acc?, he, ho]) hop (W.po_ D Da (.inl (W.lt_ D Da (hpl _ _ _ hs)))) (by simp [asyncOp, Da.ev]) hiss).reach.path hp

/-- **An arrival heard**: who is past a wait for `m` phases comes after the arrival of each earlier phase and seat. -/
theorem came_by {wd : Wd} (hk : (∃ s, wd = .rd s) ∨ (∃ s, wd = .tl s) ∨ ∃ s, wd = .bar s) (hw : Waits_ k q u.1 (wld runs u) (wp u) (ln u) wd m x'.toEntry) (D' : Doo u x' i' wd.stW y' b) (hn : n < m) (hp : p < wd.mode.slots) :
    ∃ (v : Thread k) (xa : Item) (ia : Nat) (ya : Ev Loc) (a : E), v.1 = u.1 ∧ Arrives_ k q v.1 (wld runs v) (wp v) (ln v) wd n p xa.place ∧ Doo v xa ia wd.stA ya a ∧ tcEv ya = false ∧ H.BasePath a b := by
  obtain ⟨v, xa, ia, e0, a, hv, hh, hb, hp⟩ := W.heard hw D' hn hp
  obtain ⟨ya, Da, hsrc⟩ := hh.src
  have hs := hh.seat; have hd := hh.does
  refine ⟨v, xa, ia, ya, a, hv, hs, ?_⟩
  have hact : (∃ o tx, xa.act = .arrive o tx) ∨ ∃ s b n ws, xa.act = .bar s b n ws := by
    rcases hk with ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact .inl ⟨_, _, hd⟩
    · exact .inl ⟨_, _, hd⟩
    · obtain ⟨s, ws, h⟩ := hd; exact .inr ⟨_, _, _, _, h⟩
  obtain ⟨⟨rc, hsn⟩, hev⟩ := id Da
  have hi := hsn.is
  unfold Is at hi
  obtain ⟨_, _, heq, hr1, j1, hj1⟩ := W.V.of_own hev
  cases heq
  rw [hsn.rec_] at hr1; cases hr1
  have hya : (∀ op, ya ≠ .issue op) ∧ tcEv ya = false := by
    rcases hk with ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rcases hact with ⟨o, tx, h⟩ | ⟨_, _, _, _, h⟩
      · rw [h] at hi; cases hi; rcases j1 with _ | j1 <;> simp [Wd.stA, Wd.isBar] at hj1; subst hj1; exact ⟨nofun, rfl⟩
      · cases h.symm.trans hd
    · rcases hact with ⟨o, tx, h⟩ | ⟨_, _, _, _, h⟩
      · rw [h] at hi; cases hi; rcases j1 with _ | j1 <;> simp [Wd.stA, Wd.isBar] at hj1; subst hj1; exact ⟨nofun, rfl⟩
      · cases h.symm.trans hd
    · rcases hact with ⟨o, tx, h⟩ | ⟨_, _, _, _, h⟩
      · obtain ⟨_, _, h'⟩ := hd; cases h.symm.trans h'
      · rw [h] at hi; cases hi; rcases j1 with _ | j1 <;> simp [Wd.stA, Wd.isBar, met] at hj1; subst hj1; exact ⟨nofun, rfl⟩
  have ha : a = e0 := by
    rcases hsrc with h | ⟨-, -, op, h⟩
    · exact h
    · exact (hya.1 op h).elim
  subst ha
  exact ⟨Da, hya.2, hp⟩

theorem nt32 : k.nthreads % 32 = 0 := by rw [W.set.nthreads]

variable (hP : ∀ t, P t = runs t)
include hP

/-- Every record is quiet or an entry's. -/
theorem seen_or (hr : (runs t)[i]? = some r) : Quiet r ∨ ∃ x, Seen k q runs P ts F' t i x r := by
  have hr' : (P t)[i]? = some r := by rw [hP]; exact hr
  rcases (W.L t).path.at hr' with ⟨-, h, -⟩ | ⟨x, -, h3, hd, -⟩
  · exact .inl h
  · exact .inr ⟨x, .inl h3, hr, hd⟩

/-- An arrival at a meeting is of the entry that meets there. -/
theorem met_entry {c' w' m' j1 : Nat} {s' : Strength (Rd × Wr)} {v' : Val} (h : H.ev e = .own u (u, i) j1 (.acc ⟨[.meet c' w' full m'], .rmw s' .rendezvousArrive none v'⟩)) :
    c' = u.1 ∧ w' = wp u ∧ ∃ x : Item, Doo u x i j1 (.acc ⟨[.meet c' w' full m'], .rmw s' .rendezvousArrive none v'⟩) e ∧ x.m = m' ∧ x.act.site.isSome ∧ s' = if x.act.ord then .strong (.relaxed, .release) .cta else .weak := by
  obtain ⟨_, r, heq, hr, j2, hj⟩ := W.V.of_own h
  cases heq
  rcases W.seen_or hP hr with hq | ⟨x, hs⟩
  · exfalso
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hj
    obtain ⟨-, h3 | ⟨st', h3, hq⟩⟩ := hq
    · rw [h3] at h1; simp at h1
    · have := hq _ (by have := List.mem_of_getElem? h1; rw [h3, List.mem_singleton] at this; subst this; exact List.mem_of_getElem? h2)
      exact this
  · have ha := hs.is.oacc hj
    have nb {c o n : Nat} (h : [Loc.meet c' w' full m'] = by_ c o n) : False := by
      have : Loc.meet c' w' full m' ∈ by_ c o n := by rw [← h]; exact .head _
      obtain ⟨p, h, -⟩ := mem_by.1 this; rw [sm_eq] at h; cases h
    generalize hf : (⟨[.meet c' w' full m'], .rmw s' .rendezvousArrive none v'⟩ : Access Loc Empty .thread) = b at ha
    generalize hx : x.act = act at ha
    cases ha <;> simp only [Access.mk.injEq] at hf <;> first | (exfalso; obtain ⟨-, hf⟩ := hf; cases hf; done) | skip
    rename_i hs'
    obtain ⟨h1, h2⟩ := hf
    simp only [List.cons.injEq, Loc.meet.injEq, and_true, true_and] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    cases h2
    exact ⟨rfl, rfl, x, ⟨⟨_, hs⟩, h⟩, rfl, by rw [hx]; exact hs', by rw [hx]⟩

/-- **Who is past `bar.warp.sync` comes after each lane's arrival there.** -/
theorem warp_sync {s0 : Nat} (hs : Seen k q runs P ts F' t i x r) (hx : x.act = .wbar s0) {v' : Val} (hb : H.ev b = .own t (t, i) 1 (.acc ⟨[.meet t.1 (wp t) full x.m], .read (.strong .acquire .cta) (.wait (.reached 32)) v'⟩)) (hc : u.1 = t.1) (hw : wp u = wp t) :
    ∃ i' j1 y a, Doo u x i' j1 y a ∧ tcEv y = false ∧ H.BasePath a b := by
  obtain ⟨z, hz, hrf, a, ⟨i', k2, s', v', ha, -⟩, hco⟩ := Warp.joined (.unpaired W.set.dec.paired) W.V.later W.he (fun ha hlt hw => W.V.back ha (.inr ⟨rfl, hlt⟩) hw) W.ha (by rw [Warp.peers W.nt32]; exact hb) (congrArg Fin.val hc) hw (full_names _)
  have hC := Warp.meet_counted (.unpaired W.set.dec.paired) W.V.later W.he t.1 (wp t) full x.m
  have hA : ∀ a, a ∈ (Exec.Counted.finite W.he (.meet t.1 (wp t) full x.m)).toFinset ↔ H.Arrival (.meet t.1 (wp t) full x.m) a := by simp
  obtain ⟨h1, h2⟩ := Counted.hear W.ha hC hA hb ⟨_, _, _, _, _, ha⟩ hz hrf hco
  obtain ⟨-, -, x', Dx, hm, hs', hstr⟩ := W.met_entry hP ha
  obtain ⟨⟨r', hs2⟩, -⟩ := id Dx
  have hpu : plan q runs u = items 0 (prog k q t.1 (wld runs t) (wp t) (ln u)) := by unfold plan wld; rw [hc, hw]
  have h3 := W.mem hs2.came
  rw [hpu] at h3
  have := same_meet h3 (W.mem hs.came) hs' (by rw [hx]; rfl) hm
  subst this
  rw [hx] at hstr
  subst hstr
  have ca := W.V.cta_own ha; have cb := W.V.cta_own hb
  refine ⟨i', k2, _, a, Dx, rfl, (h2 (by simp [Exec.rel, Exec.acc?, ha, Op.rel, Act.ord]) (by simp [Exec.acq, Exec.acc?, hb, Op.acq]) (.of_acc ha hb (.inr ⟨?_, ?_⟩))).base (not_restrictedFence_acc ha) (not_restrictedFence_acc hb)⟩
  · simp [ScopeIncludes, scope?, acc?, ha, Op.scope?, ca, cb, hc, Act.ord]
  · simp [ScopeIncludes, scope?, acc?, hb, Op.scope?, ca, cb, hc]
end Play
end Lachesis.FA4Causal

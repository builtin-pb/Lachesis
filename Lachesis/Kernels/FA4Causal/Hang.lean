import Kernels.FA4Causal.HangTime
import Kernels.FA4Causal.Alloc
import Proofs.Kit.Warp.Answer
import Proofs.Kit.Warp.Idle

/-! # A run that stops for good: where each thread is -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call}

/-- Runs whose execution stops for good at the events `D`, each thread as far on its plan as it is. -/
structure Hang (k : KLaunch) (d : KDecoded) (q : Call) (runs : Thread k → List Rec) {E : Type} (G : Exec (ids (Thread k) Nat Nat Loc) E) (D : E → Prop) (P Q : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (z : Thread k → State) : Prop where
  set : Setup k d q
  isRuns : (k.prog d).Runs runs
  he : (k.prog d).Executes runs G
  hh : G.HangAt D
  calm : ∀ e t r k', D e → G.ev e ≠ .own t r k' .fail
  L : ∀ t, Lane k d q runs runs t (P t) (Q t) (ts t) (F' t) (z t)
  over : ∀ t u : Thread k, u.1 = t.1 → runs u ≠ [] → (∀ e r j y, G.ev e = .own t r j y → D e) → ∀ r y, ¬Valid (env k d t) (z t) r y

/-- The stage of a record at which its thread comes to the meeting. -/
def Act.at_ (a : Act) : Nat := if a.issues.isSome then 1 else 0

/-- In which order the waits of one record come. -/
def sub : Op Empty .thread → Nat
  | .read _ (.wait (.reached n)) _ => if n = 32 then 0 else 2
  | _ => 1
theorem sub_le (op : Op Empty .thread) : sub op ≤ 2 := by unfold sub; split <;> (try split) <;> omega

open Classical in
/-- The place of a record's entry. -/
noncomputable def placeAt (P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (t : Thread k) (i : Nat) : Place := if h : ∃ x, Came P ts F' t i x then h.choose.place else (0, 0, 0)

/-- When an event waits. -/
noncomputable def rk (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) {E : Type} (G : Exec (ids (Thread k) Nat Nat Loc) E) (b : E) : Nat := match G.ev b with
  | .own t (_, i) _ (.acc acc) => 4 * tau k q t.1 (wld runs t) (wp t) (placeAt P ts F' t i) + sub acc.op
  | _ => 0

/-- An event of a thread's next record, or of one before, whose wait is not over. -/
structure Halt (k : KLaunch) (q : Call) (runs : Thread k → List Rec) {E : Type} (G : Exec (ids (Thread k) Nat Nat Loc) E) (D : E → Prop) (P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (t : Thread k) (x : Item) (i j : Nat) (acc : Access Loc Empty .thread) (b : E) : Prop where
  waits : G.WaitsAt D b
  came : Came P ts F' t i x
  ev : G.ev b = .own t (t, i) j (.acc acc)
  blocks : acc.op.blocks = true
  what : (∃ (r : Rec) (m : Nat), Seen k q runs P ts F' t i x r ∧ (r.own[j]?).bind (·[m]?) = some (Ev.acc acc) ∧ OAcc k q t.1 (wp t) (ln t) x.m x.act j acc) ∨
    x.act.site.isSome ∧ j = x.act.at_ + 1 ∧ (∃ s v, acc = ⟨[.meet t.1 (wp t) full x.m], .read s (.wait (.reached 32)) v⟩)
  come : x.act.site.isSome → x.act.at_ < j → ∃ (a : E) (s : Strength (Rd × Wr)) (v : Val), D a ∧ G.ev a = .own t (t, i) x.act.at_ (.acc ⟨[.meet t.1 (wp t) full x.m], .rmw s .rendezvousArrive none v⟩)
  num : ∀ {a : E} {j' m' : Nat} {s : Strength (Rd × Wr)} {v : Val}, D a → G.ev a = .own t (t, i) j' (.acc ⟨[.meet t.1 (wp t) full m'], .rmw s .rendezvousArrive none v⟩) → x.m = m' ∧ x.act.site.isSome

theorem OAcc.num {c w l m m' j : Nat} {a : Act} {s : Strength (Rd × Wr)} {v : Val} (h : OAcc k q c w l m a j ⟨[.meet c w full m'], .rmw s .rendezvousArrive none v⟩) : m = m' ∧ a.site.isSome := by
  have nb {c' o n : Nat} (h : [Loc.meet c w full m'] = by_ c' o n) : False := by
    have : Loc.meet c w full m' ∈ by_ c' o n := by rw [← h]; exact .head _
    obtain ⟨p, h, -⟩ := mem_by.1 this; rw [sm_eq] at h; cases h
  generalize hf : (⟨[.meet c w full m'], .rmw s .rendezvousArrive none v⟩ : Access Loc Empty .thread) = b at h
  cases h <;> simp only [Access.mk.injEq] at hf <;> first | (exfalso; obtain ⟨-, hf⟩ := hf; cases hf; done) | skip
  rename_i hs
  obtain ⟨h1, -⟩ := hf
  simp only [List.cons.injEq, Loc.meet.injEq, and_true, true_and] at h1
  exact ⟨h1.symm, hs⟩

theorem Did.comes {c w l m : Nat} {a : Act} {r : Rec} (h : Did k q c w l m a r) (hs : a.site.isSome) : ∃ s v, (r.own[a.at_]?).bind (·[1]?) = some (Ev.acc ⟨[.meet c w full m], .rmw s .rendezvousArrive none v⟩) := by
  cases h <;> first | (cases hs; done) | exact ⟨_, _, rfl⟩

namespace Hang
variable {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (A : Hang k d q runs G D P Q ts F' z) {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) (hH : H.Admitted)
  {t u : Thread k} {i i' j j' m : Nat} {x x' : Item} {en : Entry} {b e : E} {v : Ev Loc} {acc : Access Loc Empty .thread}
include A

theorem po {a b : E} {v v' : Ev Loc} (ha : G.ev a = .own t (t, i) j v) (hb : G.ev b = .own t (t, i') j' v') (h : i < i' ∨ i = i' ∧ j < j') : G.po a b := by
  have hro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨_, _, _, _, h, _⟩ := id A.he; exact h
  exact Prog.po_own hro ha hb h

omit A in
include hp in
theorem ev_iff (x : {e // D e}) {r : Thread k × Nat} : H.ev x = .own t r j v ↔ G.ev x.1 = .own t r j v := by
  have := hp.1 x
  constructor
  · intro h; rw [h] at this; exact this.symm
  · intro h; rw [h] at this
    cases h1 : H.ev x <;> rw [h1] at this <;> simp [Event.mapE] at this ⊢; exact this

/-- An event of a stage of one is told by its place. -/
theorem only_ {r : Rec} {y y' : Ev Loc} {a b : E} (hr : (runs t)[i]? = some r) (h : r.own[j]? = some [v]) (h1 : G.ev a = .own t (t, i) j y) (h2 : G.ev b = .own t (t, i) j y') : a = b := by
  obtain ⟨name, inj, -, hn, -⟩ := A.he
  obtain ⟨n, j1, a1, b1, c1⟩ := Prog.own_name hn h1
  obtain ⟨n', j2, a2, b2, c2⟩ := Prog.own_name hn h2
  cases a1; cases a2
  simp only [ownAt, hr, Option.bind_some, h] at c1 c2
  rcases j1 with _ | j1 <;> rcases j2 with _ | j2 <;> simp at c1 c2
  exact inj (b1.trans b2.symm)

include hp in
/-- With an operation's issue there is all its unit does. -/
theorem units {i0 : {e // D e}} {n : Nat} {r : Rec} {y : Ev Loc} {b0 : Access Loc Nat .unit} (h0 : H.ev i0 = .own t (t, i) 0 y) (hr : (runs t)[i]? = some r) (hy : r.own[0]? = some [y]) (hb : (r.unit[n]?).bind (·[j]?) = some b0) :
    ∃ e b, H.ev e = .unit i0 b ∧ b.fp = b0.fp ∧ (∀ s q v, b0.op = .read s q v → b.op = .read s q v) ∧ (∀ s n, b0.op = .write s n → b.op = .write s n) ∧ ∀ s q w v, b0.op = .rmw s q w v → b.op = .rmw s q w v := by
  obtain ⟨U, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
  have hn0 : ∃ x, ownAt runs t i 0 n = some x := by
    -- the unit's number is its issue's
    obtain ⟨name, -, hcov, hn, -⟩ := A.he
    obtain ⟨e, he⟩ := hcov (.unit t i n j) (by simp only [Prog.evAt, hr, Option.bind_some, hb]; rfl)
    obtain ⟨i1, b, -, hi1, -⟩ := Prog.unit_ev hn he hr hb
    have h1 := hn i1
    rw [hi1] at h1
    simp only [Prog.evAt, Option.map_eq_some_iff] at h1
    obtain ⟨x, h1, -⟩ := h1
    exact ⟨x, h1⟩
  obtain ⟨x, hx⟩ := hn0
  obtain ⟨e, i1, b1, he, hi1, name, hb1⟩ := A.he.unit_event hr hb hx
  obtain rfl : i1 = i0.1 := A.only_ hr hy hi1 ((ev_iff hp i0).1 h0)
  have hde : D e := A.hh.2.2.1 e i0.1 i0.2 (by simp [issueOf, he])
  have h9 := hp.1 ⟨e, hde⟩
  simp only [he] at h9
  have hf := congrArg Access.fp hb1
  have ho := congrArg Access.op hb1
  simp only at hf ho
  cases h10 : H.ev ⟨e, hde⟩ with
  | init => rw [h10] at h9; cases h9
  | own => rw [h10] at h9; cases h9
  | unit i2 b2 =>
    rw [h10] at h9
    simp only [Event.mapE, Event.unit.injEq] at h9
    obtain ⟨h11, h12⟩ := h9
    obtain rfl : i2 = i0 := Subtype.ext h11
    refine ⟨⟨e, hde⟩, b2, h10, ?_, ?_, ?_, ?_⟩ <;> obtain ⟨fp2, op2⟩ := b2 <;> subst h12
    · exact hf
    · rintro s q v h; rw [h] at ho; cases op2 <;> simp [Op.mapR] at ho ⊢; exact ho
    · rintro s n h; rw [h] at ho; cases op2 <;> simp [Op.mapR] at ho ⊢; exact ho
    · rintro s q w v h; rw [h] at ho; cases op2 <;> simp [Op.mapR] at ho ⊢; exact ho

include hp hH in
/-- What is done is an execution as far as it goes, with every thread on its plan. -/
theorem play : Play k d q runs runs H P Q ts F' z where
  V := { set := A.set
         tails := fun t => ⟨z t, [], (A.L t).run, by simp, .inl rfl⟩
         later := A.isRuns.later
         met := A.isRuns.2.1
         sched := A.isRuns.2.2
         he := A.he.performs (A.he.before A.hh) hp
         ha := hH
         back := fun {e t i k' y} hev {i' k'' j z} hlt ho => by
           obtain ⟨e', he'⟩ := A.he.own_event ho
           have h1 := (ev_iff hp e).1 hev
           exact ⟨⟨e', A.he.before A.hh _ _ e.2 (A.po he' h1 hlt)⟩, (ev_iff hp _).2 he'⟩
         units := A.units hp
         all := .inl fun e t r k' h => A.calm e.1 t r k' e.2 ((ev_iff hp e).1 h) }
  L := A.L

theorem done_before {b : E} (hb : G.WaitsAt D b) (hev : G.ev b = .own t (t, i) j v) {e : E} {v' : Ev Loc} (he : G.ev e = .own t (t, i') j' v') (h : i' < i ∨ i' = i ∧ j' < j) : D e :=
  hb.2.2 e (A.po he hev h)

include hp hH in
/-- **A record all of whose events are done, or up to a wait, is not a wrong one.** -/
theorem not_wrong {r0 : Rec} {rs : List Rec} {F'' : List Item} (hQ : Q t = r0 :: rs) (hF : F' t = x :: F'') (hx : Looks k q t x r0) (ho : ¬Ok k t x r0) (hbad : Bad x.act r0 → r0.fails = true)
    (ev : ∀ {j m : Nat} {y : Ev Loc}, (r0.own[j]?).bind (·[m]?) = some y → ∃ e : {e // D e}, H.ev e = .own t (t, (P t).length) j y) : False := by
  have W := A.play hp hH
  refine truth W.V W.L _ t.1 t x r0 rs F'' rfl hQ hF ho (Nat.lt_succ_self _) ?_
  rcases hx.parts ho with ⟨hr, -, -, hc⟩ | ⟨ht, -, -⟩
  · refine .inl ⟨hr, .inr ?_⟩
    rcases hc with hb' | ⟨i1, j2, sem, v, hw⟩
    · exfalso
      obtain ⟨st, h1, h2⟩ := StepOut.fails_iff.1 (hbad hb')
      obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 h1
      obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 h2
      obtain ⟨e, he⟩ := ev (j := k1) (m := j1) (y := .fail) (by simp [hk, hj1])
      exact A.calm e.1 _ _ _ e.2 ((ev_iff hp e).1 he)
    · obtain ⟨e, he⟩ := ev hw; exact ⟨e, i1, sem, v, he⟩
  · exact .inr ⟨ht, fun j y hy => ev hy⟩

include hp hH in
/-- **A thread that waits is at an entry of its plan.** -/
theorem halt (hb : G.WaitsAt D b) : ∃ t x i j acc, Halt k q runs G D P ts F' t x i j acc b := by
  have W := A.play hp hH
  obtain ⟨t, r0, j, acc, hev, hbl⟩ : ∃ t r j acc, G.ev b = .own t r j (.acc acc) ∧ acc.op.blocks = true := by
    have h := hb.2.1
    cases he : G.ev b with
    | init => simp [Exec.blocks, acc?, he] at h
    | unit i a => obtain ⟨fp, op⟩ := a; cases op <;> simp [Exec.blocks, acc?, he, Op.blocks] at h
    | own t r j y =>
      cases y with
      | acc a =>
        refine ⟨t, r, j, a, rfl, ?_⟩
        obtain ⟨fp, op⟩ := a
        cases op with
        | read s u v => cases u <;> first | rfl | (simp [Exec.blocks, acc?, he, Op.mapR, Op.blocks] at h)
        | rmw s u b v => rcases b with _ | b <;> [skip; cases b] <;> first | rfl | (simp [Exec.blocks, acc?, he, Op.mapR, Op.blocks] at h)
        | _ => simp [Exec.blocks, acc?, he, Op.mapR, Op.blocks] at h
      | _ => simp [Exec.blocks, acc?, he] at h
  obtain ⟨i, m, r, rfl, hr, hj⟩ := A.he.upTo.own_at hev
  -- all of a record before is done
  have ev {r' : Rec} {i' j' m' : Nat} {y : Ev Loc} (hr' : (runs t)[i']? = some r') (hy : (r'.own[j']?).bind (·[m']?) = some y) (h : i' < i ∨ i' = i ∧ j' < j) : ∃ e : {e // D e}, G.ev e.1 = .own t (t, i') j' y ∧ H.ev e = .own t (t, i') j' y := by
    obtain ⟨e, he⟩ := A.he.own_event (t := t) (i := i') (k := j') (j := m') (x := y) (by simp only [ownAt, hr', Option.bind_some]; exact hy)
    have hd := A.done_before hb hev he h
    exact ⟨⟨e, hd⟩, he, (ev_iff hp _).2 he⟩
  have quiet {r : Rec} (hq : Quiet r) (hj : (r.own[j]?).bind (·[m]?) = some (Ev.acc acc)) : False := by
    obtain ⟨-, h | ⟨y, h, hq⟩⟩ := hq
    · simp [h] at hj
    · rw [h] at hj; rcases j with _ | j <;> simp at hj
      have hq := hq _ (List.mem_of_getElem? hj)
      obtain ⟨fp, op⟩ := acc
      unfold QuietEv at hq; split at hq
      · rename_i heq; cases heq; cases hbl
      · rename_i heq; cases heq
      · exact hq
  have hE := (A.L t).ends
  have e1 := (A.L t).eq
  by_cases hlt : i < (P t).length
  · have hPi : (P t)[i]? = some r := by
      rw [e1, List.getElem?_append_left hlt] at hr; exact hr
    rcases (A.L t).path.at hPi with ⟨-, hq, -⟩ | ⟨x, -, h3, hd, -⟩
    · exact (quiet hq hj).elim
    · have hs : Seen k q runs P ts F' t i x r := ⟨.inl h3, hr, hd⟩
      refine ⟨t, x, i, j, acc, hb, .inl h3, hev, hbl, .inl ⟨r, m, hs, hj, hd.oacc hj⟩, fun hsite hat => ?_, fun _ ha => ?_⟩
      · obtain ⟨s, v, hv⟩ := Did.comes hd hsite
        obtain ⟨e, h1, -⟩ := ev hr hv (.inr ⟨rfl, hat⟩)
        exact ⟨e.1, s, v, e.2, h1⟩
      · obtain ⟨_, _, _, h5, h6, h7⟩ := A.he.upTo.own_at ha
        cases h5; rw [hr] at h6; cases h6
        exact (hd.oacc h7).num
  -- past the path
  have hq : (Q t)[i - (P t).length]? = some r := by rw [e1, List.getElem?_append_right (by omega)] at hr; exact hr
  generalize hQ : Q t = q' at hE hq
  generalize hF : F' t = f at hE
  rw [hQ] at e1
  cases hE with
  | live | over => simp at hq
  | @untold r0 rs _ hq0 ho' =>
    exfalso
    have hr0 : (runs t)[(P t).length]? = some r0 := by rw [e1]; simp
    by_cases h : i = (P t).length
    · subst h
      simp at hq; subst hq
      exact quiet hq0 hj
    · refine ho' fun st hst fp v hm hfix a hi => ?_
      obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 hst
      obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 hm
      obtain ⟨e, -, he⟩ := ev hr0 (j' := k1) (m' := j1) (y := .acc ⟨fp, .read .weak .ret v⟩) (by simp [hk, hj1]) (.inl (by omega))
      exact W.V.heard he hfix hi
  | @wrong x r0 rs F'' hx ho' hbad =>
    have hr0 : (runs t)[(P t).length]? = some r0 := by rw [e1]; simp
    have hi : i = (P t).length := by
      by_contra hi
      refine A.not_wrong hp hH hQ hF hx ho' hbad fun hy => ?_
      obtain ⟨e, -, he⟩ := ev hr0 hy (.inl (by omega)); exact ⟨e, he⟩
    subst hi
    simp at hq; subst hq
    -- the wait of the record's meeting is not over
    have hw {i1 j2 : Nat} {sem : Strength Rd} {v : Val} (hs : x.act.site.isSome) (hlt : i1 < j) (h : (r0.own[i1]?).bind (·[j2]?) = some (.acc ⟨[.meet t.1 (wp t) full x.m], .read sem (.wait (.reached 32)) v⟩)) : False := by
      obtain ⟨e, -, he⟩ := ev hr0 h (.inr ⟨rfl, hlt⟩)
      refine truth W.V W.L _ t.1 t x r0 rs F'' rfl hQ hF ho' (Nat.lt_succ_self _) (.inl ⟨?_, .inr ⟨e, i1, sem, v, he⟩⟩)
      rcases hx.parts ho' with ⟨h, -⟩ | ⟨-, h, -⟩
      · exact h
      · rw [h] at hs; cases hs
    have came : Came P ts F' t (P t).length x := .inr ⟨rfl, F'', hF⟩
    cases hx with
    | plain h hd =>
      exfalso
      rcases Shape.parts (.plain h hd) ho' with ⟨-, -, h', -⟩ | ⟨ht, -, -⟩
      · rw [h] at h'; cases h'
      · have ha := hd.oacc hj
        rcases ht with ⟨_, ht⟩ | ht <;> rw [ht] at ha <;> cases ha <;> first | (cases hbl; done) | (rename_i h9; cases h9; done) | (rename_i h9 _; cases h9)
    | bad => rcases j with _ | j <;> rcases m with _ | m <;> simp at hj
    | tcBad => rcases j with _ | _ | j <;> rcases m with _ | m <;> simp at hj
    | met hs' ha hn =>
      have hsi : x.act.site.isSome := by rw [hs']; rfl
      have h1 : j = 1 := by
        rcases j with _ | _ | j
        · rcases m with _ | _ | m <;> simp [FA4Causal.met] at hj; subst hj; cases hbl
        · rfl
        · exact (hw (i1 := 1) (j2 := 0) hsi (by omega) rfl).elim
      subst h1
      have hat : x.act.at_ = 0 := by unfold Act.at_; rw [hn]; rfl
      rcases m with _ | m <;> simp [FA4Causal.met] at hj
      refine ⟨t, x, _, 1, acc, hb, came, hev, hbl, .inr ⟨hsi, by rw [hat], _, _, hj.symm⟩, fun _ _ => ?_, fun {a j' m' s v} hda ha => ⟨?_, hsi⟩⟩
      · obtain ⟨e, h1, -⟩ := ev hr0 (j' := 0) (m' := 1) rfl (.inr ⟨rfl, by decide⟩)
        exact ⟨e.1, _, _, e.2, by rw [hat]; exact h1⟩
      · obtain ⟨_, m1, _, h5, h6, h7⟩ := A.he.upTo.own_at ha
        cases h5; rw [hr0] at h6; cases h6
        rcases Nat.lt_or_ge j' 2 with h | h
        · rcases j' with _ | _ | j' <;> rcases m1 with _ | _ | m1 <;> simp [FA4Causal.met] at h7 <;> first | exact h7.1 | omega
        · exact (hb.1 (A.he.before A.hh _ _ hda (A.po hev ha (.inr ⟨rfl, h⟩)))).elim
    | tc hs' he0 hv =>
      have hsi : x.act.site.isSome := by rw [hs']; rfl
      have h1 : j = 2 := by
        rcases j with _ | _ | _ | j
        · rcases m with _ | m <;> simp at hj
        · rcases m with _ | _ | m <;> simp [FA4Causal.met] at hj; subst hj; cases hbl
        · rfl
        · exact (hw (i1 := 2) (j2 := 0) hsi (by omega) rfl).elim
      subst h1
      have hat : x.act.at_ = 1 := by unfold Act.at_; rw [he0]; rfl
      rcases m with _ | m <;> simp [FA4Causal.met] at hj
      refine ⟨t, x, _, 2, acc, hb, came, hev, hbl, .inr ⟨hsi, by rw [hat], _, _, hj.symm⟩, fun _ _ => ?_, fun {a j' m' s v} hda ha => ⟨?_, hsi⟩⟩
      · obtain ⟨e, h1, -⟩ := ev hr0 (j' := 1) (m' := 1) rfl (.inr ⟨rfl, by decide⟩)
        exact ⟨e.1, _, _, e.2, by rw [hat]; exact h1⟩
      · obtain ⟨_, m1, _, h5, h6, h7⟩ := A.he.upTo.own_at ha
        cases h5; rw [hr0] at h6; cases h6
        rcases Nat.lt_or_ge j' 3 with h | h
        · rcases j' with _ | _ | _ | j' <;> rcases m1 with _ | _ | m1 <;> simp [FA4Causal.met] at h7 <;> first | exact h7.1 | omega
        · exact (hb.1 (A.he.before A.hh _ _ hda (A.po hev ha (.inr ⟨rfl, h⟩)))).elim

theorem came_one (h : Came P ts F' t i x) (h' : Came P ts F' t i x') : x = x' := by
  have hl := (A.L t).path.split.2
  rcases h with h | ⟨h, F, h1⟩ <;> rcases h' with h' | ⟨h', F1, h1'⟩
  · rw [h] at h'; cases h'; rfl
  · have := (List.getElem?_eq_some_iff.1 h).1; omega
  · have := (List.getElem?_eq_some_iff.1 h').1; omega
  · rw [h1] at h1'; cases h1'; rfl

theorem rk_halt (h : Halt k q runs G D P ts F' t x i j acc b) : rk k q runs P ts F' G b = 4 * tau k q t.1 (wld runs t) (wp t) x.place + sub acc.op := by
  unfold rk; rw [h.ev]
  have hx : ∃ x, Came P ts F' t i x := ⟨x, h.came⟩
  simp only [placeAt, dite_eq_left hx, A.came_one hx.choose_spec h.came]

include hp hH in
/-- **Who waits no sooner has come as far**: a thread is past an entry whose time is not after the first wait's, or waits there no sooner. -/
theorem reach (hb : G.WaitsAt D b) (hmin : ∀ b', G.WaitsAt D b' → rk k q runs P ts F' G b ≤ rk k q runs P ts F' G b') (hbt : ∃ t : Thread k, t.1 = u.1 ∧ runs t ≠ []) (hy : en ∈ prog k q u.1 (wld runs u) (wp u) (ln u)) (h : 4 * tau k q u.1 (wld runs u) (wp u) en.place ≤ rk k q runs P ts F' G b) :
    (∃ i m r, Seen k q runs P ts F' u i ⟨en, m⟩ r ∧ ∀ e j v, G.ev e = .own u (u, i) j v → D e) ∨ ∃ i j m acc b', Halt k q runs G D P ts F' u ⟨en, m⟩ i j acc b' ∧ rk k q runs P ts F' G b ≤ 4 * tau k q u.1 (wld runs u) (wp u) en.place + sub acc.op := by
  have W := A.play hp hH
  by_cases hall : ∀ e r j v, G.ev e = .own u r j v → D e
  · left
    obtain ⟨t0, ht0, hne⟩ := hbt
    have hx := A.over u t0 ht0 hne hall
    have hF : F' u = [] := by
      have hE := (A.L u).ends
      generalize hQ : Q u = q' at hE
      generalize hF : F' u = f at hE
      have e1 := (A.L u).eq
      rw [hQ] at e1
      have ev {r' : Rec} {i' j' m' : Nat} {y : Ev Loc} (hr' : (runs u)[i']? = some r') (hy : (r'.own[j']?).bind (·[m']?) = some y) : ∃ e : {e // D e}, H.ev e = .own u (u, i') j' y := by
        obtain ⟨e, he⟩ := A.he.own_event (t := u) (i := i') (k := j') (j := m') (x := y) (by simp only [ownAt, hr', Option.bind_some]; exact hy)
        exact ⟨⟨e, hall _ _ _ _ he⟩, (ev_iff hp _).2 he⟩
      cases hE with
      | live hv => obtain ⟨r, y, hv⟩ := hv; exact (hx r y hv).elim
      | over => rfl
      | @untold r0 rs _ hq0 ho' =>
        exfalso
        have hr0 : (runs u)[(P u).length]? = some r0 := by rw [e1]; simp
        refine ho' fun st hst fp v hm hfix a hi => ?_
        obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 hst
        obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 hm
        obtain ⟨e, he⟩ := ev hr0 (j' := k1) (m' := j1) (y := .acc ⟨fp, .read .weak .ret v⟩) (by simp [hk, hj1])
        exact W.V.heard he hfix hi
      | @wrong x r0 rs F'' hx' ho' hbad =>
        exfalso
        have hr0 : (runs u)[(P u).length]? = some r0 := by rw [e1]; simp
        exact A.not_wrong hp hH hQ hF hx' ho' hbad fun hy => ev hr0 hy
    obtain ⟨i, m, r, hs⟩ := W.seen_all hF hy
    exact ⟨i, m, r, hs, fun e j v he => hall _ _ _ _ he⟩
  · push Not at hall
    obtain ⟨e, r, j0, v0, he, hne⟩ := hall
    obtain ⟨b', hb', hpo⟩ := A.hh.held e ⟨_, _, _, _, he⟩ hne
    obtain ⟨t', x', i', j', acc', hs⟩ := A.halt hp hH hb'
    obtain rfl : t' = u := by
      rcases hpo with rfl | hpo
      · have := he.symm.trans hs.ev; cases this; rfl
      · obtain ⟨u1, r1, r2, k1, k2, y1, y2, h1, h2, -⟩ := hpo
        rw [hs.ev] at h1; rw [he] at h2; cases h1; cases h2; rfl
    have hr := hmin b' hb'
    rw [A.rk_halt hs] at hr
    have hs5 := sub_le acc'.op
    have hx' := W.ent hs.came
    rcases x'.toEntry.tri en with hlt | heq | hlt
    · exfalso
      have := tau_lt (W.wp_lt t') hx' hy hlt
      omega
    · right
      obtain rfl : x'.toEntry = en := place_one (W.wp_lt t') hx' hy heq
      exact ⟨i', j', x'.m, acc', b', hs, hr⟩
    · left
      obtain ⟨i2, m2, r2, h1, h2⟩ := W.done_ hs.came hy hlt
      exact ⟨i2, m2, r2, h2, fun e j v he => A.done_before hb' hs.ev he (.inl h1)⟩
end Hang
end Lachesis.FA4Causal

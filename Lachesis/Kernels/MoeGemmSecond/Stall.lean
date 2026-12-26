import Kernels.MoeGemmSecond.Halt
import Proofs.Kit.Warp.Answer

/-! # A run that stops for good: where each thread is -/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

/-- Runs whose execution stops for good at the events `D`, each thread as far on its plan as it is. -/
structure Hang (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) {E : Type} (G : Exec (ids (Thread k) Nat Nat Loc) E) (D : E → Prop) (P Q : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (F' : Thread k → List Entry) (z : Thread k → State) : Prop where
  set : Setup k d
  isRuns : (k.prog d).Runs runs
  he : (k.prog d).Executes runs G
  hh : G.HangAt D
  calm : ∀ e t r k', D e → G.ev e ≠ .own t r k' .fail
  L : ∀ t, Lane k d runs runs t (P t) (Q t) (ts t) (F' t) (z t)
  over : ∀ t, (∀ e r j y, G.ev e = .own t r j y → D e) → ∀ r y, ¬Valid (env k d t) (z t) r y

namespace Hang
variable {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
  (A : Hang k d runs G D P Q ts F' z) {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) (hH : H.Admitted)
  {t u : Thread k} {i i' j j' m : Nat} {x x' y : Entry} {b e : E} {v : Ev Loc} {acc : Access Loc Empty .thread}
include A

theorem po {a b : E} {r r' : Thread k × Nat} {v v' : Ev Loc} (ha : G.ev a = .own t (t, i) j v) (hb : G.ev b = .own t (t, i') j' v') (h : i < i' ∨ i = i' ∧ j < j') : G.po a b := by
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

include hp hH in
/-- What is done is an execution as far as it goes, with every thread on its plan. -/
theorem play : Play k d runs runs H P Q ts F' z := by
  refine ⟨⟨A.set, fun t => ⟨z t, [], (A.L t).run, by simp, .inl rfl⟩, A.isRuns.later, A.isRuns.2.1, A.he.performs (A.he.before A.hh) hp, hH, ?_, .inl fun e t r k' h => A.calm e.1 t r k' e.2 ((ev_iff hp e).1 h)⟩, A.L⟩
  intro e t i k' y hev i' k'' j z hlt ho
  obtain ⟨e', he'⟩ := A.he.own_event ho
  have h1 := (ev_iff hp e).1 hev
  exact ⟨⟨e', A.he.before A.hh _ _ e.2 (A.po (r := (t, i')) (r' := (t, i)) he' h1 hlt)⟩, (ev_iff hp _).2 he'⟩

/-- An event of the last record of a thread's path, or before, whose wait is not over. -/
structure Halt (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) {E : Type} (G : Exec (ids (Thread k) Nat Nat Loc) E) (D : E → Prop) (P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (F' : Thread k → List Entry) (t : Thread k) (x : Entry) (i j : Nat) (acc : Access Loc Empty .thread) (b : E) : Prop where
  waits : G.WaitsAt D b
  came : Play.Came k d runs P ts F' t i x
  ev : G.ev b = .own t (t, i) j (.acc acc)
  blocks : acc.op.blocks = true
  what : (∃ (r : Rec) (m : Nat), Seen k d runs P ts t i x r ∧ (r.own[j]?).bind (·[m]?) = some (Ev.acc acc) ∧ Acc t.1 (wp t) (ln t) x.m x.act j acc) ∨
    x.act.site.isSome ∧ j = x.act.at_ + 1 ∧ (∃ s v, acc = ⟨[.meet t.1 (wp t) full x.m], .read s (.wait (.reached 32)) v⟩)
  come : x.act.site.isSome → x.act.at_ < j → ∃ (a : E) (s : Strength (Rd × Wr)) (v : Val), D a ∧ G.ev a = .own t (t, i) x.act.at_ (.acc ⟨[.meet t.1 (wp t) full x.m], .rmw s .rendezvousArrive none v⟩)

theorem done_before {b : E} (hb : G.WaitsAt D b) (hev : G.ev b = .own t (t, i) j v) {e : E} {v' : Ev Loc} (he : G.ev e = .own t (t, i') j' v') (h : i' < i ∨ i' = i ∧ j' < j) : D e :=
  hb.2.2 e (A.po (r := (t, i')) (r' := (t, i)) he hev h)

theorem in_runs {r : Rec} (h : (P t)[i]? = some r) : (runs t)[i]? = some r := by
  rw [(A.L t).eq, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]

omit A in
theorem _root_.Lachesis.MoeGemmSecond.Did.comes {k : KLaunch} {d : KDecoded} {c w l m : Nat} {a : Act} {r : Rec} (h : Did k d c w l m a r) (hs : a.site.isSome) : ∃ s v, (r.own[a.at_]?).bind (·[1]?) = some (Ev.acc ⟨[.meet c w full m], .rmw s .rendezvousArrive none v⟩) := by
  cases h <;> first | (cases hs; done) | exact ⟨_, _, rfl⟩

include hp hH in
/-- **A thread that waits is at an entry of its plan.** -/
theorem halt (hb : G.WaitsAt D b) : ∃ t x i j acc, Halt k d runs G D P ts F' t x i j acc b := by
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
  have hE := (A.L t).ends
  have T := truth W.V W.L
  have e1 := (A.L t).eq
  by_cases hlt : i < (P t).length
  · have hPi : (P t)[i]? = some r := by
      have : (P t)[i]? = some (P t)[i] := List.getElem?_eq_getElem hlt
      rw [A.in_runs this] at hr; rw [this]; exact hr
    rcases W.on_path hPi with ⟨-, hq⟩ | ⟨x, hs⟩
    · exfalso
      obtain ⟨-, h | ⟨y, h, hq⟩⟩ := hq
      · simp [h] at hj
      · rw [h] at hj; rcases j with _ | j <;> rcases m with _ | m <;> simp at hj
        subst hj
        obtain ⟨fp, op⟩ := acc
        unfold QuietEv at hq; split at hq
        · rename_i heq; cases heq; cases hbl
        · rename_i heq; cases heq
        · exact hq
    · refine ⟨t, x, i, j, acc, hb, .inl ⟨r, hs⟩, hev, hbl, .inl ⟨r, m, hs, hj, hs.is.acc hj⟩, fun hsite hat => ?_⟩
      obtain ⟨s, v, hv⟩ := Did.comes hs.is hsite
      obtain ⟨e, h1, -⟩ := ev hr hv (.inr ⟨rfl, hat⟩)
      exact ⟨e.1, s, v, e.2, h1⟩
  -- past the path
  have hq : (Q t)[i - (P t).length]? = some r := by rw [e1, List.getElem?_append_right (by omega)] at hr; exact hr
  generalize hQ : Q t = q at hE hq
  generalize hF : F' t = f at hE
  rw [hQ] at e1
  cases hE with
  | live | over | doomed => simp at hq
  | @untold r0 rs _ hq0 ho' =>
    exfalso
    have hr0 : (runs t)[(P t).length]? = some r0 := by rw [e1]; simp
    by_cases h : i = (P t).length
    · subst h
      simp at hq; subst hq
      obtain ⟨-, h | ⟨y, h, hq⟩⟩ := hq0
      · simp [h] at hj
      · rw [h] at hj; rcases j with _ | j <;> rcases m with _ | m <;> simp at hj
        subst hj
        obtain ⟨fp, op⟩ := acc
        unfold QuietEv at hq; split at hq
        · rename_i heq; cases heq; cases hbl
        · rename_i heq; cases heq
        · exact hq
    · refine ho' fun st hst fp v hm hfix a hi => ?_
      obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 hst
      obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 hm
      obtain ⟨e, -, he⟩ := ev hr0 (j' := k1) (m' := j1) (y := .acc ⟨fp, .read .weak .ret v⟩) (by simp [hk, hj1]) (.inl (by omega))
      exact W.V.heard he hfix hi
  | @wrong x r0 rs F'' hx ho' hbad =>
    have hr0 : (runs t)[(P t).length]? = some r0 := by rw [e1]; simp
    have hT := T _ t x r0 rs F'' hQ hF ho' rfl
    have hw {i1 j2 : Nat} {sem : Strength Rd} {v : Val} (hlt : (P t).length < i ∨ (P t).length = i ∧ i1 < j) (h : (r0.own[i1]?).bind (·[j2]?) = some (.acc ⟨[.meet t.1 (wp t) full x.m], .read sem (.wait (.reached 32)) v⟩)) : False := by
      obtain ⟨e, -, he⟩ := ev hr0 h hlt
      exact hT (.inr ⟨e, i1, sem, v, he⟩)
    obtain ⟨-, hs, hc⟩ := hx.parts ho'
    have hi : i = (P t).length := by
      by_contra hi
      rcases hc with hb' | ⟨i1, j2, sem, v, h⟩
      · obtain ⟨st, h1, h2⟩ := StepOut.fails_iff.1 (hbad hb')
        obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 h1
        obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 h2
        obtain ⟨e, he, -⟩ := ev hr0 (j' := k1) (m' := j1) (y := .fail) (by simp [hk, hj1]) (.inl (by omega))
        exact A.calm e.1 _ _ _ e.2 he
      · exact hw (.inl (by omega)) h
    subst hi
    simp at hq; subst hq
    have came : Play.Came k d runs P ts F' t (P t).length x := .inr ⟨rfl, F'', hF⟩
    cases hx with
    | plain h => rw [h] at hs; cases hs
    | bad => rcases j with _ | j <;> rcases m with _ | m <;> simp at hj
    | tcldBad => rcases j with _ | _ | j <;> rcases m with _ | m <;> simp at hj
    | met hs' ha hn =>
      have h1 : j = 1 := by
        rcases j with _ | _ | j
        · rcases m with _ | _ | m <;> simp [met] at hj; subst hj; cases hbl
        · rfl
        · exact (hw (i1 := 1) (j2 := 0) (.inr ⟨rfl, by omega⟩) rfl).elim
      subst h1
      have hat : x.act.at_ = 0 := by unfold Act.at_; split <;> first | rfl | exact (hn _ _ ‹_›).elim
      rcases m with _ | m <;> simp [met] at hj
      refine ⟨t, x, _, 1, acc, hb, came, hev, hbl, .inr ⟨hs, by rw [hat], _, _, hj.symm⟩, fun _ _ => ?_⟩
      obtain ⟨e, h1, -⟩ := ev hr0 (j' := 0) (m' := 1) rfl (.inr ⟨rfl, by decide⟩)
      exact ⟨e.1, _, _, e.2, by rw [hat]; exact h1⟩
    | tcld he0 hv =>
      have h1 : j = 2 := by
        rcases j with _ | _ | _ | j
        · rcases m with _ | m <;> simp at hj
        · rcases m with _ | _ | m <;> simp [met] at hj; subst hj; cases hbl
        · rfl
        · exact (hw (i1 := 2) (j2 := 0) (.inr ⟨rfl, by omega⟩) rfl).elim
      subst h1
      have hat : x.act.at_ = 1 := by rw [he0]; rfl
      rcases m with _ | m <;> simp [met] at hj
      refine ⟨t, x, _, 2, acc, hb, came, hev, hbl, .inr ⟨hs, by rw [hat], _, _, hj.symm⟩, fun _ _ => ?_⟩
      obtain ⟨e, h1, -⟩ := ev hr0 (j' := 1) (m' := 1) rfl (.inr ⟨rfl, by decide⟩)
      exact ⟨e.1, _, _, e.2, by rw [hat]; exact h1⟩
end Hang
end Lachesis.MoeGemmSecond

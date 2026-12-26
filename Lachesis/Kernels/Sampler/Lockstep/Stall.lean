import Kernels.Sampler.Lockstep.Follow
import Proofs.Kit.Warp.Idle

/-!
# One hypothetical standstill

The complete event map and the admitted restriction use the same
names. A pending record forces all earlier events of its thread to be
present. Events at *later* positions are not assumed to be absent.
-/
namespace Lachesis.Lockstep
open Flow

variable {Th Cta Clu L : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]

structure Stall (P : Prog Th Cta Clu L Nat) where
  runs : Th → List (StepOut L)
  E : Type
  X : Exec (ids Th Cta Clu L) E
  D : E → Prop
  H : Exec (ids Th Cta Clu L) {e // D e}
  name : E → Name Th L
  run : P.Runs runs
  tape : ∀ t, Tape (P.env t) (runs t)
  events : P.Executes runs X
  index : Index P runs X name
  total : Total P runs name
  stuck : X.HangAt D
  clean : ∀ e t r k, D e → X.ev e ≠ .own t r k .fail
  restricted : X.RestrictsTo D H
  admitted : H.Admitted
  denied : ∀ b, X.WaitsAt D b → X.Blocked D H b
  stopped : ∀ t, (∀ e, X.thOf e = some t → D e) →
    (∀ r z, ¬Valid (P.env t) ((tape t).st (runs t).length) r z) ∨ ∃ t' i, P.Cancels runs t' i (P.clu (P.cta t))

namespace Stall

variable {P : Prog Th Cta Clu L Nat} (c : Stall P) {t : Th} {i j k : Nat}

theorem of_hangs (hang : P.Hangs) : Nonempty (Stall P) := by
  obtain ⟨rs,⟨top,scheduled⟩,E,X,D,_,hx,hh,clean,done⟩ := hang
  replace hh := hh.whole
  obtain ⟨H,hp,ha,denied⟩ := hh.2.2.2.2
  obtain ⟨name,index,total⟩ := Index.full hx
  choose s run endAt using done
  choose tape he using fun t => Flow.of_run (run t)
  refine ⟨⟨rs,E,X,D,H,name,⟨fun t => ⟨_,run t⟩,top,scheduled⟩,tape,hx,index,total,hh,clean,hp,ha,fun b w => denied b w trivial,?_⟩⟩
  intro t all
  rw [he t]
  refine (endAt t all).imp_right ?_
  rintro ⟨e,u,q,r,_,ev,yes⟩
  obtain ⟨n,l,_,_,atQ⟩ := Prog.own_name index.atName ev
  exact ⟨u,n,r,l,atQ,yes⟩

abbrev label (e : {e // c.D e}) := c.name e.1

def Waiting (t : Th) (i : Nat) :=
  ∃ b k j, c.X.WaitsAt c.D b ∧ c.name b = .own t i k j

omit [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Clu] [Inhabited L] in
theorem record (p : c.Waiting t i) : i < (c.runs t).length := by
  obtain ⟨b,_,_,_,pos⟩ := p
  by_contra! late
  have read := c.index.atName b
  simp [pos, Prog.evAt, ownAt, List.getElem?_eq_none late] at read

theorem waiting {b} (blocked : c.X.WaitsAt c.D b) (who : c.X.thOf b = some t) :
    ∃ i, c.Waiting t i := by
  obtain ⟨a,r,k,v,ev⟩ := blocked.thread
  simp only [Exec.thOf,ev,Option.some.injEq] at who
  subst a
  obtain ⟨_,_,_,pos,_⟩ := Prog.own_name c.index.atName ev
  exact ⟨_,b,_,_,blocked,pos⟩

theorem exists_wait : ∃ t i, c.Waiting t i := by
  obtain ⟨e,main,no⟩ := c.stuck.2.2.2.1
  obtain ⟨b,p,_⟩ := c.stuck.held e main no
  obtain ⟨t,_,_,_,ev⟩ := p.thread
  exact ⟨t,c.waiting p (by rw [Exec.thOf,ev])⟩

end Stall
end Lachesis.Lockstep


/-! # A kernel whose CTAs win does not hang -/
namespace Lachesis.Lockstep
open Front Exec Phased

variable {ℓ : KLaunch} {d : KDecoded} (plain : Plain d)

section
variable (S : Stall (ℓ.prog d))

/-- The event a thread pauses at, by its place in the record. -/
theorem pause_at {t : Thread ℓ} {i k j : Nat} {b : S.E} (pause : S.X.WaitsAt S.D b) (pos : S.name b = .own t i k j) :
    ∃ y, ownAt S.runs t i k j = some y ∧ S.X.ev b = .own t (t, i) k y := by
  obtain ⟨_, _, _, _, ev⟩ := pause.thread
  obtain ⟨_, _, _, at_, occ⟩ := Prog.own_name S.index.atName ev
  cases at_.symm.trans pos
  exact ⟨_, occ, Prog.ev_own S.index.atName at_ occ⟩

/-- Every earlier event of a thread that waits is done. -/
theorem before_wait {t : Thread ℓ} {i j k l : Nat} {x : Ev Loc} (wait : S.Waiting t i) (lt : j < i) (old : ownAt S.runs t j k l = some x) :
    ∃ e, S.label e = .own t j k l := by
  obtain ⟨b, _, _, pause, pos⟩ := wait
  obtain ⟨a, ha⟩ := S.total (.own t j k l) (by simp [Prog.evAt, old])
  obtain ⟨_, _, ev⟩ := pause_at S pause pos
  exact ⟨⟨a, pause.2.2 _ (S.index.part.events.order (Prog.ev_own S.index.atName ha old) ev (.inl lt))⟩, ha⟩

/-- What a thread waits at. -/
theorem waiting_at (plain : Plain d) {t : Thread ℓ} {i : Nat} (h : S.Waiting t i) : ∃ b k a r, S.X.WaitsAt S.D b ∧
    S.name b = .own t i k 0 ∧ (S.runs t)[i]? = some r ∧ r.own[k]? = some [.acc a] ∧ a.op.blocks = true ∧
      S.X.ev b = .own t (t, i) k (.acc a) := by
  obtain ⟨b, k, j, pause, pos⟩ := h
  obtain ⟨y, hy, ev⟩ := pause_at S pause pos
  have hb := pause.2.1
  rw [Exec.blocks, Exec.acc?, ev] at hb
  obtain ⟨r, hr, hx⟩ := Option.bind_eq_some_iff.mp hy
  cases y <;> simp at hb
  rename_i a
  have hb : a.op.blocks = true := by obtain ⟨_, op⟩ := a; cases op <;> first | cases hb | simpa [Op.mapR, Op.blocks] using hb
  obtain ⟨h1, rfl, -⟩ := waits (shape (c := t.1) (t := t.2) plain ((S.tape t).step hr)) hx hb
  exact ⟨b, k, a, r, pause, pos, hr, h1, hb, ev⟩

open Classical in
/-- Where a thread stops: where it waits, or its end. -/
noncomputable def stop (t : Thread ℓ) : Nat := if h : ∃ i, S.Waiting t i then h.choose else (S.runs t).length

theorem stop_waits {t : Thread ℓ} (h : ∃ i, S.Waiting t i) : S.Waiting t (stop S t) := by
  unfold stop; rw [dite_eq_left h]; exact h.choose_spec

theorem stop_ends {t : Thread ℓ} (plain : Plain d) (h : ¬∃ i, S.Waiting t i) : stop S t = (S.runs t).length ∧
    (∀ e, S.X.thOf e = some t → S.D e) ∧ (∀ r z, ¬Valid (ℓ.env d t.1 t.2) ((S.tape t).st (S.runs t).length) r z) := by
  have all := S.stuck.done_if_no_wait (t := t) fun _ b who => h (S.waiting b who)
  refine ⟨by unfold stop; rw [dite_eq_right h], all, (S.stopped t all).resolve_right ?_⟩
  rintro ⟨u, i, r, j, h, -⟩
  obtain ⟨r', hr, hx⟩ := Option.bind_eq_some_iff.mp h
  cases shape (c := u.1) (t := u.2) plain ((S.tape u).step hr) with
  | data hd => simp at hx; cases hd _ (List.mem_of_getElem? hx)
  | _ => rcases j with _ | _ | j <;> simp [StepOut.fail, meetRec, barRec] at hx

/-- **The events done at a stall are a view.** -/
noncomputable def stallView (plain : Plain d) : View ℓ d where
  rs := S.runs
  E := {e // S.D e}
  G := S.H
  name := S.label
  index := ⟨.stall S.events S.stuck S.restricted, fun _ _ he => Subtype.ext (S.index.inj he), fun x => by
    rw [S.index.atName, ← S.restricted.1 x, Event.mapE_mapE]; rfl⟩
  admitted := S.admitted
  met := S.run.2.1
  later := S.run.later
  covered := Warp.covered_restrict S.events (S.events.before S.stuck) S.restricted
  run t := (S.tape t).track
  front := stop S
  inside t := by
    by_cases h : ∃ i, S.Waiting t i
    · exact (S.record (stop_waits S h)).le
    · exact (stop_ends S plain h).1.le
  kept {t i k j x} lt hx := by
    by_cases h : ∃ i, S.Waiting t i
    · exact before_wait S (stop_waits S h) lt hx
    · obtain ⟨b, hb⟩ := S.total (.own t i k j) (by simp [Prog.evAt, hx])
      have ev := Prog.ev_own S.index.atName hb hx
      exact ⟨⟨b, (stop_ends S plain h).2.1 b (by rw [Exec.thOf, ev])⟩, hb⟩
  halt t lt := by
    have h : ∃ i, S.Waiting t i := by
      by_contra h; rw [(stop_ends S plain h).1] at lt; exact lt.false
    obtain ⟨b, k, a, r, pause, pos, hr, one, hb, ev⟩ := waiting_at S plain (stop_waits S h)
    refine ⟨k, 0, a, by simp [ownAt, hr, one], hb, ?_⟩
    rintro ⟨e, he⟩
    have := S.index.stage (S.restricted.own_iff.mp he) hr one
    exact pause.1 (S.index.inj (this.trans pos.symm) ▸ e.2)
  clean := .inr fun t i r lt hr => by
    rw [← Bool.not_eq_true, StepOut.fails_iff]
    rintro ⟨st, hs, fail⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp fail
    have occ : ownAt S.runs t i k j = some Ev.fail := by simp [ownAt, hr, hk, hj]
    obtain ⟨e, he⟩ := S.total (.own t i k j) (by simp [Prog.evAt, occ])
    have ev := Prog.ev_own S.index.atName he occ
    apply S.clean e t (t, i) k _ ev
    by_cases h : ∃ i, S.Waiting t i
    · obtain ⟨b, hb⟩ := before_wait S (stop_waits S h) lt occ
      have eq : b.val = e := S.index.inj (hb.trans he.symm)
      exact eq ▸ b.property
    exact (stop_ends S plain h).2.1 e (by rw [Exec.thOf, ev])

/-- **A wait at the CTA's barrier answers** where every thread's arrival of its phase is done. -/
theorem bar_answers (plain : Plain d) {c : Fin ℓ.nctas} {u : Fin ℓ.nthreads} {b : S.E} {n : Nat} {q : Thread ℓ × Nat} {k : Nat} {w : Val}
    (hb : S.X.ev b = .own (c, u) q k (.acc ⟨[.bar c 0], .read (.strong .acquire .cta) (.wait (.past n)) w⟩))
    (all : ∀ w : Fin ℓ.nthreads, ∃ a : {e // S.D e}, S.H.Arrives (.bar c 0) 0 (View.count ℓ) (View.heavy ℓ d (c, w)) (c, w) a ∧
      (stallView S plain).turn a = n) : S.X.AnswersLast S.H b := by
  classical
  have word := ((stallView S plain).rounds plain).word (c, u)
  have cta : ∀ t : Thread ℓ, S.H.cta t = t.1 := (stallView S plain).cta
  change S.H.BarWord (.bar (S.H.cta (c, u)) 0) (S.H.cta (c, u)) 0 _ _ (stallView S plain).turn at word
  rw [cta] at word
  obtain ⟨AH, hAH⟩ := word.finset
  obtain ⟨x1, h1⟩ := (stallView S plain).index.part.initial (.bar c 0)
  have h1 : S.H.ev x1 = .init (.bar c 0) _ := h1
  obtain ⟨wl, w1, w2, w3⟩ := last_write (G := S.H) (A := AH) (l := .bar c 0) S.admitted
    (fun x hx hl => (word.writes hx hl).imp_right fun ⟨t, ht⟩ => (hAH x).2 ⟨t, ht⟩)
    (fun x hx => let ⟨_, ht⟩ := (hAH x).1 hx; ⟨(BarWord.arr_ev ht).2.1, (BarWord.arr_ev ht).2.2.1⟩)
    (w0 := x1) ⟨_, _, h1⟩ (by simp [Exec.In, Exec.fp, h1])
  obtain ⟨sl, hsl, -⟩ := word.wv_bar S.admitted w1 w2
  have last := word.last S.admitted (p := n) (fun ⟨c', w⟩ hc => by
    obtain rfl : c' = c := Fin.ext (by rw [cta] at hc; exact hc)
    exact all w) (t0 := (c, u)) (cta _) w1 w2 w3
  rw [hsl] at last
  have hbl : S.X.In b (.bar c 0) := by simp [Exec.In, Exec.fp, hb, Ev.fp]
  refine ⟨.bar sl, rfl, ⟨wl, _, hbl, w1, w2, w3⟩, fun w' l' hbl' h1 h2 h3 => ?_, ?_⟩
  · obtain rfl : l' = .bar c 0 := by simpa [Exec.In, Exec.fp, hb, Ev.fp] using hbl'
    by_cases he : w' = wl
    · rw [he, hsl]
    rcases S.admitted.wf.co_total w' wl h1 w1 ⟨_, h2, w2⟩ he with h | h
    · exact (h3 wl w1 w2 h).elim
    · exact (w3 w' h1 h2 h).elim
  · simp [Exec.acc?, hb, Op.withVal, Op.answers, Cond.eval, Val.phase] at last ⊢
    exact last

/-- **Nobody waits for good in a CTA that wins.** -/
theorem stall_live (plain : Plain d) (whole : ℓ.nthreads % 32 = 0) {c : Fin ℓ.nctas} {Q : Cfg ℓ.nthreads → Prop} {N : Nat}
    {C : Cfg ℓ.nthreads} (W : Wins d c Q N C) {cnt base : Fin ℓ.nthreads → Nat} {n : Nat}
    (A : (stallView S plain).Along c C cnt base n) (here : ∀ u, cnt u ≤ stop S (c, u)) : ∀ u, ¬∃ i, S.Waiting (c, u) i := by
  classical
  induction W generalizing cnt base n with
  | @done N C ex q =>
    intro u h
    have := A.finished (ex u)
    change stop S (c, u) ≤ _ at this
    obtain ⟨b, k, a, r, pause, pos, hr, one, hb, ev⟩ := waiting_at S plain (stop_waits S h)
    have eq : cnt u = stop S (c, u) := le_antisymm (here u) this
    have step := (S.tape (c, u)).step (i := cnt u) (r := r) (by rw [eq]; exact hr)
    rw [show (S.tape (c, u)).st (cnt u) = C.st u from A.here u (here u)] at step
    exact View.not_exited step (ex u)
  | @tick N C p can win ih =>
    set v := stallView S plain with hv
    -- a thread at the line has done its record's events, or waits at one having done those of the stages before
    have came {w} (hw : (C.st w).pc = p) : ∃ r, (S.runs (c, w))[cnt w]? = some r ∧
        Valid (ℓ.env d c w) (C.st w) r (v.st (c, w) (cnt w + 1)) ∧ ∃ m, (∀ (k j : Nat) x, k < m → (r.own[k]?).bind (·[j]?) = some x →
          ∃ e : {e // S.D e}, S.H.ev e = .own (c, w) ((c, w), cnt w) k x) ∧
        (cnt w < stop S (c, w) ∧ r.fails = false ∧ 2 < m ∨ ∃ b a, S.X.WaitsAt S.D b ∧ r.own[m]? = some [.acc a] ∧
          a.op.blocks = true ∧ S.X.ev b = .own (c, w) ((c, w), cnt w) m (.acc a)) := by
      rcases (here w).lt_or_eq with lw | eq
      · obtain ⟨r, hr, hv, -, hf, -⟩ := A.fit plain whole can hw lw
        exact ⟨r, hr, hv, r.own.length + 3, fun k j x _ hx => (v.event (t := (c, w)) hr hx lw).imp fun _ => And.right, .inl ⟨lw, hf, by omega⟩⟩
      by_cases wait : ∃ i, S.Waiting (c, w) i
      swap
      · obtain ⟨h1, -, h2⟩ := stop_ends S plain wait
        obtain ⟨r, z, h, -⟩ := can.step w hw
        have := A.here w (here w)
        rw [eq, h1] at this
        change (S.tape (c, w)).st _ = _ at this
        rw [this] at h2
        exact (h2 r z h).elim
      obtain ⟨b, k, a, r, pause, pos, hr, one, hb, ev⟩ := waiting_at S plain (stop_waits S wait)
      rw [← eq] at hr ev
      refine ⟨r, hr, A.took (can.ready hw) (here w) hr, k, fun k' j x lt hx => ?_, .inr ⟨b, a, pause, one, hb, ev⟩⟩
      have hown : ownAt S.runs (c, w) (cnt w) k' j = some x := by rw [ownAt, hr]; exact hx
      obtain ⟨e, he⟩ := S.total (.own (c, w) (cnt w) k' j) (by simp [Prog.evAt, hown])
      have ee := Prog.ev_own S.index.atName he hown
      exact ⟨⟨e, pause.2.2 e (S.index.part.events.order ee ev (.inr ⟨rfl, lt⟩))⟩, S.restricted.own ee⟩
    have live : ∀ u, (C.st u).pc = p → cnt u < stop S (c, u) := by
      intro u hu
      by_contra no
      obtain ⟨r, hr, hvu, k, -, ⟨lt, -⟩ | ⟨b, a, pause, one, hb, ev⟩⟩ := came hu
      · exact no lt
      have sh := shape plain hvu
      have at0 : (r.own[k]?).bind (·[0]?) = some (.acc a) := by simp [one]
      obtain ⟨g, i, hc, hm⟩ : ∃ g i, d.body[p]? = some (g, i) ∧ i.mask.isSome := by
        obtain ⟨-, -, _, ⟨o, ins, h⟩, -⟩ := waits sh at0 hb
        obtain ⟨-, h, -⟩ := Meets.counted hvu h
        rw [hu] at h; exact h
      obtain ⟨rfl, warp⟩ := can.warp g i hc hm
      have named {w r z μ o ins} (hw : (C.st w).pc = p) (hv : Valid (ℓ.env d c w) (C.st w) r z)
          (h : Meets r ((ℓ.env d c w).meet μ (C.st w).meets) o ins) : μ = full := by
        obtain ⟨_, _, _, _, all, -⟩ := meeting plain hv (by rw [hw]; exact hc) hm (can.mask _ _ hc hm _ hw)
        exact (Loc.meet.inj (all _ _ _ h).1).2.2.1
      -- every lane at the line has arrived at its warp's word
      have early {w} (hw : (C.st w).pc = p) : Warp.Early S.X S.D (c, w) (.meet c (w.val / 32) full (C.st w).meets) := by
        obtain ⟨r', -, hv', m, done, h⟩ := came hw
        obtain ⟨x, hx, lt⟩ : ∃ x, (r'.own[0]?).bind (·[1]?) = some (.acc ⟨[(ℓ.env d c w).meet full (C.st w).meets], .rmw .weak .rendezvousArrive none x⟩) ∧
            0 < m := by
          rcases h with ⟨-, hf, lt⟩ | ⟨b', a', -, one', hb', -⟩
          · obtain ⟨_, _, -, -, -, -, good⟩ := meeting plain hv' (by rw [hw]; exact hc) hm (can.mask _ _ hc hm _ hw)
            obtain ⟨⟨y, wait⟩, -⟩ := good (.inr hf)
            obtain ⟨-, -, μ, ⟨_, _, mt⟩, ⟨x, hx⟩, -⟩ := waits (shape plain hv') wait rfl
            obtain rfl := named hw hv' mt
            exact ⟨x, hx, by omega⟩
          · obtain ⟨-, -, μ, ⟨_, _, mt⟩, ⟨x, hx⟩, hk⟩ := waits (shape plain hv') (k := m) (j := 0) (by simp [one']) hb'
            obtain rfl := named hw hv' mt
            exact ⟨x, hx, by omega⟩
        obtain ⟨e, he⟩ := done 0 1 _ lt hx
        exact ⟨e.1, _, 0, _, _, e.2, by decide, S.restricted.own_iff.mp he⟩
      -- so nobody at the line waits for its warp
      have no1 {w} (hw : (C.st w).pc = p) {b' : S.E} {x : Val} {q}
          (pause' : S.X.WaitsAt S.D b') (ev' : S.X.ev b' = .own (c, w) q 1 (.acc ⟨[(ℓ.env d c w).meet full (C.st w).meets],
            .read .weak (.wait (.reached ((ℓ.env d c w).peers full))) x⟩)) : False := by
        refine (Warp.answer (t := (c, w)) (.unpaired plain.single) S.run S.events S.stuck S.restricted S.admitted ev' ?_ (.inl rfl)).not_blocked
          (S.denied b' pause')
        rintro ⟨c', y⟩ hc' hy _
        obtain rfl : c' = c := hc'
        have := early (warp w y hy.symm hw)
        rwa [A.level y w hy, show y.val / 32 = w.val / 32 from hy] at this
      obtain ⟨-, -, μ, ⟨_, _, mt⟩, -, hk⟩ := waits sh at0 hb
      obtain rfl := named hu hvu mt
      rcases hk with ⟨rfl, x, rfl⟩ | ⟨rfl, ins, u0, w0, x, y, rfl, rfl⟩
      · exact no1 hu pause ev
      have bar : BarAt d p := by
        obtain ⟨_, _, _, _, _, -, g', h⟩ := View.Shape.of_bar sh rfl
        have h : d.body[(C.st u).pc]? = _ := h
        rw [hu, hc] at h; cases h; exact hc
      have all := can.bar bar
      have turn (w) : rnd (S.runs (c, w)) (cnt w) = n := A.flat (A.entered (here u)) w _ (A.le w) le_rfl
        ((here w).trans (Nat.le_succ _))
      have arr (w) : ∃ ins u0 w0 x y, (S.runs (c, w))[cnt w]? = some (barRec (ℓ.env d c w) (C.st w).meets (C.st w).pc ins u0 w0 x y) ∧
          ∃ a : {e // S.D e}, S.H.ev a = .own (c, w) ((c, w), cnt w) 2 (.acc ⟨[.bar c 0],
            .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (View.count ℓ) (View.heavy ℓ d (c, w))) none x⟩) := by
        obtain ⟨r', hr', hv', m, done, ⟨-, hf, lt⟩ | ⟨b', a', pause', one', hb', ev'⟩⟩ := came (all w)
        · obtain ⟨_, _, _, _, _, rfl, -⟩ := View.Shape.of_bar (shape plain hv') (bar_line hv' (by rw [all w]; exact bar) hf)
          exact ⟨_, _, _, _, _, hr', done 2 0 _ lt rfl⟩
        obtain ⟨-, -, μ, ⟨_, _, mt⟩, -, hk⟩ := waits (shape plain hv') (k := m) (j := 0) (by simp [one']) hb'
        obtain rfl := named (all w) hv' mt
        rcases hk with ⟨rfl, x', rfl⟩ | ⟨rfl, _, _, _, _, _, rfl, rfl⟩
        · exact (no1 (all w) pause' ev').elim
        exact ⟨_, _, _, _, _, hr', done 2 0 _ (by decide) rfl⟩
      obtain ⟨_, _, _, x', _, hr', a, ea⟩ := arr u
      obtain rfl : x' = x := by have := hr'.symm.trans hr; simp [barRec] at this; exact this.2.2.1
      have word := (v.rounds plain).word (c, u)
      have hrv : v.G.rv a = x' := by
        have ea : v.G.ev a = _ := ea
        simp [Exec.rv, Exec.acc?, ea, Op.mapR]
      have phase := word.phase v.admitted (t := (c, u)) (a := a) ⟨_, _, _, by rw [v.cta]; exact ea⟩
      rw [hrv, v.turn_own ea] at phase
      change _ = rnd (S.runs (c, u)) (cnt u) at phase
      rw [turn] at phase
      rw [phase] at ev
      refine (bar_answers S plain ev fun w => ?_).not_blocked (S.denied b pause)
      obtain ⟨_, _, _, _, _, -, a, ea⟩ := arr w
      refine ⟨a, ⟨_, _, _, ea⟩, ?_⟩
      have : v.turn a = _ := v.turn_own ea
      rw [this]; exact turn w
    have here' : ∀ u, View.next C p cnt u ≤ stop S (c, u) := fun u => by
      unfold View.next; split
      · exact live u ‹_›
      · exact here u
    intro u
    by_cases hb : BarAt d p
    · obtain ⟨C', r, T, A'⟩ := A.cross plain whole can hb ⟨u, live u (can.bar hb u)⟩
      exact ih C' r T A' here' u
    · obtain ⟨C', r, T, A'⟩ := A.pass plain whole can hb
      exact ih C' r T A' here' u
end

end Lachesis.Lockstep

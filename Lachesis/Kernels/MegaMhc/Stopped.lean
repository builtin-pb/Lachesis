import Kernels.MegaMhc.Stored
import Kernels.MegaMhc.Words
import Kernels.MegaMhc.Mute
import Proofs.Kit.Warp.Idle
import Proofs.Kit.One
import Proofs.Kit.Ends
import Proofs.Kit.Cut

/-! # Where a stream has stopped for good

What is done in a stall is a run (`stopped_of`). Take the first launch with something undone: all launches before it have ended, no later one has begun, since each waits for this one to end; so nothing keeps back its threads, and each has left or stands at a wait whose condition fails on the last values of its word (`Run.Halts`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000

namespace Run
variable {S : Launches}

/-- `w` is the last write of place `l`. -/
def LastW (X : Run S) (w : X.E) (l : Loc) : Prop := X.H.Writes w ∧ X.H.In w l ∧ ∀ w', X.H.Writes w' → X.H.In w' l → ¬X.H.co w w'

/-- **Thread `u` halts at its record `i`, at the wait `a` of stage `j`**: all before is done, nothing from there on, and the wait's condition fails on the last values of its bytes. -/
structure Halts (X : Run S) (u : Threads S) (i j : Nat) (a : Access Loc Empty .thread) : Prop where
  lt : i < (X.all u).length
  here : X.Here u i
  at_ : ∃ m, ownAt X.all u i j m = some (.acc a)
  blocks : a.op.blocks = true
  before : ∀ {j' m : Nat} {z : Ev Loc}, j' < j → ownAt X.all u i j' m = some z → ∃ e, X.H.ev e = .own u (u, i) j' z
  last : ∀ {e : X.E} {i' j' : Nat} {y : Ev Loc}, X.H.ev e = .own u (u, i') j' y → i' < i ∨ i' = i ∧ j' ≤ j
  absent : ∀ {rc : Rec}, (X.all u)[i]? = some rc → rc.own[j]? = some [.acc a] → ∀ {e : X.E} {y : Ev Loc}, X.H.ev e ≠ .own u (u, i) j y
  fails : ∃ v, X.H.Returns (fun w l => l ∈ a.fp.map (sid S).byte ∧ X.LastW w l) (a.fp.map (sid S).byte) v ∧ (a.op.withVal v).answers = false

/-- Thread `u` has left by its exit. -/
def Left (X : Run S) (u : Threads S) : Prop := ∃ e n q, X.H.ev e = .own u (u, n) q .exit

/-- No line of the run failed. -/
def Fine (X : Run S) : Prop := ∀ {e : X.E} {t : Threads S} {r j}, X.H.ev e ≠ .own t r j .fail

/-- **The launch has stopped here for good**, with no launch before it unfinished. -/
structure Stops (X : Run S) (κ : Fin S.launches.length) : Prop where
  fine : X.Fine
  earlier : ∀ u : Threads S, u.1.val < κ.val → X.Left u
  stands : ∀ u : Threads S, u.1 = κ → X.Left u ∨ ∃ i j a, X.Halts u i j a
  some_ : ∃ u : Threads S, u.1 = κ ∧ ∃ i j a, X.Halts u i j a
  last_ : ∀ l, ∃ w, X.LastW w l

/-! ## The text -/

/-- Whether a line is no cancel, no launch of a dependent, and no exit under a guard. -/
def plainLine : Line → Bool
  | (g, .exit) => g.isNone
  | (_, .tryCancel ..) | (_, .launchDependents) => false
  | _ => true
private theorem lines_plain : ((List.range 4188).all fun p => plainLine (line p)) = true := by decide +kernel
private theorem plain_of : ∀ {l : Line}, plainLine l = true → (∀ a b c, l.2 ≠ .tryCancel a b c) ∧ l.2 ≠ .launchDependents ∧ (l.2 = .exit → l.1 = none) := by
  rintro ⟨g, i⟩ h
  refine ⟨fun a b c e => ?_, fun e => ?_, fun e => ?_⟩ <;> (dsimp only at e; subst e)
  · cases h
  · cases h
  · exact Option.isNone_iff_eq_none.1 h
theorem plain_code (h : Hosted S) (t : Threads S) {l : Line} (hl : l ∈ (S.prog.env t).code) : (∀ a b c, l.2 ≠ .tryCancel a b c) ∧ l.2 ≠ .launchDependents ∧ (l.2 = .exit → l.1 = none) := by
  have hc := (h.setup t.1).code (t := t.2)
  change (S.prog.env t).code = _ at hc
  rw [hc] at hl
  obtain ⟨p, hp, hl⟩ := List.mem_map.1 hl
  have h1 := List.all_eq_true.1 lines_plain p (List.mem_range.2 (by have := List.mem_range.1 hp; unfold tlen at this; split at this <;> omega))
  rw [hl] at h1
  exact plain_of h1

theorem no_cancel (h : Hosted S) (t : Threads S) : (S.prog.env t).NoCancel := fun g a mb cm hm => (plain_code h t hm).1 a mb cm rfl
theorem exit_free (h : Hosted S) (t : Threads S) : ∀ g, (g, Instr.exit) ∈ (S.prog.env t).code → g = none := fun g hm => (plain_code h t hm).2.2 rfl

/-- No thread lets a later launch start before it ends. -/
theorem no_calls (h : Hosted S) {t : Threads S} {s s' : State} {r : Rec} (hn : Next (S.prog.env t) s r s') : r.Mute := by
  have key : ∀ {s r s'}, Valid (S.prog.env t) s r s' → r.Mute := by
    intro s r s' hv
    unfold Valid at hv
    split at hv
    swap
    · exact hv.elim
    rename_i g i hc
    obtain ⟨told, pick, hv⟩ := hv
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨b, -, hv⟩ := hv
    cases b with
    | true => exact step_mute (plain_code h t (List.mem_of_getElem? hc)).2.1 (by simpa using hv)
    | false => cases hv; simp [StepOut.Mute]
  rcases hn with hv | hv
  · exact key hv
  · cases hv with
    | error => simp [StepOut.Mute, StepOut.fail]
    | unset _ _ _ does _ => exact (key does).fail

/-- Whether a line of a text of `n` lines, at `pc`, goes on inside it, or exits. -/
def goesOn (n pc : Nat) : Line → Bool := fun (g, i) =>
  (g.isNone && (match i with | .exit | .trap | .bra _ => true | _ => false) || Nat.blt (pc + 1) n) && match i with
    | .bra t => Nat.blt t n
    | .brx .. | .cpFenceProxy .. => false
    | _ => true
private theorem goes_lines : ((List.range tlen).all fun p => goesOn tlen p (line p)) = true ∧ ((List.range (tlen + 2)).all fun p => goesOn (tlen + 2) p (line p)) = true := by decide +kernel

/-- **A text is left by an exit alone**, or by a line that fails. -/
theorem goes_on {e : Env Nat Loc} (h : ∀ p l, e.code[p]? = some l → goesOn e.code.length p l = true) {s z : State} {r : Rec} (hv : Valid e s r z) :
    z.pc < e.code.length ∨ Ev.exit ∈ r.own.flatten ∨ r.fails = true := by
  by_cases hf : r.fails = true
  · exact .inr (.inr hf)
  obtain ⟨g, i, line, facts⟩ := _root_.Lachesis.Warp.stepFacts hv
  have here := h _ _ line
  simp only [goesOn, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at here
  obtain ⟨next, own⟩ := here
  unfold Valid at hv
  rw [line] at hv
  rcases post_of_step hv with ⟨on_, told, pick, hs⟩ | ⟨off, -, rfl⟩
  swap
  · refine .inl (next.resolve_left fun h => ?_)
    obtain rfl := Option.isNone_iff_eq_none.mp h.1
    cases off
  have pc := facts.pc (Bool.eq_false_iff.mpr hf)
  unfold _root_.Lachesis.Warp.nextPc at pc
  rw [on_] at pc
  cases i <;> first
    | exact .inl (Option.some.inj pc ▸ next.resolve_left (by simp))
    | exact .inl (Option.some.inj pc ▸ (by simpa using own))
    | (cases hs; exact .inr (.inl (by simp)))
    | (cases hs; done)
    | (cases own; done)

theorem goes_code (h : Hosted S) (t : Threads S) : (∀ p l, (S.prog.env t).code[p]? = some l → goesOn (S.prog.env t).code.length p l = true) ∧ (S.prog.env t).start.pc < (S.prog.env t).code.length := by
  have hs := h.setup t.1
  have hl := hs.length (t := t.2)
  have hc := hs.code (t := t.2)
  have he := hs.entry (t := t.2)
  refine ⟨fun p l hp => ?_, by change (env ⟨S, t.1⟩ t.2).start.pc < (env ⟨S, t.1⟩ t.2).code.length; rw [he, hl]; split <;> decide⟩
  change (env ⟨S, t.1⟩ t.2).code[p]? = _ at hp
  change goesOn (env ⟨S, t.1⟩ t.2).code.length p l = true
  rw [hl]
  rw [hc, List.getElem?_map, Option.map_eq_some_iff] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hq
  rw [List.length_range] at h1
  rw [List.getElem_range]
  split at h1 <;> rename_i h0
  · rw [ite_eq_left h0]; exact List.all_eq_true.1 goes_lines.1 _ (List.mem_range.2 h1)
  · rw [ite_eq_right h0]; exact List.all_eq_true.1 goes_lines.2 _ (List.mem_range.2 h1)

/-- Whoever is at the end of its text, no line having failed, has come there by an exit. -/
theorem exit_in {e : Env Nat Loc} (h : ∀ p l, e.code[p]? = some l → goesOn e.code.length p l = true) : ∀ {rs : List Rec} {s z : State}, s.pc < e.code.length → Lachesis.Run e s rs z → (∀ r ∈ rs, r.fails = false) → Exited e z → ∃ r ∈ rs, Ev.exit ∈ r.own.flatten
  | [], s, z, hs, hr, _, hx => by obtain rfl : z = s := hr; exact absurd hs (not_lt.2 (List.getElem?_eq_none_iff.1 hx))
  | r :: rs, s, z, hs, ⟨u, h1, h2⟩, hf, hx => by
    rcases goes_on h h1 with h3 | h3 | h3
    · obtain ⟨q, h4, h5⟩ := exit_in h h3 h2 (fun q hq => hf q (.tail _ hq)) hx
      exact ⟨q, .tail _ h4, h5⟩
    · exact ⟨r, .head _, h3⟩
    · rw [hf r (.head _)] at h3; cases h3

theorem run_issues {env : Env Nat Loc} {z : State} : ∀ {rs : List Rec} {s : State}, Lachesis.Run env s rs z → Issues env s rs z
  | [], _, h => h
  | _ :: _, _, ⟨u, h1, h2⟩ => ⟨u, .inl h1, run_issues h2⟩

/-- **A thread whose events are all done, and who can do no more, has exited.** -/
theorem exits {X : Run S} {t : Threads S} {s : State} (hr : Lachesis.Run (S.prog.env t) (S.prog.env t).start (X.all t) s) (all : X.Here t (X.all t).length) (fine : X.Fine) (hx : Exited (S.prog.env t) s) : X.Left t := by
  have there {r : Rec} (hm : r ∈ X.all t) {y : Ev Loc} (hy : y ∈ r.own.flatten) : ∃ e n q, X.H.ev e = .own t (t, n) q y := by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨st, hs, hy⟩ := List.mem_flatten.1 hy
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hs
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨e, he⟩ := all n (List.getElem?_eq_some_iff.1 hn).1 q j y (by simp [ownAt, hn, hq, hj])
    exact ⟨e, n, q, he⟩
  obtain ⟨r, hm, hy⟩ := exit_in (goes_code X.hosted t).1 (goes_code X.hosted t).2 hr (fun r hm => by
    by_contra hf
    have : Ev.fail ∈ r.own.flatten := by
      simp only [Bool.not_eq_false, StepOut.fails, List.any_eq_true] at hf
      obtain ⟨st, h3, x, h5, h6⟩ := hf
      refine List.mem_flatten.2 ⟨st, h3, ?_⟩
      cases x <;> first | exact h5 | cases h6
    obtain ⟨e, n, q, he⟩ := there hm this
    exact fine he) hx
  exact there hm hy

theorem launch (X : Run S) (t : Threads S) : X.H.launchOf t = t.1.val := by
  obtain ⟨_, -, -, -, -, h0, h, -⟩ := X.he
  unfold launchOf; rw [h0, h]; rfl

/-- Past its exit a thread has nothing. -/
theorem all_there {X : Run S} {e : X.E} {t : Threads S} {n k} (he : X.H.ev e = .own t (t, n) k .exit) :
    (X.all t).length = n + 1 ∧ k = 0 ∧ (X.all t)[n]? = some ⟨[[.exit]], []⟩ := by
  obtain ⟨rec, j, hr, hx⟩ := X.own_pos he
  obtain ⟨st, hs, hj⟩ := Option.bind_eq_some_iff.1 hx
  obtain ⟨z, hz⟩ := X.issues t
  obtain ⟨a, b, -, h2, h3⟩ := issues_at hz hr
  have hl : (X.all t).length = n + 1 := by
    have := Exited.no_more (h2.exits (List.mem_of_getElem? hs) (List.mem_of_getElem? hj)) h3
    have h1 := (List.getElem?_eq_some_iff.1 hr).1
    have := congrArg List.length this
    simp at this; omega
  obtain rfl := h2.exit_alone (no_cancel X.hosted t) (exit_free X.hosted t) (List.mem_of_getElem? hs) (List.mem_of_getElem? hj)
  refine ⟨hl, ?_, hr⟩
  rcases k with _ | k
  · rfl
  · simp at hs

/-- What the stream's order makes of a launch: every one before it is waited for, or let run beside it, and none after it is. -/
theorem _root_.Lachesis.MegaMhc.Hosted.before (h : Hosted S) (j : Fin S.launches.length) :
    (∀ i < j.val, i ∈ S.host.prereqs j.val ∨ i ∈ S.host.inFlight j.val) ∧ (∀ i ∈ S.host.prereqs j.val, i < j.val) ∧ ∀ i ∈ S.host.inFlight j.val, i < j.val := by
  have e : S.launches[j.val]? = some S.launches[j] := List.getElem?_eq_getElem j.isLt
  have e1 : S.host.prereqs j.val = S.launches[j].prereqs := by change ((S.launches[j.val]?).elim [] (·.prereqs)) = _; rw [e]; rfl
  have e2 : S.host.inFlight j.val = S.launches[j].inFlight := by change ((S.launches[j.val]?).elim [] (·.inFlight)) = _; rw [e]; rfl
  rw [e1, e2]
  obtain ⟨ds, -, -, h3⟩ := (h.setup j).all
  have hb := h3.2.2 _ _ e
  exact ⟨(h.setup j).call.choose_spec.stream, fun i hi => (hb.1 i hi).1, fun i hi => (hb.2 i hi).1⟩

end Run

/-- **Where a stream that hangs has stopped.** No line can be what stops a thread (`go`: it has a step). -/
theorem stopped_of {S : Launches} (h : Hosted S)
    (go : ∀ X : Run S, X.Fine → ∀ u z, Lachesis.Run (S.prog.env u) (S.prog.env u).start (X.all u) z → X.Here u (X.all u).length → Exited (S.prog.env u) z ∨ ∃ r y, Valid (S.prog.env u) z r y)
    (hh : S.prog.Hangs) : ∃ (X : Run S) (κ : _), X.Stops κ := by
  classical
  obtain ⟨runs, hsched, E, G, D, R, he, hang, hnf, hend⟩ := hh
  have tr : ∀ a b e, G.po a b → G.po b e → G.po a e := fun a b e => he.upTo.po_trans
  have bef := fun a e => hang.before tr a e
  obtain ⟨hinit, hhold, hunit, ⟨e0, he0, hne0⟩, H, hp, hH, hbl⟩ := id hang
  choose z hz hzend using hend
  have rec_ : ∀ {a e : E} {t : Threads S} {i i' k' k'' : Nat} {x y : Ev Loc}, G.ev a = .own t (t, i') k'' x → G.ev e = .own t (t, i) k' y → i' < i ∨ i' = i ∧ k'' < k' → G.po a e := fun ha hb hlt => by
    obtain ⟨_, _, _, _, hro, _⟩ := he
    exact Prog.po_own hro ha hb hlt
  let X : Run S := {
    all := runs, E := {e // D e}, H, hosted := h, issues := fun t => ⟨z t, Run.run_issues (hz t)⟩, met := hsched.1
    he := he.performs bef hp
    ha := hH
    back := fun {e t i k' y} hy {i' k'' j x} hlt hx => by
      obtain ⟨a, ha⟩ := he.own_event hx
      have hy' := hp.own_iff.1 hy
      exact ⟨⟨a, bef a e.1 e.2 (rec_ ha hy' hlt)⟩, hp.own ha⟩
    units := fun {e t n j y} hy {r u j' b0 x} h1 h2 h3 => by
      obtain ⟨e', i, b, g1, g2, name', g3⟩ := he.unit_event h1 h2 h3
      have hy' := hp.own_iff.1 hy
      have hi : D i := by
        by_contra hn
        obtain ⟨c, hc⟩ := he.issuer (fun t => ⟨_, hz t⟩) e' i (by simp [Exec.issueOf, g1])
        have : ∃ c, x = .issue c := by
          unfold Exec.asyncOp at hc; rw [g2] at hc; cases x <;> simp at hc ⊢
        obtain ⟨c, rfl⟩ := this
        have on : ∀ {b'}, G.po b' i → G.po b' e.1 := fun hbi => by
          obtain ⟨t1, r1, r1', k1, k1', x1, y1, q1, q2, q3⟩ := id hbi
          rw [g2] at q2; cases q2
          refine ⟨_, _, _, _, _, _, _, q1, hy', ?_⟩
          rcases q3 with q3 | ⟨_, q3⟩
          · exact .inl q3
          · omega
        have hr := hhold.1.1 e.1 ⟨_, _, _, _, hy'⟩ e.2
        rcases hang.held_or i ⟨_, _, _, _, g2⟩ hn with ⟨b', hb, rfl | hbi⟩ | ⟨u, hu, h⟩
        · obtain ⟨_, hbl', _⟩ := hb
          simp [Exec.blocks, Exec.acc?, g2] at hbl'
        · exact (hhold.2 e.1 ⟨_, _, _, _, hy'⟩).2 (.inl ⟨hr, b', hb, .inr (on hbi)⟩) e.2
        · obtain rfl : t = u := by simpa [Exec.thOf, g2] using hu
          refine (hhold.2 e.1 ⟨_, _, _, _, hy'⟩).2 (.inr ⟨t, by simp [Exec.thOf, hy'], h.imp_left fun ⟨hr, w, v, hw, hv, hwa⟩ => ⟨hr, w, v, hw, hv, .inr (on (hwa.resolve_left ?_))⟩⟩) e.2
          rintro rfl
          obtain ⟨_, -, ⟨⟨_, _, _, hs⟩, -⟩ | ⟨⟨_, _, _, hs⟩, -⟩⟩ := hw <;> rw [g2] at hs <;> cases hs
      have he' : D e' := hunit e' i hi (by simp [Exec.issueOf, g1])
      have g4 := hp.1 ⟨e', he'⟩
      rw [g1] at g4
      cases hv : H.ev ⟨e', he'⟩ with
      | init l v => rw [hv] at g4; cases g4
      | own t r k e => rw [hv] at g4; cases g4
      | unit i2 b2 =>
        rw [hv] at g4
        simp only [Event.mapE, Event.unit.injEq] at g4
        obtain ⟨rfl, rfl⟩ := g4
        refine ⟨⟨e', he'⟩, i2, b2, hv, hp.own g2, fun q => name' q.1, ?_⟩
        rw [← g3]; simp only [Op.mapR_mapR]; rfl
    whole := .inr fun {e t r k'} hy => hnf e.1 t r k' e.2 (hp.own_iff.1 hy)
    inits := fun l => by
      obtain ⟨e, h⟩ := inits_of he l
      exact ⟨⟨e, hinit e ⟨l, _, h⟩⟩, hp.init h⟩ }
  have fine : X.Fine := fun {e t r j} hy => hnf e.1 t r j e.2 (hp.own_iff.1 hy)
  have nc : ∀ {e : E} {t : Threads S} {q k r}, G.ev e ≠ .own t q k (.issue (.tryCancel r)) := fun {e t q k r} hy => by
    obtain ⟨name, _, _, hn, _⟩ := id he
    obtain ⟨n, m, rfl, -, hm⟩ := Prog.own_name hn hy
    simp only [ownAt, Option.bind_eq_some_iff] at hm
    obtain ⟨rc, h1, st, h2, h3⟩ := hm
    obtain ⟨_, _, -, h4, -⟩ := issues_at (Run.run_issues (hz t)) h1
    exact (h4.noCancel (Run.no_cancel h t)) st (List.mem_of_getElem? h2) r (List.mem_of_getElem? h3)
  have lau : ∀ t : Threads S, G.launchOf t = t.1.val := fun t => by
    have h1 := X.launch t
    unfold Exec.launchOf at h1 ⊢
    rwa [show X.H.clu = G.clu from hp.2.2.2.1, show X.H.cta = G.cta from hp.2.2.1] at h1
  -- who has nothing undone has exited, and who has exited has nothing undone
  let Und : Threads S → Prop := fun t => ∃ e, G.IsThread e ∧ G.thOf e = some t ∧ ¬D e
  have before_ : ∀ {t : Threads S}, (∀ e, G.IsThread e → G.thOf e = some t → D e) → X.Here t (X.all t).length := fun {t} h i _ k' j z hz' => by
    obtain ⟨a, ha⟩ := he.own_event hz'
    exact ⟨⟨a, h a ⟨_, _, _, _, ha⟩ (by simp [Exec.thOf, ha])⟩, hp.own ha⟩
  have units_ : ∀ {t : Threads S}, (∀ e, G.IsThread e → G.thOf e = some t → D e) → ∀ e, G.thOf e = some t → D e := fun {t} h e ht => by
    cases h' : G.ev e with
    | init => simp [Exec.thOf, h'] at ht
    | own u r k x => exact h e ⟨_, _, _, _, h'⟩ ht
    | unit i y =>
      cases hi : G.ev i <;> simp [Exec.thOf, h', hi] at ht
      subst ht
      exact hunit e i (h i ⟨_, _, _, _, hi⟩ (by simp [Exec.thOf, hi])) (by simp [Exec.issueOf, h'])
  have ex_of : ∀ {t : Threads S}, ¬Und t → X.Left t := fun {t} hu => by
    have all : ∀ e, G.IsThread e → G.thOf e = some t → D e := fun e h1 h2 => by
      by_contra h3; exact hu ⟨e, h1, h2, h3⟩
    have no : ∀ r y, ¬Valid (S.prog.env t) (z t) r y := (hzend t (units_ all)).resolve_right fun ⟨e, t', q, r, _, h, _⟩ => nc h
    exact Run.exits (hz t) (before_ all) fine ((go X fine t (z t) (hz t) (before_ all)).resolve_right fun ⟨r, y, h⟩ => no r y h)
  have und_not : ∀ {t : Threads S}, X.Left t → ¬Und t := fun {t} ⟨x, n, q, hx⟩ ⟨e, h1, h2, h3⟩ => by
    obtain ⟨u, r, k, y, h4⟩ := h1
    obtain rfl : u = t := by simpa [Exec.thOf, h4] using h2
    obtain ⟨hl, -, -⟩ := Run.all_there hx
    have hx' := hp.own_iff.1 hx
    obtain ⟨name, inj, _, hn, _⟩ := id he
    obtain ⟨m, j, rfl, h5, h6⟩ := Prog.own_name hn h4
    obtain ⟨m', j', h7, h8, h9⟩ := Prog.own_name hn hx'
    obtain rfl : n = m' := by simpa using h7
    have hm : m < (runs u).length := by simp only [ownAt, Option.bind_eq_some_iff] at h6; obtain ⟨_, h, -⟩ := h6; exact (List.getElem?_eq_some_iff.1 h).1
    have hl : (runs u).length = n + 1 := hl
    rcases Nat.lt_or_ge m n with lt | ge
    · exact h3 (bef e x.1 x.2 (rec_ h4 hx' (.inl lt)))
    obtain rfl : m = n := by omega
    have : k = q ∧ j = j' := by
      simp only [ownAt, Option.bind_eq_some_iff] at h6 h9
      obtain ⟨rc, a1, st, a2, a3⟩ := h6
      obtain ⟨rc', b1, st', b2, b3⟩ := h9
      rw [a1] at b1; cases b1
      obtain ⟨_, _, -, a4, -⟩ := issues_at (Run.run_issues (hz u)) a1
      obtain rfl := a4.exit_alone (Run.no_cancel h u) (Run.exit_free h u) (List.mem_of_getElem? b2) (List.mem_of_getElem? b3)
      rcases k with _ | k <;> simp at a2
      rcases q with _ | q <;> simp at b2
      subst a2 b2
      rcases j with _ | j <;> simp at a3
      rcases j' with _ | j' <;> simp at b3
      exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := this
    exact h3 (inj (h5.trans h8.symm) ▸ x.2)
  have ended : ∀ {t : Threads S}, X.Left t → G.Ended D t := fun {t} ⟨x, n, q, hx⟩ => ⟨x.1, x.2, .inl ⟨_, _, hp.own_iff.1 hx⟩⟩
  have ex_ended : ∀ {t : Threads S}, G.Ended D t → X.Left t := fun {t} h => by
    obtain ⟨x, hd, ⟨r, q, hx⟩ | ⟨t', q, k, r, hx, -⟩⟩ := h
    · obtain ⟨name, _, _, hn, _⟩ := id he
      obtain ⟨n, m, rfl, -, -⟩ := Prog.own_name hn hx
      exact ⟨⟨x, hd⟩, n, q, hp.own hx⟩
    · exact (nc hx).elim
  have cases_ : ∀ t : Threads S, X.Left t ∨ Und t := fun t => (em (Und t)).symm.imp_left ex_of
  -- the first launch in which something is undone
  have hex : ∃ n, ∃ t : Threads S, t.1.val = n ∧ Und t := by
    obtain ⟨t, r, k, x, h⟩ := id he0
    exact ⟨_, t, rfl, e0, he0, by simp [Exec.thOf, h], hne0⟩
  obtain ⟨t0, ht0, hu0⟩ := Nat.find_spec hex
  have hmin : ∀ {t : Threads S}, t.1.val < t0.1.val → X.Left t := fun {t} h => (cases_ t).resolve_right fun hu => Nat.find_min hex (ht0 ▸ h) ⟨t, rfl, hu⟩
  -- no later one has begun, and those before it have ended: nothing keeps back its threads
  have free : ∀ {t : Threads S}, t.1 = t0.1 → ∀ e, G.IsThread e → G.thOf e = some t → ¬D e → ¬G.KeptBack D R e := fun {t} ht e h1 h2 h3 ⟨t1, h4, h5⟩ => by
    obtain rfl : t = t1 := Option.some.inj (h2.symm.trans h4)
    have pre : ∀ {t' : Threads S}, G.Prereq t' t → X.Left t' := fun {t'} hq => by
      have hq : G.launchOf t' ∈ S.host.prereqs (G.launchOf t) := hq
      rw [lau, lau] at hq
      exact hmin (ht ▸ (h.before t.1).2.1 _ hq)
    have fly : ∀ {t' : Threads S}, G.InFlight t' t → X.Left t' := fun {t'} hq => by
      have hq : G.launchOf t' ∈ S.host.inFlight (G.launchOf t) := hq
      rw [lau, lau] at hq
      exact hmin (ht ▸ (h.before t.1).2.2 _ hq)
    rcases h5 with ⟨-, w, t', ⟨t2, h6, h7⟩, h8, h9⟩ | ⟨h6, ⟨t', h7, h8⟩ | ⟨t', h7, h8, h9, h10⟩⟩
    · obtain rfl : t = t2 := by
        rcases h9 with rfl | ⟨u, _, _, _, _, _, _, a1, a2, -⟩
        · exact Option.some.inj (h2.symm.trans h6)
        · simp only [Exec.thOf, a1, a2, Option.some.injEq] at h6 h2
          exact h2.symm.trans h6
      exact h8 (ended (h7.elim (fun h => pre h.2) fun h => fly h.2))
    · exact h8 (ended (h7.elim pre fly))
    · have h9 : t'.1.val ≠ t.1.val := by rwa [lau, lau] at h9
      rcases Nat.lt_or_gt_of_ne h9 with lt | gt
      · exact h8 (ended (hmin (ht ▸ lt)))
      · refine und_not (t := t) ?_ ⟨e, h1, h2, h3⟩
        rcases (h.before t'.1).1 _ gt with hq | hq
        · exact ex_ended ((hhold.1.2 t t' h7).1 (by change G.launchOf t ∈ S.host.prereqs (G.launchOf t'); rw [lau, lau]; exact hq))
        · rcases (hhold.1.2 t t' h7).2 (by change G.launchOf t ∈ S.host.inFlight (G.launchOf t'); rw [lau, lau]; exact hq) with ⟨g, gd, ⟨u, r, k, hg⟩, hc⟩ | hq
          · obtain ⟨name, _, _, hn, _⟩ := id he
            obtain ⟨n, m, rfl, -, hm⟩ := Prog.own_name hn hg
            obtain ⟨rc, a1, hm⟩ := Option.bind_eq_some_iff.1 hm
            obtain ⟨st, a2, a3⟩ := Option.bind_eq_some_iff.1 hm
            obtain ⟨_, _, -, a4, -⟩ := issues_at (Run.run_issues (hz u)) a1
            exact absurd (Run.no_calls h a4 st (List.mem_of_getElem? a2) _ (List.mem_of_getElem? a3)) (by simp)
          · exact ex_ended hq.1
  have key : ∀ b (t : Threads S), t.1 = t0.1 → G.WaitsAt D b → G.thOf b = some t → ∃ i j a, X.Halts t i j a := fun b t ht hb hbt => by
    obtain ⟨hnD, hblk, hprev⟩ := id hb
    obtain ⟨t', r, q, x, hx⟩ := blocks_thread hblk
    obtain rfl : t' = t := by simpa [Exec.thOf, hx] using hbt
    have hR : R (G.cluOf b) := (((hhold.2 b ⟨_, _, _, _, hx⟩).1 hnD).resolve_right (free ht b ⟨_, _, _, _, hx⟩ hbt hnD)).1
    obtain ⟨name, _, hcov, hn, _⟩ := id he
    obtain ⟨i, m, rfl, -, hm⟩ := Prog.own_name hn hx
    obtain ⟨a, rfl⟩ : ∃ a, x = .acc a := by
      cases x <;> first | exact ⟨_, rfl⟩ | (exfalso; simp [Exec.blocks, Exec.acc?, hx] at hblk; done)
    have hlt : i < (runs t').length := by
      simp only [ownAt, Option.bind_eq_some_iff] at hm
      obtain ⟨_, h1, -⟩ := hm; exact (List.getElem?_eq_some_iff.1 h1).1
    have there : ∀ {i' j' m : Nat} {z' : Ev Loc}, i' < i ∨ i' = i ∧ j' < q → ownAt runs t' i' j' m = some z' → ∃ e, X.H.ev e = .own t' (t', i') j' z' := fun hl hz' => by
      obtain ⟨e, he'⟩ := he.own_event hz'
      exact ⟨⟨e, hprev e (rec_ he' hx hl)⟩, hp.own he'⟩
    have hb' := hbl b hb hR
    refine ⟨i, q, a, hlt, fun i' hi' j' m z' hz' => there (.inl hi') hz', ⟨m, hm⟩, by simpa [Exec.blocks, Exec.acc?, hx] using hblk, fun hl hz' => there (.inr ⟨rfl, hl⟩) hz', fun {e i' j' y} hy => ?_, fun {rc} hrc hs {e y} hy => ?_, ?_⟩
    · by_contra hcon
      have hy' := hp.own_iff.1 hy
      exact (hhold.2 e.1 ⟨_, _, _, _, hy'⟩).2 (.inl ⟨hhold.1.1 e.1 ⟨_, _, _, _, hy'⟩ e.2, b, hb, .inr (rec_ hx hy' (by omega))⟩) e.2
    · have hy' := hp.own_iff.1 hy
      refine hnD ?_
      have : e.1 = b := by
        obtain ⟨n', m', e1, e2, e3⟩ := Prog.own_name hn hy'
        cases e1
        obtain ⟨n', m2, e1, e4, e5⟩ := Prog.own_name hn hx
        cases e1
        have one : ∀ {m z'}, ownAt runs t' i q m = some z' → m = 0 := fun {m z'} h' => by
          simp only [ownAt, show (runs t')[i]? = some rc from hrc, Option.bind_some, hs] at h'
          cases m with
          | zero => rfl
          | succ m => simp at h'
        obtain rfl := one e3; obtain rfl := one e5
        exact ‹Function.Injective name› (e2.trans e4.symm)
      exact this ▸ e.2
    · obtain ⟨-, v, h1, h2⟩ := hb'
      have hf : G.fp b = a.fp.map (sid S).byte := Exec.fp_own hx
      refine ⟨v, ?_, by
        obtain ⟨fp, op⟩ := a
        simp only [Exec.acc?, hx, Option.map_some, Option.some.injEq] at h2
        cases op with
        | rmw _ _ w _ => cases w with
          | none => exact h2
          | some w => cases w <;> exact h2
        | read _ u _ => cases u <;> exact h2
        | _ => exact h2⟩
      have : (fun w l => G.In b l ∧ H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w') = fun w l => l ∈ a.fp.map (sid S).byte ∧ X.LastW w l := by
        funext w l; rw [show G.In b l = (l ∈ G.fp b) from rfl, hf]; rfl
      rw [← this, ← hf]; exact h1
  have done_ : ∀ {t : Threads S}, t.1 = t0.1 → X.Left t ∨ ∃ b, G.WaitsAt D b ∧ G.thOf b = some t := fun {t} ht => by
    refine (cases_ t).imp_right fun ⟨e, h1, h2, h3⟩ => ?_
    obtain ⟨b, hb, hbe⟩ := (hang.held_or e h1 h3).resolve_right (free ht e h1 h2 h3)
    refine ⟨b, hb, ?_⟩
    rcases hbe with rfl | ⟨u', _, _, _, _, _, _, a1, a2, -⟩
    · exact h2
    · simpa [Exec.thOf, a1, a2] using h2
  refine ⟨X, t0.1, fine, fun u hu => hmin hu, fun u hu => (done_ hu).imp_right fun ⟨b, hb, hbt⟩ => key b u hu hb hbt, ?_, fun l => ?_⟩
  · obtain ⟨b, hb, hbt⟩ := (done_ (t := t0) rfl).resolve_left fun h => und_not h hu0
    exact ⟨t0, rfl, key b t0 rfl hb hbt⟩
  · obtain ⟨e, h1⟩ := X.inits l
    let fin := X.he.finite_noninitial
    exact last_write X.ha (A := fin.toFinset.filter fun w => X.H.Writes w ∧ X.H.In w l)
      (fun w h4 h5 => by
        by_cases h6 : X.H.IsInit w
        · exact .inl h6
        · exact .inr (Finset.mem_filter.2 ⟨fin.mem_toFinset.2 h6, h4, h5⟩))
      (fun a h4 => (Finset.mem_filter.1 h4).2) (w0 := e) ⟨l, _, h1⟩ (show l ∈ X.H.fp e by unfold Exec.fp; rw [h1]; exact List.mem_singleton_self l)

end Lachesis.MegaMhc

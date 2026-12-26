import Kernels.MegaMoeEightGpus.Hits
import Kernels.MegaMoeEightGpus.Order
import Kernels.MegaMoeEightGpus.WriterEvents
import Proofs.Kit.Warp.Idle
import Proofs.Kit.Realizable
import Proofs.Kit.Sym
import Proofs.Kit.Cut

/-! # Where a run has stopped for good

A program hangs if some run of it stops with a thread not ended (`Prog.Hangs`). What is done there is a run. Take the first call in which a thread has something undone: all launches before it have ended, its writers wait for nothing, so they have ended too, and no launch keeps back any thread of its eight kernels. Each of these is a world, `World.Stopped`: each thread has left, or halts at a wait whose condition fails on the last values of its word. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- `w` is the last write of place `l`. -/
def LastW (W : World k C) (w : W.E) (l : Loc) : Prop := W.H.Writes w ∧ W.H.In w l ∧ ∀ w', W.H.Writes w' → W.H.In w' l → ¬W.H.co w w'

/-- **Thread `t` halts at its record `i`, at the wait `a` of stage `j`**: all before is done, nothing from there on, and the wait's condition fails on the last values of its bytes. -/
structure Halts (W : World k C) (t : Thread k) (i j : Nat) (a : Access Loc Empty .thread) : Prop where
  lt : i < (W.runs t).length
  past : W.Past t i
  at_ : ∃ m, ownAt W.X.all t i j m = some (.acc a)
  blocks : a.op.blocks = true
  before : ∀ {j' m : Nat} {z : Ev Loc}, j' < j → ownAt W.X.all t i j' m = some z → ∃ e, W.H.ev e = .own t (t, i) j' z
  last : ∀ {e : W.E} {i' j' : Nat} {y : Ev Loc}, W.H.ev e = .own t (t, i') j' y → i' < i ∨ i' = i ∧ j' ≤ j
  absent : ∀ {rc : Rec}, (W.runs t)[i]? = some rc → rc.own[j]? = some [.acc a] → ∀ {e : W.E} {y : Ev Loc}, W.H.ev e ≠ .own t (t, i) j y
  fails : ∃ v, W.H.Returns (fun w l => l ∈ a.fp.map k.byte ∧ W.LastW w l) (a.fp.map k.byte) v ∧ (a.op.withVal v).answers = false

/-- The thread stands at record `i` of the text's end. -/
def Left (W : World k C) (t : Thread k) : Prop := W.Past t (W.runs t).length ∧ W.pc t (W.runs t).length = (env k t).code.length

/-- **The launch has stopped here for good.** -/
structure Stopped (W : World k C) : Prop where
  stands : ∀ t : Thread k, W.Left t ∨ ∃ i j a, W.Halts t i j a
  /-- Every place has a last write. -/
  last_ : ∀ l, ∃ w, W.LastW w l
  fine : ∀ {e : W.E} {t : k.Th} {r : k.Th × Nat} {j : Nat}, W.H.ev e ≠ .own t r j .fail
end World

/-! ## The texts leave by an exit -/
theorem run_issues {env : Env Nat Loc} {z : State} : ∀ {rs : List Rec} {s : State}, Lachesis.Run env s rs z → Issues env s rs z
  | [], _, h => h
  | _ :: _, _, ⟨u, h1, h2⟩ => ⟨u, .inl h1, run_issues h2⟩

/-- Whether a line of a text of `n` lines, at `pc`, goes on inside it, or exits. -/
def goesOn (n pc : Nat) : Line → Bool := fun (g, i) =>
  (g.isNone && (i matches .exit | .trap | .bra _) || Nat.blt (pc + 1) n) && match i with
    | .bra t => Nat.blt t n
    | .brx .. | .cpFenceProxy .. => false
    | _ => true
theorem goes_lines : ((List.range 6503).all fun p => goesOn 6503 p (line p)) = true ∧ ((List.range 6505).all fun p => goesOn 6505 p (line p)) = true ∧ ((List.range 16).all fun p => goesOn 16 p (wline p)) = true ∧
    ((List.range 18).all fun p => goesOn 18 p ((((List.range 16).map wline ++ [(none, .asyncWait .start), (none, .bra 0)] : List Line)).getD p (none, .exit))) = true := by decide +kernel

/-- **A text is left by an exit alone**, or by a line that fails. -/
theorem goes_on {e : Env Reg Loc} (h : ∀ p l, e.code[p]? = some l → goesOn e.code.length p l = true) {s z : State} {r : Rec} (hv : Valid e s r z) :
    z.pc < e.code.length ∨ Ev.exit ∈ r.own.flatten ∨ r.fails = true := by
  by_cases hf : r.fails = true
  · exact .inr (.inr hf)
  obtain ⟨g, i, line, facts⟩ := _root_.Lachesis.Warp.stepFacts hv
  have here := h _ _ line
  simp only [goesOn, Bool.and_eq_true, Bool.or_eq_true, blt_dec, decide_eq_true_eq] at here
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
    | exact .inl (Option.some.inj pc ▸ (by simpa [blt_dec] using own))
    | (cases hs; exact .inr (.inl (by simp)))
    | (cases hs; done)
    | (cases own; done)

/-- Whoever has exited, no line having failed, has done so by an exit. -/
theorem exit_in {e : Env Reg Loc} (h : ∀ p l, e.code[p]? = some l → goesOn e.code.length p l = true) : ∀ {rs : List Rec} {s z : State}, s.pc < e.code.length → Lachesis.Run e s rs z → (∀ r ∈ rs, r.fails = false) → Exited e z → ∃ r ∈ rs, Ev.exit ∈ r.own.flatten
  | [], s, z, hs, hr, _, hx => by obtain rfl : z = s := hr; exact absurd hs (not_lt.2 (List.getElem?_eq_none_iff.1 hx))
  | r :: rs, s, z, hs, ⟨u, h1, h2⟩, hf, hx => by
    rcases goes_on h h1 with h3 | h3 | h3
    · obtain ⟨q, h4, h5⟩ := exit_in h h3 h2 (fun q hq => hf q (.tail _ hq)) hx
      exact ⟨q, .tail _ h4, h5⟩
    · exact ⟨r, .head _, h3⟩
    · rw [hf r (.head _)] at h3; cases h3

namespace Run
variable {S : Launches} {X : Run S C}

/-- Each line of a thread's text goes on in it, or exits. -/
theorem goes_code (X : Run S C) (t : Threads S) : (∀ p l, (S.prog.env t).code[p]? = some l → goesOn (S.prog.env t).code.length p l = true) ∧ (S.prog.env t).entry < (S.prog.env t).code.length := by
  obtain ⟨ds, -, ha, hd⟩ := X.hosted
  obtain ⟨w, d, rfl, hD⟩ := Decoded.all hd
  obtain ⟨κ, c, u⟩ := t
  have hc : (S.prog.env ⟨κ, c, u⟩).code = S.launches[κ].d.body ∧ (S.prog.env ⟨κ, c, u⟩).entry = 0 ∨ (S.prog.env ⟨κ, c, u⟩).code = S.launches[κ].d.body ++ [(none, .asyncWait .start), (none, .bra 0)] ∧ (S.prog.env ⟨κ, c, u⟩).entry = S.launches[κ].d.body.length := by
    show (if S.launches[κ].prereqs.isEmpty && S.launches[κ].inFlight.isEmpty then _ else startAfter _ : Env Reg Loc).code = _ ∧ (if S.launches[κ].prereqs.isEmpty && S.launches[κ].inFlight.isEmpty then _ else startAfter _ : Env Reg Loc).entry = _ ∨ (if S.launches[κ].prereqs.isEmpty && S.launches[κ].inFlight.isEmpty then _ else startAfter _ : Env Reg Loc).code = _ ∧ (if S.launches[κ].prereqs.isEmpty && S.launches[κ].inFlight.isEmpty then _ else startAfter _ : Env Reg Loc).entry = _
    split
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  generalize (S.prog.env ⟨κ, c, u⟩).code = body at *
  generalize (S.prog.env ⟨κ, c, u⟩).entry = m at *
  obtain ⟨g1, g2, g3, g4⟩ := goes_lines
  have key {n : Nat} {f : Nat → Line} (h : ((List.range n).all fun p => goesOn n p (f p)) = true) (e : body = (List.range n).map f) (p : Nat) (l : Line) (hl : body[p]? = some l) : goesOn body.length p l = true := by
    have hp : p < n := by have := (List.getElem?_eq_some_iff.1 hl).1; rwa [e, List.length_map, List.length_range] at this
    rw [e, List.getElem?_map, List.getElem?_range hp] at hl
    obtain rfl := Option.some.inj hl
    rw [e, List.length_map, List.length_range]; exact List.all_eq_true.1 h p (List.mem_range.2 hp)
  have k2 : (List.range 6503).map line ++ [(none, .asyncWait .start), (none, .bra 0)] = (List.range 6505).map line := by
    rw [show (6505 : Nat) = 6503 + 1 + 1 from rfl, List.range_succ, List.range_succ, List.map_append, List.map_append, List.append_assoc]; rfl
  have w2 : (List.range 16).map wline ++ [(none, .asyncWait .start), (none, .bra 0)] = (List.range 18).map fun p => ((((List.range 16).map wline ++ [(none, .asyncWait .start), (none, .bra 0)] : List Line)).getD p (none, .exit)) := rfl
  rcases List.mem_pair.1 (ha.2.1 _ (List.getElem_mem κ.isLt)).1 with e | e <;> rw [show S.launches[κ].d = _ from e] at hc
  · rw [hD.writer.body] at hc
    rcases hc with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact ⟨key g3 h, by rw [h]; decide⟩
    · exact ⟨key g4 (h.trans w2), by rw [h]; simp⟩
  · rw [hD.kernel.body] at hc
    rcases hc with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact ⟨key g1 h, by rw [h]; simp⟩
    · exact ⟨key g2 (h.trans k2), by rw [h]; simp⟩

/-- **A thread whose events are all done, and who can do no more, has exited.** -/
theorem exits {t : Threads S} {s : State} (hr : Lachesis.Run (S.prog.env t) (S.prog.env t).start (X.all t) s) (all : Before X t (X.all t).length) (fine : ∀ {e t r j}, X.H.ev e ≠ .own t r j .fail) (hx : Exited (S.prog.env t) s) :
    ∃ e n q, X.H.ev e = .own t (t, n) q .exit := by
  have there {r : Rec} (hm : r ∈ X.all t) {y : Ev Loc} (hy : y ∈ r.own.flatten) : ∃ e n q, X.H.ev e = .own t (t, n) q y := by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨st, hs, hy⟩ := List.mem_flatten.1 hy
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hs
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨e, he⟩ := all n (List.getElem?_eq_some_iff.1 hn).1 (k' := q) (j := j) (z := y) (by simp [ownAt, hn, hq, hj])
    exact ⟨e, n, q, he⟩
  obtain ⟨r, hm, hy⟩ := exit_in (X.goes_code t).1 (X.goes_code t).2 hr (fun r hm => by
    by_contra hf
    have : Ev.fail ∈ r.own.flatten := by
      simp only [Bool.not_eq_false, StepOut.fails, List.any_eq_true] at hf
      obtain ⟨st, h3, h4⟩ := hf
      obtain ⟨x, h5, h6⟩ := h4
      refine List.mem_flatten.2 ⟨st, h3, ?_⟩
      cases x <;> first | exact h5 | cases h6
    obtain ⟨e, n, q, he⟩ := there hm this
    exact fine he) hx
  exact there hm hy

theorem device (X : Run S C) (κ : Fin S.launches.length) : S.host.device κ.val = rankOf κ.val ∧ S.host.prereqs κ.val = earlier (callOf κ.val) (rankOf κ.val) ∧ ∀ p ∈ S.host.inFlight κ.val, p = writer (callOf κ.val) (rankOf κ.val) ∧ κ.val = kernel (callOf κ.val) (rankOf κ.val) := by
  have e : S.launches[κ.val]? = some S.launches[κ] := List.getElem?_eq_getElem κ.isLt
  refine ⟨?_, ?_, fun p hp => ?_⟩
  · show ((S.launches[κ.val]?).elim 0 (·.device)) = _
    rw [e]; obtain ⟨-, -, ⟨-, h⟩ | ⟨-, _, h⟩⟩ := X.launches κ <;> exact h.device
  · show ((S.launches[κ.val]?).elim [] (·.prereqs)) = _
    rw [e]; exact (X.launches κ).2.1
  · have hp : p ∈ ((S.launches[κ.val]?).elim [] (·.inFlight)) := hp
    rw [e] at hp
    have hp : p ∈ S.launches[κ].inFlight := hp
    obtain ⟨-, -, ⟨-, h⟩ | ⟨h1, _, h⟩⟩ := X.launches κ <;> rw [h.order.2] at hp
    · simp at hp
    · exact ⟨List.mem_singleton.1 hp, h1⟩
end Run

/-- **Where a program that hangs has stopped**: each kernel of one call has stopped there, and some thread of one of them halts. No line of a kernel can be what stops a thread (`go`: it has a step). -/
theorem stopped_of {S : Launches} {C : Calls} (hosts : ∃ ds, Contract C S ds ∧ S.Admits ds ∧ texts.mapM (decodeKernelText · (dependent := true)) = .ok ds)
    (go : ∀ {κ : Fin S.launches.length} (W : World ⟨S, κ⟩ C), (∀ {e t r j}, W.H.ev e ≠ .own t r j .fail) → ∀ t, W.Past t (W.runs t).length → W.pc t (W.runs t).length ≠ (env ⟨S, κ⟩ t).code.length → ∃ r y, Valid (env ⟨S, κ⟩ t) (W.last t) r y)
    (ksetup : ∀ (X : Run S C) (κ : Fin S.launches.length), κ.val = kernel (callOf κ.val) (rankOf κ.val) → Setup ⟨S, κ⟩ C) (hh : S.prog.Hangs) :
    ∃ (X : Run S C) (j : Nat), (∀ (κ : Fin S.launches.length) (h : Setup ⟨S, κ⟩ C), callOf κ.val = j → (X.at h).Stopped) ∧
      ∃ (κ : Fin S.launches.length) (h : Setup ⟨S, κ⟩ C), callOf κ.val = j ∧ ∃ t i j a, (X.at h).Halts t i j a := by
  classical
  obtain ⟨runs, hsched, E, G, D, R, he, hang, hnf, hend⟩ := hh
  have tr : ∀ a b e, G.po a b → G.po b e → G.po a e := fun a b e => he.upTo.po_trans
  have bef := fun a e => hang.before tr a e
  obtain ⟨hinit, hhold, hunit, ⟨e0, he0, hne0⟩, H, hp, hH, hbl⟩ := id hang
  choose z hz hzend using hend
  have rec_ : ∀ {a e : E} {t : Threads S} {i i' k' k'' : Nat} {x y : Ev Loc}, G.ev a = .own t (t, i') k'' x → G.ev e = .own t (t, i) k' y → i' < i ∨ i' = i ∧ k'' < k' → G.po a e := fun ha hb hlt => by
    obtain ⟨_, _, _, _, hro, _⟩ := he
    exact Prog.po_own hro ha hb hlt
  let X : Run S C := {
    all := runs, E := {e // D e}, H, hosted := hosts, issues := fun t => ⟨z t, run_issues (hz t)⟩, met := hsched.1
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
  have fine : ∀ {e : X.E} {t r j}, X.H.ev e ≠ .own t r j .fail := fun {e t r j} hy => hnf e.1 t r j e.2 (hp.own_iff.1 hy)
  have nc : ∀ {e : E} {t : Threads S} {q k r}, G.ev e ≠ .own t q k (.issue (.tryCancel r)) := fun {e t q k r} h => by
    obtain ⟨name, _, _, hn, _⟩ := id he
    obtain ⟨n, m, rfl, -, hm⟩ := Prog.own_name hn h
    simp only [ownAt, Option.bind_eq_some_iff] at hm
    obtain ⟨rc, h1, st, h2, h3⟩ := hm
    obtain ⟨_, _, -, h4, -⟩ := issues_at (run_issues (hz t)) h1
    exact (h4.noCancel (X.no_cancel t)) st (List.mem_of_getElem? h2) r (List.mem_of_getElem? h3)
  have lau : ∀ t : Threads S, G.launchOf t = t.1.val := fun t => by
    have h1 := X.launch t
    unfold Exec.launchOf at h1 ⊢
    rwa [show X.H.clu = G.clu from hp.2.2.2.1, show X.H.cta = G.cta from hp.2.2.1] at h1
  have dev : ∀ t : Threads S, (ids (Threads S) (Nat × Nat) (Nat × Nat) Loc S.host).host.device (G.launchOf t) = rankOf t.1.val := fun t => by rw [lau]; exact (X.device t.1).1
  -- who has nothing undone has exited, and who has exited has nothing undone
  let Und : Threads S → Prop := fun t => ∃ e, G.IsThread e ∧ G.thOf e = some t ∧ ¬D e
  let Ex : Threads S → Prop := fun t => ∃ e n q, X.H.ev e = .own t (t, n) q .exit
  have before_ : ∀ {t : Threads S}, (∀ e, G.IsThread e → G.thOf e = some t → D e) → Before X t (X.all t).length := fun {t} h i _ k' j z hz' => by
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
  have ex_of : ∀ {t : Threads S}, ¬Und t → Ex t := fun {t} hu => by
    have all : ∀ e, G.IsThread e → G.thOf e = some t → D e := fun e h1 h2 => by
      by_contra h3; exact hu ⟨e, h1, h2, h3⟩
    have no : ∀ r y, ¬Valid (S.prog.env t) (z t) r y := (hzend t (units_ all)).resolve_right fun ⟨e, t', q, r, _, h, _⟩ => nc h
    refine X.exits (hz t) (before_ all) fine ?_
    obtain ⟨κ, t⟩ := t
    rcases launch_cases κ.val with hk | hk
    · have := (X.writer_goes hk (Nat.mod_lt _ (by decide)) t (run_issues (hz ⟨κ, t⟩)) (before_ all)).1
      exact this.resolve_right fun ⟨r, y, h⟩ => no r y h
    · have h := ksetup X κ hk
      have T := fun u : Thread ⟨S, κ⟩ => h.taped u (run_issues (hz ⟨κ, u⟩))
      choose st ρ T using T
      let W : World ⟨S, κ⟩ C := { X, set := h, last := fun u => z ⟨κ, u⟩, st, ρ, tape := T }
      by_contra hx
      have hne : W.pc t (W.runs t).length ≠ (env ⟨S, κ⟩ t).code.length := fun e => hx (by
        show (env ⟨S, κ⟩ t).code[(z ⟨κ, t⟩).pc]? = none
        rw [show z ⟨κ, t⟩ = W.st t (W.runs t).length from (W.tape t).last.symm, List.getElem?_eq_none_iff]; exact e.ge)
      obtain ⟨r, y, h⟩ := go W fine t (fun m hm _ _ _ hz' => before_ all m hm hz') hne
      exact no r y h
  have und_not : ∀ {t : Threads S}, Ex t → ¬Und t := fun {t} ⟨x, n, q, hx⟩ ⟨e, h1, h2, h3⟩ => by
    obtain ⟨u, r, k, y, h4⟩ := h1
    obtain rfl : u = t := by simpa [Exec.thOf, h4] using h2
    obtain ⟨hl, hall, -⟩ := X.all_there hx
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
      obtain ⟨_, _, -, a4, -⟩ := issues_at (run_issues (hz u)) a1
      obtain rfl := a4.exit_alone (X.no_cancel u) (X.exit_free u) (List.mem_of_getElem? b2) (List.mem_of_getElem? b3)
      rcases k with _ | k <;> simp at a2
      rcases q with _ | q <;> simp at b2
      subst a2 b2
      rcases j with _ | j <;> simp at a3
      rcases j' with _ | j' <;> simp at b3
      exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := this
    exact h3 (inj (h5.trans h8.symm) ▸ x.2)
  have ended : ∀ {t : Threads S}, Ex t → G.Ended D t := fun {t} ⟨x, n, q, hx⟩ => ⟨x.1, x.2, .inl ⟨_, _, hp.own_iff.1 hx⟩⟩
  have ex_ended : ∀ {t : Threads S}, G.Ended D t → Ex t := fun {t} h => by
    obtain ⟨x, hd, ⟨r, q, hx⟩ | ⟨t', q, k, r, hx, -⟩⟩ := h
    · obtain ⟨name, _, _, hn, _⟩ := id he
      obtain ⟨n, m, rfl, -, -⟩ := Prog.own_name hn hx
      exact ⟨⟨x, hd⟩, n, q, hp.own hx⟩
    · exact (nc hx).elim
  have cases_ : ∀ t : Threads S, Ex t ∨ Und t := fun t => (em (Und t)).symm.imp_left ex_of
  -- the first call in which something is undone
  have hex : ∃ n, ∃ t, callOf t.1.val = n ∧ Und t := by
    obtain ⟨t, r, k, x, h⟩ := id he0
    exact ⟨_, t, rfl, e0, he0, by simp [Exec.thOf, h], hne0⟩
  obtain ⟨t0, ht0, hu0⟩ := Nat.find_spec hex
  have hmin : ∀ {t : Threads S}, callOf t.1.val < Nat.find hex → Ex t := fun {t} h => (cases_ t).resolve_right fun hu => Nat.find_min hex h ⟨t, rfl, hu⟩
  generalize Nat.find hex = j at *
  -- a launch of it is kept back by one of its own call alone
  have kept : ∀ {t : Threads S}, callOf t.1.val = j → (∀ t', G.InFlight t' t → Ex t') → (∀ t' : Threads S, callOf t'.1.val = j → rankOf t'.1.val = rankOf t.1.val → t'.1.val ≠ t.1.val → R (G.clu (G.cta t')) → ¬R (G.clu (G.cta t)) → Ex t') →
      ∀ e, G.IsThread e → G.thOf e = some t → ¬D e → ¬G.KeptBack D R e := fun {t} hj hfl hdev e h1 h2 h3 ⟨t1, h4, h5⟩ => by
    obtain rfl : t = t1 := Option.some.inj (h2.symm.trans h4)
    have pre : ∀ {t' : Threads S}, G.Prereq t' t → Ex t' := fun {t'} h => by
      have h : G.launchOf t' ∈ S.host.prereqs (G.launchOf t) := h
      rw [lau, lau, (X.device t.1).2.1, earlier] at h
      split at h
      · simp at h
      · refine hmin ?_
        have h8 : rankOf t.1.val < 8 := Nat.mod_lt _ (by decide)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h <;> rw [h]
        · rw [(writer_call h8).1]; omega
        · rw [(kernel_call h8).1]; omega
    rcases h5 with ⟨-, w, t', ⟨t2, h6, h7⟩, h8, h9⟩ | ⟨h6, ⟨t', h7, h8⟩ | ⟨t', h7, h8, h9, h10⟩⟩
    · obtain rfl : t = t2 := by
        rcases h9 with rfl | ⟨u, _, _, _, _, _, _, a1, a2, -⟩
        · exact Option.some.inj (h2.symm.trans h6)
        · simp only [Exec.thOf, a1, a2, Option.some.injEq] at h6 h2
          exact h2.symm.trans h6
      exact h8 (ended (h7.elim (fun h => pre h.2) fun h => hfl _ h.2))
    · exact h8 (ended (h7.elim pre (hfl _)))
    · have h9 : t'.1.val ≠ t.1.val := by rwa [lau, lau] at h9
      have h10 : rankOf t'.1.val = rankOf t.1.val := by rwa [dev, dev] at h10
      rcases Nat.lt_trichotomy (callOf t'.1.val) j with lt | eq | gt
      · exact h8 (ended (hmin lt))
      · exact h8 (ended (hdev t' eq h10 h9 h7 h6))
      · refine und_not (t := t) ?_ ⟨e, h1, h2, h3⟩
        have hr8 : rankOf t.1.val < 8 := Nat.mod_lt _ (by decide)
        have back_ : ∀ {n : Nat}, n = writer (callOf t'.1.val - 1) (rankOf t.1.val) ∨ n = kernel (callOf t'.1.val - 1) (rankOf t.1.val) → ∀ {q : Threads S}, q.1.val = n → Ex q := fun {n} hn {q} hq => by
          refine ex_ended (((hhold.1.2 q t' h7).1 ?_))
          show G.launchOf q ∈ S.host.prereqs (G.launchOf t')
          rw [lau, lau, (X.device t'.1).2.1, earlier, ite_eq_right (by omega), h10, hq]
          rcases hn with h | h <;> rw [h] <;> simp
        by_cases hc : callOf t'.1.val - 1 = j
        · refine back_ (n := t.1.val) ?_ rfl
          rw [hc, ← hj]; exact launch_cases _
        · have hw8 : writer (callOf t'.1.val - 1) (rankOf t.1.val) < S.launches.length := by have := t'.1.isLt; unfold writer callOf rankOf at *; omega
          obtain ⟨q⟩ := X.a_thread ⟨_, hw8⟩
          obtain ⟨x, _, _, hx⟩ := back_ (.inl rfl) (q := ⟨⟨_, hw8⟩, q⟩) rfl
          have h1 := writer_call (j := callOf t'.1.val - 1) hr8
          exact Run.ended (t := t) (.own hx) ⟨by show _ < callOf (writer _ _); rw [h1.1]; omega, by show _ = rankOf (writer _ _); rw [h1.2]⟩
  -- its writers have ended
  have writers : ∀ {t : Threads S}, callOf t.1.val = j → t.1.val = writer (callOf t.1.val) (rankOf t.1.val) → Ex t := fun {t} hj hw => by
    refine (cases_ t).resolve_right fun ⟨e, h1, h2, h3⟩ => ?_
    have hr8 : rankOf t.1.val < 8 := Nat.mod_lt _ (by decide)
    have flight : ∀ {t' u : Threads S}, G.InFlight t' u → t'.1.val = writer (callOf u.1.val) (rankOf u.1.val) ∧ u.1.val = kernel (callOf u.1.val) (rankOf u.1.val) := fun {t' u} h => by
      have h : G.launchOf t' ∈ S.host.inFlight (G.launchOf u) := h
      rw [lau, lau] at h; exact (X.device u.1).2.2 _ h
    have nk := kept hj (fun t' h => by have := (flight h).2; unfold writer kernel at *; omega) fun t' a1 a2 a3 a4 a5 => by
      refine (((hhold.1.2 t t' a4).2 ?_).elim (fun ⟨g, gd, ⟨_, _, _, hg⟩, hc⟩ => a5 ?_) fun h => und_not (ex_ended h.1) ⟨e, h1, h2, h3⟩).elim
      rotate_left
      · have h := hhold.1.1 g ⟨_, _, _, _, hg⟩ gd
        rwa [Exec.cluOf, hc] at h
      show G.launchOf t ∈ S.host.inFlight (G.launchOf t')
      rw [lau, lau]
      have hk : t'.1.val = kernel (callOf t'.1.val) (rankOf t'.1.val) := (launch_cases _).resolve_left fun h => a3 (by rw [h, a2, a1, ← hj]; exact hw.symm)
      have e' : S.launches[t'.1.val]? = some S.launches[t'.1] := List.getElem?_eq_getElem t'.1.isLt
      show t.1.val ∈ ((S.launches[t'.1.val]?).elim [] (·.inFlight))
      rw [e']
      show t.1.val ∈ S.launches[t'.1].inFlight
      obtain ⟨-, -, ⟨h, -⟩ | ⟨-, _, h⟩⟩ := X.launches t'.1
      · unfold writer kernel at *; omega
      · rw [h.order.2, a1, a2, ← hj]; exact List.mem_singleton.2 hw
    rcases hang.held_or e h1 h3 with ⟨b, hb, hbe⟩ | h
    · obtain ⟨-, hblk, hprev⟩ := id hb
      obtain ⟨u, r, q, x, hx⟩ := blocks_thread hblk
      obtain rfl : u = t := by
        rcases hbe with rfl | ⟨u', _, _, _, _, _, _, a1, a2, -⟩
        · simpa [Exec.thOf, hx] using h2
        · rw [hx] at a1; cases a1; simpa [Exec.thOf, a2] using h2
      obtain ⟨name, _, _, hn, _⟩ := id he
      obtain ⟨n, m, rfl, -, hm⟩ := Prog.own_name hn hx
      simp only [ownAt, Option.bind_eq_some_iff] at hm
      obtain ⟨rc, a1, st, a2, a3⟩ := hm
      obtain ⟨κ, u⟩ := u
      have hq := X.writer_record hw hr8 u a1 fun i' hi' k' j' z' hz' => by
        obtain ⟨a, ha⟩ := he.own_event hz'
        exact ⟨⟨a, hprev a (rec_ ha hx (.inl hi'))⟩, hp.own ha⟩
      have : ∀ st ∈ rc.own, ∀ fp o, Ev.acc ⟨fp, o⟩ ∈ st → o.blocks = false := by
        rcases hq with ⟨rfl, -⟩ | ⟨-, -, rfl⟩ | ⟨-, _, rfl⟩ | ⟨-, ⟨-, _, rfl⟩ | ⟨-, _, rfl⟩ | ⟨-, _, rfl⟩ | ⟨-, _, _, -, -, rfl⟩⟩ | ⟨-, rfl⟩ <;> simp [ldRec, stRec, Op.blocks]
      cases x with
      | acc a =>
        have := this st (List.mem_of_getElem? a2) _ _ (List.mem_of_getElem? a3)
        simp [Exec.blocks, Exec.acc?, hx, this] at hblk
      | _ => simp [Exec.blocks, Exec.acc?, hx] at hblk
    · exact nk e h1 h2 h3 h
  -- so nothing keeps back a kernel of it
  have free : ∀ {t : Threads S}, callOf t.1.val = j → t.1.val = kernel (callOf t.1.val) (rankOf t.1.val) → ∀ e, G.IsThread e → G.thOf e = some t → ¬D e → ¬G.KeptBack D R e := fun {t} hj hk => by
    have hr8 : rankOf t.1.val < 8 := Nat.mod_lt _ (by decide)
    have w8 : ∀ {t' : Threads S}, t'.1.val = writer (callOf t.1.val) (rankOf t.1.val) → Ex t' := fun {t'} h => by
      have h1 := writer_call (j := callOf t.1.val) hr8
      exact writers (by rw [h, h1.1, hj]) (by rw [h, h1.1, h1.2])
    refine kept hj (fun t' h => ?_) fun t' a1 a2 a3 _ _ => w8 ?_
    · have h : G.launchOf t' ∈ S.host.inFlight (G.launchOf t) := h
      rw [lau, lau] at h; exact w8 ((X.device t.1).2.2 _ h).1
    · rcases launch_cases t'.1.val with h | h
      · rw [h, a1, a2, hj]
      · exact (a3 (by rw [h, a1, a2, ← hj]; exact hk.symm)).elim
  have key : ∀ (κ : Fin S.launches.length) (h : Setup ⟨S, κ⟩ C), callOf κ.val = j → κ.val = kernel (callOf κ.val) (rankOf κ.val) → ∀ b (t : Thread ⟨S, κ⟩), G.WaitsAt D b → G.thOf b = some ⟨κ, t⟩ → ∃ i j a, (X.at h).Halts t i j a := fun κ h hj hk b t hb hbt => by
    obtain ⟨hnD, hblk, hprev⟩ := id hb
    obtain ⟨t', r, q, x, hx⟩ := blocks_thread hblk
    obtain rfl : t' = ⟨κ, t⟩ := by simpa [Exec.thOf, hx] using hbt
    have hR : R (G.cluOf b) := (((hhold.2 b ⟨_, _, _, _, hx⟩).1 hnD).resolve_right (free (t := ⟨κ, t⟩) hj hk b ⟨_, _, _, _, hx⟩ hbt hnD)).1
    obtain ⟨name, _, hcov, hn, _⟩ := id he
    obtain ⟨i, m, rfl, -, hm⟩ := Prog.own_name hn hx
    obtain ⟨a, rfl⟩ : ∃ a, x = .acc a := by
      cases x <;> first | exact ⟨_, rfl⟩ | (exfalso; simp [Exec.blocks, Exec.acc?, hx] at hblk; done)
    have hlt : i < (runs ⟨κ, t⟩).length := by
      simp only [ownAt, Option.bind_eq_some_iff] at hm
      obtain ⟨_, h1, -⟩ := hm; exact (List.getElem?_eq_some_iff.1 h1).1
    have there : ∀ {i' j' m : Nat} {z' : Ev Loc}, i' < i ∨ i' = i ∧ j' < q → ownAt runs ⟨κ, t⟩ i' j' m = some z' → ∃ e, X.H.ev e = .own ⟨κ, t⟩ (⟨κ, t⟩, i') j' z' := fun hl hz' => by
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
        have one : ∀ {m z'}, ownAt runs ⟨κ, t⟩ i q m = some z' → m = 0 := fun {m z'} h' => by
          simp only [ownAt, show (runs ⟨κ, t⟩)[i]? = some rc from hrc, Option.bind_some, hs] at h'
          cases m with
          | zero => rfl
          | succ m => simp at h'
        obtain rfl := one e3; obtain rfl := one e5
        exact ‹Function.Injective name› (e2.trans e4.symm)
      exact this ▸ e.2
    · obtain ⟨-, v, h1, h2⟩ := hb'
      have hf : G.fp b = a.fp.map (⟨S, κ⟩ : Job).byte := Exec.fp_own hx
      refine ⟨v, ?_, by
        obtain ⟨fp, op⟩ := a
        simp only [Exec.acc?, hx, Option.map_some, Option.some.injEq] at h2
        cases op with
        | rmw _ _ w _ => cases w with
          | none => exact h2
          | some w => cases w <;> exact h2
        | read _ u _ => cases u <;> exact h2
        | _ => exact h2⟩
      have : (fun w l => G.In b l ∧ H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w') = fun w l => l ∈ a.fp.map (⟨S, κ⟩ : Job).byte ∧ (X.at h).LastW w l := by
        funext w l; rw [show G.In b l = (l ∈ G.fp b) from rfl, hf]; rfl
      rw [← this, ← hf]; exact h1
  have done_ : ∀ {t : Threads S}, callOf t.1.val = j → t.1.val = kernel (callOf t.1.val) (rankOf t.1.val) → Ex t ∨ ∃ b, G.WaitsAt D b ∧ G.thOf b = some t := fun {t} hj hk => by
    refine (cases_ t).imp_right fun ⟨e, h1, h2, h3⟩ => ?_
    obtain ⟨b, hb, hbe⟩ := (hang.held_or e h1 h3).resolve_right (free hj hk e h1 h2 h3)
    refine ⟨b, hb, ?_⟩
    rcases hbe with rfl | ⟨u', _, _, _, _, _, _, a1, a2, -⟩
    · exact h2
    · simpa [Exec.thOf, a1, a2] using h2
  have kern : ∀ {κ : Fin S.launches.length} (_ : Setup ⟨S, κ⟩ C), κ.val = kernel (callOf κ.val) (rankOf κ.val) := fun {κ} h => by
    have h1 := h.number; have h2 := h.gpu
    have h1 : κ.val = kernel (κ.val / 16) (κ.val % 16 - 8) := h1
    have h2 : κ.val % 16 - 8 < 8 := h2
    unfold kernel callOf rankOf at *; omega
  refine ⟨X, j, fun κ h hj => ⟨fun t => ?_, fun l => ?_, fine⟩, ?_⟩
  · rcases done_ (t := ⟨κ, t⟩) hj (kern h) with hx | ⟨b, hb, hbt⟩
    · left
      obtain ⟨x, n, q, hx⟩ := hx
      obtain ⟨hl, hall, -⟩ := X.all_there hx
      refine ⟨fun m _ _ _ _ hz' => hall hz', ?_⟩
      obtain ⟨m, j', hm, hy⟩ := X.own_at hx
      obtain rfl : n = m := by simpa using hm
      simp only [ownAt, Option.bind_eq_some_iff] at hy
      obtain ⟨rc, hr, st, hs, hj'⟩ := hy
      have N := (X.at h).nx hr
      have hx := N.next.exits (List.mem_of_getElem? hs) (List.mem_of_getElem? hj')
      have h1 : (env ⟨S, κ⟩ t).code[((X.at h).st t (n + 1)).pc]? = none := hx
      show ((X.at h).st t (X.all ⟨κ, t⟩).length).pc = _
      rw [hl]
      have h2 := List.getElem?_eq_none_iff.1 h1
      rcases (((X.at h).tape t).inv (i := n + 1) (by show n + 1 ≤ (X.all ⟨κ, t⟩).length; omega)).1 with h3 | ⟨h3, -⟩
      · exact h3
      · omega
    · exact .inr (key κ h hj (kern h) b t hb hbt)
  · obtain ⟨e, h1⟩ := X.inits l
    let fin := X.he.finite_noninitial
    exact last_write X.ha (A := fin.toFinset.filter fun w => X.H.Writes w ∧ X.H.In w l)
      (fun w h4 h5 => by
        by_cases h6 : X.H.IsInit w
        · exact .inl h6
        · exact .inr (Finset.mem_filter.2 ⟨fin.mem_toFinset.2 h6, h4, h5⟩))
      (fun a h4 => (Finset.mem_filter.1 h4).2) (w0 := e) ⟨l, _, h1⟩ (show l ∈ X.H.fp e by unfold Exec.fp; rw [h1]; exact List.mem_singleton_self l)
  · have hk : t0.1.val = kernel (callOf t0.1.val) (rankOf t0.1.val) := (launch_cases _).resolve_left fun h => und_not (writers ht0 h) hu0
    obtain ⟨κ, t⟩ := t0
    have h := ksetup X κ hk
    obtain ⟨b, hb, hbt⟩ := (done_ (t := ⟨κ, t⟩) ht0 hk).resolve_left fun h => und_not h hu0
    exact ⟨κ, h, ht0, t, key κ h ht0 hk b t hb hbt⟩
end Lachesis.MegaMoeEightGpus

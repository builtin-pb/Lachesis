import Kernels.MegaMoe.More
import Kernels.MegaMoe.Ext
import Proofs.Kit.Warp.Idle

/-! # Where a run has stopped for good

A program hangs if some run of it stops with a thread not ended (`Prog.Hangs`). What is done there is a world, `World.Stopped`: each thread has left, or halts at a wait whose condition fails on the last values of its word. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- `w` is the last write of place `l`. -/
def LastW (W : World k d C) (w : W.E) (l : Loc) : Prop := W.H.Writes w ∧ W.H.In w l ∧ ∀ w', W.H.Writes w' → W.H.In w' l → ¬W.H.co w w'

/-- **Thread `t` halts at its record `i`, at the wait `a` of stage `j`**: all before is done, nothing from there on, and the wait's condition fails on the last values of its word. -/
structure Halts (W : World k d C) (t : Thread k) (i j : Nat) (a : Access Loc Empty .thread) : Prop where
  lt : i < (W.runs t).length
  past : W.Past t i
  at_ : ∃ m, ownAt W.runs t i j m = some (.acc a)
  blocks : a.op.blocks = true
  before : ∀ {j' m : Nat} {z : Ev Loc}, j' < j → ownAt W.runs t i j' m = some z → ∃ e, W.H.ev e = .own t (t, i) j' z
  last : ∀ {e : W.E} {i' j' : Nat} {y : Ev Loc}, W.H.ev e = .own t (t, i') j' y → i' < i ∨ i' = i ∧ j' ≤ j
  absent : ∀ {rc : Rec}, (W.runs t)[i]? = some rc → rc.own[j]? = some [.acc a] → ∀ {e : W.E} {y : Ev Loc}, W.H.ev e ≠ .own t (t, i) j y
  fails : ∃ v, W.H.Returns (fun w l => l ∈ a.fp ∧ W.LastW w l) a.fp v ∧ (a.op.withVal v).answers = false

/-- **A run has stopped here for good.** -/
structure Stopped (W : World k d C) : Prop where
  stands : ∀ t : Thread k, W.Past t (W.runs t).length ∧ W.pc t (W.runs t).length = len ∨ ∃ i j a, W.Halts t i j a
  some_ : ∃ t i j a, W.Halts t i j a
  /-- Every place has a last write. -/
  last_ : ∀ l, ∃ w, W.LastW w l
  fine : ∀ {e : W.E} {t : Thread k} {r : Thread k × Nat} {j : Nat}, W.H.ev e ≠ .own t r j .fail
end World

theorem no_cancel : ((List.range len).all fun p => match line p with | (_, .tryCancel ..) => false | _ => true) = true := by decide +kernel
theorem Setup.noCancel (h : Setup k d C) (t : Thread k) : (env k d t).NoCancel := fun g a mb cm hm => by
  rw [h.codeEq t] at hm
  obtain ⟨p, hp, he⟩ := List.mem_map.1 hm
  have := List.all_eq_true.1 no_cancel p hp
  rw [he] at this; cases this

/-- **A program that hangs has a stopped world.** -/
theorem stopped_of (h : Setup k d C) (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hh : (k.prog d).Hangs) : ∃ W : World k d C, W.Stopped := by
  classical
  obtain ⟨runs, hsched, E, G, D, _, he, hang, hnf, hend⟩ := hh
  replace hang := hang.whole
  have tr : ∀ a b e, G.po a b → G.po b e → G.po a e := fun a b e => he.upTo.po_trans
  have bef := fun a e => hang.before tr a e
  obtain ⟨hinit, hhold, hunit, ⟨e0, he0, hne0⟩, H, hp, hH, hbl⟩ := id hang
  choose z hz hzend using hend
  have T := fun t => h.taped t (run_issues (hz t))
  choose st ρ T using T
  have hro := he.upTo
  have rec_ : ∀ {a e : E} {t : Thread k} {i i' k' k'' : Nat} {x y : Ev Loc}, G.ev a = .own t (t, i') k'' x → G.ev e = .own t (t, i) k' y → i' < i ∨ i' = i ∧ k'' < k' → G.po a e := fun ha hb hlt => by
    obtain ⟨_, _, _, _, hro, _⟩ := he
    exact Prog.po_own hro ha hb hlt
  let W : World k d C := {
    runs, E := {e // D e}, H, last := z, st, ρ, set := h, tape := T, met := hsched.1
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
        obtain ⟨b', hb, hbi⟩ := hang.held i ⟨_, _, _, _, g2⟩ hn
        obtain ⟨c, hc⟩ := he.issuer (fun t => ⟨_, hz t⟩) e' i (by simp [Exec.issueOf, g1])
        rcases hbi with rfl | hbi
        · obtain ⟨_, hbl', _⟩ := hb
          have : ∃ c, x = .issue c := by
            unfold Exec.asyncOp at hc; rw [g2] at hc; cases x <;> simp at hc ⊢
          obtain ⟨c, rfl⟩ := this
          simp [Exec.blocks, Exec.acc?, g2] at hbl'
        · refine (hhold.2 e.1 ⟨_, _, _, _, hy'⟩).2 (.inl ⟨trivial, b', hb, .inr ?_⟩) e.2
          obtain ⟨t1, r1, r1', k1, k1', x1, y1, q1, q2, q3⟩ := id hbi
          rw [g2] at q2; cases q2
          refine ⟨_, _, _, _, _, _, _, q1, hy', ?_⟩
          rcases q3 with q3 | ⟨_, q3⟩
          · exact .inl q3
          · omega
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
    whole := .inr fun {e t r k'} hy => hnf e.1 t r k' e.2 (hp.own_iff.1 hy) }
  have key : ∀ b, G.WaitsAt D b → ∀ t, G.thOf b = some t → ∃ i j a, W.Halts t i j a := fun b hb t hbt => by
    obtain ⟨hnD, hblk, hprev⟩ := id hb
    obtain ⟨t', r, j, x, hx⟩ := blocks_thread hblk
    obtain rfl : t' = t := by simpa [Exec.thOf, hx] using hbt
    obtain ⟨name, _, hcov, hn, _⟩ := id he
    obtain ⟨i, m, rfl, -, hm⟩ := Prog.own_name hn hx
    obtain ⟨a, rfl⟩ : ∃ a, x = .acc a := by
      cases x <;> first | exact ⟨_, rfl⟩ | (exfalso; simp [Exec.blocks, Exec.acc?, hx] at hblk; done)
    have hlt : i < (runs t').length := by
      simp only [ownAt, Option.bind_eq_some_iff] at hm
      obtain ⟨_, h1, -⟩ := hm; exact (List.getElem?_eq_some_iff.1 h1).1
    have there : ∀ {i' j' m : Nat} {z : Ev Loc}, i' < i ∨ i' = i ∧ j' < j → ownAt runs t' i' j' m = some z → ∃ e, W.H.ev e = .own t' (t', i') j' z := fun hl hz => by
      obtain ⟨e, he'⟩ := he.own_event hz
      exact ⟨⟨e, hprev e (rec_ he' hx hl)⟩, hp.own he'⟩
    have hb' := hbl b hb trivial
    refine ⟨i, j, a, hlt, fun i' hi' j' m z hz => there (.inl hi') hz, ⟨m, hm⟩, by
      obtain ⟨fp, op⟩ := a
      simp only [Exec.blocks, Exec.acc?, hx, Option.any_some] at hblk
      cases op with
      | rmw _ _ w _ => cases w with
        | none => exact hblk
        | some w => cases w <;> exact hblk
      | read _ u _ => cases u <;> exact hblk
      | _ => exact hblk, fun hl hz => there (.inr ⟨rfl, hl⟩) hz, fun {e i' j' y} hy => ?_, fun {rc} hrc hs {e y} hy => ?_, ?_⟩
    · by_contra hcon
      have hy' := hp.own_iff.1 hy
      exact (hhold.2 e.1 ⟨_, _, _, _, hy'⟩).2 (.inl ⟨trivial, b, hb, .inr (rec_ hx hy' (by omega))⟩) e.2
    · have hy' := hp.own_iff.1 hy
      refine hnD ?_
      have : e.1 = b := by
        obtain ⟨n', m', e1, e2, e3⟩ := Prog.own_name hn hy'
        cases e1
        obtain ⟨n', m2, e1, e4, e5⟩ := Prog.own_name hn hx
        cases e1
        have one : ∀ {m z}, ownAt runs t' i j m = some z → m = 0 := fun {m z} h => by
          simp only [ownAt, show (runs t')[i]? = some rc from hrc, Option.bind_some, hs] at h
          cases m with
          | zero => rfl
          | succ m => simp at h
        obtain rfl := one e3; obtain rfl := one e5
        exact ‹Function.Injective name› (e2.trans e4.symm)
      exact this ▸ e.2
    · obtain ⟨-, v, h1, h2⟩ := hb'
      refine ⟨v, ?_, ?_⟩
      · have : (fun w l => G.In b l ∧ H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w') = fun w l => l ∈ a.fp ∧ W.LastW w l := by
          funext w l; simp only [Exec.In, Exec.fp, hx, Ev.fp]; rfl
        rw [← this]
        simpa [Exec.fp, hx, Ev.fp] using h1
      · obtain ⟨fp, op⟩ := a
        simp only [Exec.acc?, hx, Option.map_some, Option.some.injEq] at h2
        cases op with
        | rmw _ _ w _ => cases w with
          | none => exact h2
          | some w => cases w <;> exact h2
        | read _ u _ => cases u <;> exact h2
        | _ => exact h2
  refine ⟨W, fun t => ?_, ?_, fun l => ?_, fun {e t r j} hy => hnf e.1 t r j e.2 (hp.own_iff.1 hy)⟩
  · by_cases hw : ∃ b, G.WaitsAt D b ∧ G.thOf b = some t
    · obtain ⟨b, hb, hbt⟩ := hw
      exact .inr (key b hb t hbt)
    · push Not at hw
      have all := hang.done_if_no_wait (t := t) hw
      have hpt : W.Past t (W.runs t).length := fun m _ k' j z hz => by
        obtain ⟨a, ha⟩ := he.own_event hz
        exact ⟨⟨a, all a (by simp [Exec.thOf, ha])⟩, hp.own ha⟩
      refine .inl ⟨hpt, ?_⟩
      have hle : W.pc t (W.runs t).length = len ∨ W.pc t (W.runs t).length < len := by
        rcases ((W.tape t).inv le_rfl).1 with h | ⟨h, -⟩
        · exact .inl h
        · exact .inr h.fine.lt
      by_contra hne
      obtain ⟨r, y, hv⟩ := W.goes R (fun {e t r j} hy => hnf e.1 t r j e.2 (hp.own_iff.1 hy)) hpt (hle.resolve_left hne)
      rcases hzend t (fun e he => all e he) with hz' | ⟨e, t', q, r', _, he', _⟩
      · exact hz' r y (by rw [show z t = W.st t (W.runs t).length from (W.tape t).last.symm]; exact hv)
      · exact he.noCancel h.noCancel (fun t => ⟨_, hz t⟩) e t' q r' he'
  · obtain ⟨b, hb, -⟩ := hang.held e0 he0 hne0
    obtain ⟨t, r, k', x, hx⟩ := blocks_thread hb.2.1
    exact ⟨t, key b hb t (by simp [Exec.thOf, hx])⟩
  · obtain ⟨name, _, hcov, hn, _⟩ := id he
    obtain ⟨e, h1⟩ := hcov (.init l) (by simp [Prog.evAt])
    have h2 := hn e
    rw [h1] at h2
    have h3 : ∃ v, G.ev e = .init l v := by
      cases hv : G.ev e <;> simp [Prog.evAt, hv, Event.mapE] at h2 ⊢
      exact h2.1.symm
    obtain ⟨v, h3⟩ := h3
    have hi : G.IsInit e := ⟨l, v, h3⟩
    let fin := W.he.finite_noninitial
    exact last_write W.ha (A := fin.toFinset.filter fun w => W.H.Writes w ∧ W.H.In w l)
      (fun w h4 h5 => by
        by_cases h6 : W.H.IsInit w
        · exact .inl h6
        · exact .inr (Finset.mem_filter.2 ⟨fin.mem_toFinset.2 h6, h4, h5⟩))
      (fun a h4 => (Finset.mem_filter.1 h4).2) (w0 := ⟨e, hinit e hi⟩) ((hp.IsInit _).2 hi) ((hp.In _ l).2 (by simp [Exec.In, Exec.fp, h3]))
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.stopped_of

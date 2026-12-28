import Kernels.FA4Backward.Ring.History
import Kernels.FA4Causal.Ring.Induction

/-!
# Simultaneous validation of phase labels

Adapt the proof in Kernels.FA4Causal.Ring.Induction. Induct across all
words together in execution precedence. The loop from a first update
of phase j + 1 back to a wait for j's completion can use other words and
relaxed updates, provided each step is already earlier than this update.
Neither a complete trace nor a completed phase is assumed.
-/

namespace Lachesis.Exec.Ring.Plan

/-- Execution precedence is well founded among the finitely many non-initial events. -/
theorem Protocol.induct_before {I : Ids} {E : Type} {G : Exec I E}
    (ha : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e})
    {P : E → Prop} (step : ∀ x, (∀ y, G.Before y x → ¬G.IsInit y → P y) → P x) (e : E) : P e := by
  classical
  let A := finite.toFinset
  let prior := fun e => A.filter (G.Before · e)
  refine (measure fun x => (prior x).card).wf.induction e ?_
  intro x ih
  apply step
  intro y hy hni
  apply ih
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_,fun sub => ?_⟩
  · obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hm,hb.trans hy⟩
  · have hm : y ∈ A := finite.mem_toFinset.mpr hni
    exact ha.time.1 y (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hm,hy⟩))).2

variable {I : Ids} {E W : Type} {G : Exec I E} {P : Plan W E} {shape : W → Nat → Mode}
  {w : W} {a b q e s z : E} {m p j k : Nat} {S : Finset Nat}

structure StepResult (P : Plan W E) (shape : W → Nat → Mode) (G : Exec I E) (w : W) (m : Nat) (a : E) : Prop where
  phase : (G.rv a).phase = m
  defined : ∀ x ∈ G.acc? a, x.2.defined
  history : ∃ k S, P.Prefix shape G w a k S

structure WaitResult (P : Plan W E) (shape : W → Nat → Mode) (G : Exec I E) (w : W) (m : Nat) (q : E) : Prop where
  lower : m ≤ (G.rv q).phase
  seen : P.Observed shape G w (G.rv q).phase q

theorem WaitResult.reached (hr : P.WaitResult shape G w m q) : P.Observed shape G w m q :=
  fun _ hj => hr.seen _ (lt_of_lt_of_le hj hr.lower)

structure Correct (P : Plan W E) (shape : W → Nat → Mode) (G : Exec I E) (e : E) : Prop where
  arr : ∀ {w m p}, P.arr w m p e → P.StepResult shape G w m e
  wait : ∀ {w m}, P.wait w m e → P.WaitResult shape G w m e

def EarlierCorrect (P : Plan W E) (shape : W → Nat → Mode) (G : Exec I E) (e : E) : Prop :=
  ∀ {x}, G.Before x e → ¬G.IsInit x → P.Correct shape G x

namespace EarlierCorrect

theorem earlier (ih : P.EarlierCorrect shape G e) (H : P.Protocol shape G) (h : G.Admitted) : P.Previous shape G e := by
  intro w m q hq hqe
  obtain ⟨_,hr⟩ := H.returns h (show P.Wait w q from ⟨m,hq⟩)
  exact ((ih hqe hr.ni).wait hq).reached

theorem history (ih : P.EarlierCorrect shape G e) (H : P.Protocol shape G) (h : G.Admitted)
    (hw : P.Word G w z) (hr : P.Reading G z e) (hs : P.Source G w z e s) :
    ∃ m S, P.Prefix shape G w s m S := by
  rcases hs.kind with rfl | ha
  · exact ⟨_, _, H.initial h hw⟩
  have h' := ih (Protocol.before hs hw hr ha).1 (H.reading hw ha).ni
  obtain ⟨_,_,ha⟩ := ha
  exact (h'.arr ha).history

theorem before_co (ih : P.EarlierCorrect shape G e) (H : P.Protocol shape G) (h : G.Admitted)
    (hw : P.Word G w z) (he : P.Arr w e) (ha : P.Arr w a) (hb : G.Before a e) :
    G.co a e := by
  have hne : a ≠ e := by rintro rfl; exact h.time.1 _ hb
  apply (h.wf.co_total _ _ (H.write ha) (H.write he) (Protocol.overlap hw ha he) hne).resolve_right
  intro hco
  have h' := ih hb (H.reading hw ha).ni
  obtain ⟨_,_,ha⟩ := ha
  obtain ⟨_,_,hh⟩ := (h'.arr ha).history
  exact h.time.1 _ (hb.trans (hh.links he hco).1)

/-- Reuse provides a lower bound on the update's phase. -/
theorem lower (ih : P.EarlierCorrect shape G e) (H : P.Protocol shape G) (h : G.Admitted)
    (hw : P.Word G w z) (he : P.arr w m p e) (hs : P.Source G w z e s)
    (hh : P.Prefix shape G w s k S) : m ≤ k := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ j =>
    have hpast := ih.earlier H h
    obtain ⟨q,hq,hqe⟩ := H.reuse he hpast
    apply Nat.succ_le_of_lt
    apply H.full hh.seats
    intro r hr
    obtain ⟨a,ha,haq,_⟩ := hpast w _ q hq hqe j (Nat.lt_succ_self _) r hr
    have he' : P.Arr w e := ⟨_,_,he⟩
    have ha' : P.Arr w a := ⟨_,_,ha⟩
    have hco := ih.before_co H h hw he' ha' (haq.trans hqe)
    exact hh.members ha ((H.prior hs hw h he' ha').mp hco)

theorem arrived (ih : P.EarlierCorrect shape G e) (H : P.Protocol shape G) (h : G.Admitted)
    (he : P.arr w m p e) : P.StepResult shape G w m e := by
  have he' : P.Arr w e := ⟨_,_,he⟩
  obtain ⟨z,hw⟩ := H.word w ⟨e,.inl he'⟩
  have hr := H.reading hw he'
  obtain ⟨s,hs⟩ := H.source hw h hr
  obtain ⟨k,S,hh⟩ := ih.history H h hw hr hs
  have hn : ¬Seen k S m p := by
    intro hseen
    obtain ⟨a,ha,has⟩ := hh.complete (H.bounds he) hseen
    have := H.unique ha he
    subst a
    exact h.wf.co_irrefl e ((H.prior hs hw h he' he').mpr has)
  have heq := Nat.le_antisymm (ih.lower H h hw he hs hh) (Nat.le_of_not_lt (fun hm => hn (.inl hm)))
  subst k
  obtain ⟨hdef,hpost⟩ := H.push hh h hw hs he (fun hmem => hn (.inr ⟨rfl,hmem⟩))
  exact ⟨by rw [Protocol.read hh h hw hr hs, Mode.state_phase], hdef, hpost⟩

theorem returned (ih : P.EarlierCorrect shape G q) (H : P.Protocol shape G) (h : G.Admitted)
    (hq : P.wait w m q) : P.WaitResult shape G w m q := by
  have hq' : P.Wait w q := ⟨_,hq⟩
  obtain ⟨z,hw⟩ := H.word w ⟨q,.inr hq'⟩
  have hr := H.waiting h hw hq'
  obtain ⟨s,hs⟩ := H.source hw h hr
  obtain ⟨k,S,hh⟩ := ih.history H h hw hr hs
  have hv := Protocol.read hh h hw hr hs
  have hv' : (G.rv q).phase = k := by rw [hv, Mode.state_phase]
  refine ⟨?_, by rw [hv']; exact H.reached hh h hw hq' hs⟩
  rw [hv']
  rcases H.test hq with ⟨hn,hc⟩ | ⟨hn,j,r,a,rfl,ha,hcause,hc⟩
  · have ha := hc.facts h
    have hans := ha.answers
    rw [hv] at hans
    apply EarlierGood.parity ((H.named w k).trans hn) hans
    match m with
    | 0 | 1 => omega
    | j+2 =>
      suffices j < k by omega
      obtain ⟨r,hr₀,hpo⟩ := H.floor hq hn
      have hw₀ : P.Wait w r := ⟨_,hr₀⟩
      obtain ⟨c₀,ret₀⟩ := H.returns h hw₀
      have hb : G.Before r q := .single (.inl (.inl ⟨.inl ret₀.blocks, hpo,
        .inr ⟨.inr (.inl (hc.object rfl)), .inr (.inl (fun w => w.2 ha.reads))⟩⟩))
      have hr' := H.waiting h hw hw₀
      obtain ⟨s₀,hs₀⟩ := H.source hw h hr'
      have ih₀ : P.EarlierCorrect shape G r := fun hx hi => ih (hx.trans hb) hi
      obtain ⟨k₀,S₀,hh₀⟩ := ih₀.history H h hw hr' hs₀
      have low := ((ih hb hr'.ni).wait hr₀).lower
      rw [Protocol.read hh₀ h hw hr' hs₀, Mode.state_phase] at low
      have a₀ : Blocking G r (.parity ((j+1) % 2 == 0)) := (H.test hr₀).elim (·.2) fun t => by rw [hn] at t; cases t.1
      have le := H.mono hs₀ hw h hr' hr (a₀.object rfl) (hc.object rfl) hpo hb hs
      apply H.full hh.seats
      intro p hp
      obtain ⟨a,ha',has⟩ := hh₀.complete hp (j := j) (.inl low)
      refine hh.members ha' ?_
      have hu : P.Arr w a := ⟨_,_,ha'⟩
      rcases le with rfl | le
      · exact has
      rcases has with rfl | has
      · exact .inr le
      · obtain ⟨l,hl⟩ := hw.byte
        refine .inr (h.wf.co_trans _ _ _ has le ⟨l, (hw.arr a hu l).mpr hl, ?_⟩)
        rcases hs.kind with rfl | hsa
        · exact hl
        · exact (hw.arr _ hsa l).mpr hl
  · have ha' : P.Arr w a := ⟨_,_,ha⟩
    have ret := hc.blocking.facts h
    have hne : a ≠ q := fun e => ret.readOnly (e ▸ H.write ha')
    have has := H.of_cause hs hw h hr ha' hne hcause
    have hbefore := (H.order hh h hw hr hs ha' has).1
    have hphase := ((ih hbefore (H.reading hw ha').ni).arr ha).phase
    have hans := ret.answers
    rw [hphase, hv] at hans
    rw [← H.named w k] at hn
    cases hmode : shape w k <;> simp [hmode,Mode.named,Mode.state,Cond.eval] at hn hans
    omega

end EarlierCorrect

/-- Simultaneously validate the labels of all updates and returned waits. -/
theorem Protocol.good (H : P.Protocol shape G) (h : G.Admitted) (e : E) : P.Correct shape G e := by
  refine Protocol.induct_before (P := P.Correct shape G) h H.finite ?_ e
  intro x ih
  have good : P.EarlierCorrect shape G x := fun {y} => ih y
  exact ⟨good.arrived H h, good.returned H h⟩

end Lachesis.Exec.Ring.Plan

import Kernels.MegaMoe.Ring2.History

/-!
# A single induction over every participating word

Induct on execution precedence (`Before`). At an update, a return path
through earlier waits supplies all seats of the preceding phase. These
must be coherence-earlier too: a reverse edge puts the current update in
an earlier update's history, a cycle. Uniqueness keeps the update's own
seat free. At a parity wait, one phase less than required is enough to
rule out a stale answer. At a CTA barrier the arrival belongs to the
wait's observed prefix, so the induction hypothesis identifies the phase
tested by the wait. There is no assumption that a phase ever completes.
-/

namespace Lachesis.Exec.Ring2

/-- Execution precedence is well founded among the finitely many non-initial events. -/
theorem before_induction {I : Ids} [I.One] {E : Type} {G : Exec I E}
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

namespace Plan

variable {I : Ids} [I.One] {E W : Type} {G : Exec I E} {P : Plan W E}
  {w : W} {a b q e s z : E} {m p j k : Nat} {S : Finset Nat}

structure Arrived (P : Plan W E) (G : Exec I E) (w : W) (m : Nat) (a : E) : Prop where
  phase : (G.rv a).phase = m
  defined : ∀ x ∈ G.acc? a, x.2.defined
  history : ∃ k S, P.History G w a k S

structure Returned (P : Plan W E) (G : Exec I E) (w : W) (m : Nat) (q : E) : Prop where
  lower : m ≤ (G.rv q).phase
  seen : P.Reached G w (G.rv q).phase q

theorem Returned.reached (hr : P.Returned G w m q) : P.Reached G w m q :=
  fun _ hj => hr.seen _ (lt_of_lt_of_le hj hr.lower)

structure Good (P : Plan W E) (G : Exec I E) (e : E) : Prop where
  arr : ∀ {w m p}, P.arr w m p e → P.Arrived G w m e
  wait : ∀ {w m}, P.wait w m e → P.Returned G w m e

def EarlierGood (P : Plan W E) (G : Exec I E) (e : E) : Prop :=
  ∀ {x}, G.Before x e → ¬G.IsInit x → P.Good G x

namespace EarlierGood

theorem earlier (ih : P.EarlierGood G e) (H : P.Rules G) (h : G.Admitted) : P.Earlier G e := by
  intro w m q hq hqe
  obtain ⟨_,hr⟩ := H.returns h (show P.Wait w q from ⟨m,hq⟩)
  exact ((ih hqe hr.ni).wait hq).reached

theorem history (ih : P.EarlierGood G e) (H : P.Rules G) (h : G.Admitted)
    (hw : P.Word G w z) (hr : Reading G z e) (hs : P.Source G w z e s) :
    ∃ m S, P.History G w s m S := by
  rcases hs.kind with rfl | ha
  · exact ⟨_, _, .initial H h hw⟩
  have h' := ih (hs.before hw hr ha).1 (H.reading hw ha).ni
  obtain ⟨_,_,ha⟩ := ha
  exact (h'.arr ha).history

theorem before_co (ih : P.EarlierGood G e) (H : P.Rules G) (h : G.Admitted)
    (hw : P.Word G w z) (he : P.Arr w e) (ha : P.Arr w a) (hb : G.Before a e) :
    G.co a e := by
  have hne : a ≠ e := by rintro rfl; exact h.time.1 _ hb
  apply (h.wf.co_total _ _ (H.write ha) (H.write he) (hw.overlap ha he) hne).resolve_right
  intro hco
  have h' := ih hb (H.reading hw ha).ni
  obtain ⟨_,_,ha⟩ := ha
  obtain ⟨_,_,hh⟩ := (h'.arr ha).history
  exact h.time.1 _ (hb.trans (hh.links he hco).1)

/-- Reuse provides a lower bound on the update's phase. -/
theorem lower (ih : P.EarlierGood G e) (H : P.Rules G) (h : G.Admitted)
    (hw : P.Word G w z) (he : P.arr w m p e) (hs : P.Source G w z e s)
    (hh : P.History G w s k S) : m ≤ k := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ j =>
    have hpast := ih.earlier H h
    obtain ⟨q,hq,hqe⟩ := H.reuse he hpast
    apply Nat.succ_le_of_lt
    apply hh.seats.full (H.valid w)
    intro r hr
    obtain ⟨a,ha,haq,_⟩ := hpast w _ q hq hqe j (Nat.lt_succ_self _) r hr
    have he' : P.Arr w e := ⟨_,_,he⟩
    have ha' : P.Arr w a := ⟨_,_,ha⟩
    have hco := ih.before_co H h hw he' ha' (haq.trans hqe)
    exact hh.members ha ((hs.prior H hw h he' ha').mp hco)

theorem arrived (ih : P.EarlierGood G e) (H : P.Rules G) (h : G.Admitted)
    (he : P.arr w m p e) : P.Arrived G w m e := by
  have he' : P.Arr w e := ⟨_,_,he⟩
  obtain ⟨z,hw⟩ := H.word w ⟨e,.inl he'⟩
  have hr := H.reading hw he'
  obtain ⟨s,hs⟩ := hw.source H h hr (earlier ih H h)
  obtain ⟨k,S,hh⟩ := ih.history H h hw hr hs
  have hn : ¬Seen k S m p := by
    intro hseen
    obtain ⟨a,ha,has⟩ := hh.complete (H.bounds he) hseen
    have := H.unique ha he
    subst a
    exact h.wf.co_irrefl e ((hs.prior H hw h he' he').mpr has)
  have heq := Nat.le_antisymm (ih.lower H h hw he hs hh) (Nat.le_of_not_lt (fun hm => hn (.inl hm)))
  subst k
  obtain ⟨hdef,hpost⟩ := hh.push H h hw hs he (fun hmem => hn (.inr ⟨rfl,hmem⟩))
  exact ⟨by rw [hh.read h hw hr hs, Mode.state_phase], hdef, hpost⟩

private theorem parity {d : Mode} (hn : d.named = false)
    (h : (Cond.parity (m % 2 == 0)).eval (d.state k S) = some true)
    (hf : m ≤ k+1) : m ≤ k := by
  cases d <;> simp [Mode.named, Mode.state, Cond.eval] at hn h
  all_goals split at h <;> omega

theorem returned (ih : P.EarlierGood G q) (H : P.Rules G) (h : G.Admitted)
    (hq : P.wait w m q) : P.Returned G w m q := by
  have hq' : P.Wait w q := ⟨_,hq⟩
  obtain ⟨z,hw⟩ := H.word w ⟨q,.inr hq'⟩
  have hr := H.waiting h hw hq'
  obtain ⟨s,hs⟩ := hw.source H h hr (earlier ih H h)
  obtain ⟨k,S,hh⟩ := ih.history H h hw hr hs
  have hv := hh.read h hw hr hs
  have hv' : (G.rv q).phase = k := by rw [hv, Mode.state_phase]
  refine ⟨?_, by rw [hv']; exact hh.reached H h hw hq' hs⟩
  rw [hv']
  rcases H.test hq with ⟨hn,hc⟩ | ⟨hn,j,r,a,rfl,ha,hcause,hc⟩
  · have ha := hc.returns h
    have hans := ha.answers
    rw [hv] at hans
    apply parity (((H.named w k).trans (H.named w m).symm).trans hn) hans
    match m with
    | 0 | 1 => omega
    | j+2 =>
      suffices j < k by omega
      obtain ⟨r,hr₀,hpo⟩ := H.floor hq hn
      have hw₀ : P.Wait w r := ⟨_,hr₀⟩
      obtain ⟨c₀,ret₀⟩ := H.returns h hw₀
      have hb : G.Before r q := .single (.inl (.inl ⟨.inl ret₀.blocks, hpo, .inr ⟨.inr (.inl (hc.obj rfl)), .inr (.inl fun hw => hw.2 ha.reads)⟩⟩))
      have hr' := H.waiting h hw hw₀
      have ih₀ : P.EarlierGood G r := fun hx hi => ih (hx.trans hb) hi
      obtain ⟨s₀,hs₀⟩ := hw.source H h hr' (earlier ih₀ H h)
      obtain ⟨k₀,S₀,hh₀⟩ := ih₀.history H h hw hr' hs₀
      have low := ((ih hb hr'.ni).wait hr₀).lower
      rw [hh₀.read h hw hr' hs₀, Mode.state_phase] at low
      have a₀ : Acquire G r (.parity ((j+1) % 2 == 0)) := (H.test hr₀).elim (·.2) fun t => by rw [(H.named w (j+1)).trans (H.named w (j+2)).symm, hn] at t; cases t.1
      have le := hs₀.mono H hw h hr' hr (a₀.obj rfl) (hc.obj rfl) hpo hb hs
      apply hh.seats.full (H.valid w)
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
    have ret := hc.returns h
    have hne : a ≠ q := fun e => ret.readOnly (e ▸ H.write ha')
    have has := hs.of_cause H hw h hr ha' hne hcause
    have hbefore := (hh.order H h hw hr hs ha' has).1
    have hphase := ((ih hbefore (H.reading hw ha').ni).arr ha).phase
    have hans := ret.answers
    rw [hphase, hv] at hans
    have hn := ((H.named w k).trans (H.named w (j+1)).symm).trans hn
    cases hmode : P.mode w k <;> simp [hmode,Mode.named,Mode.state,Cond.eval] at hn hans
    omega

end EarlierGood

/-- Simultaneously validate the labels of all updates and returned waits. -/
theorem Rules.good (H : P.Rules G) (h : G.Admitted) (e : E) : P.Good G e := by
  refine before_induction (P := P.Good G) h H.finite ?_ e
  intro x ih
  have good : P.EarlierGood G x := fun {y} => ih y
  exact ⟨good.arrived H h, good.returned H h⟩

#print axioms Rules.good

end Plan
end Lachesis.Exec.Ring2

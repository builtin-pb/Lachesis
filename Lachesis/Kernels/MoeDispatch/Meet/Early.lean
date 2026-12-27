import Kernels.MoeDispatch.Meet.Index

/-! # Agreement through an initial segment

To justify a read before describing the rest of a launch, it suffices
to know its first meetings. A short prefix ending before the read would
have to refuse one of precisely those meetings. -/

namespace Lachesis.Dispatch.Meet
open Front Warp

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {sites : Sites} {cap : Nat → Prop}

theorem unrestricted (present : ∀ t, H.Present t)
    (P : H.Prefix t (fun _ => True))
    (down : ∀ i j, i ≤ j → cap j → cap i)
    (plans : ∀ u : S.Thread, u.1.val = t.1.val →
      ∀ Q : H.Prefix u (fun _ => True), Scheduled sites cap Q)
    (hc : cap (P.state P.cut).meets) : P.cut = (H.runs t).length := by
  classical
  let path := fun u => Classical.choice (H.of_issued u (fun _ => True))
  let A := Function.update path t P
  have h := full (sites := sites) (allow := fun _ _ => True) A present
    (fun _ => checks_none) (fun u => (A u).agrees_none) t.1.val down
    (fun u hu => plans u hu (A u)) _ t rfl rfl
  rw [show A t = P from Function.update_self ..] at h
  exact h hc

variable {P : H.Prefix t (fun _ => True)}

theorem cut_offer (present : H.Present t) (short : P.cut < (H.runs t).length) :
    ¬Exited (S.prog.env t) (P.state P.cut) ∧
    ∃ l o a, MeetR (P.recd P.cut) l o a := by
  obtain ⟨l,o,a,hr⟩ := first_refusal present checks_none P.agrees_none short
  have hit : MeetR (refused l o a) l o a := ⟨0,0,rfl⟩
  obtain ⟨z,hz⟩ := P.suffix
  rw [List.drop_eq_getElem_cons short,(List.getElem?_eq_some_iff.mp hr).2] at hz
  obtain ⟨b,step,_⟩ := hz
  have live : ¬Exited (S.prog.env t) (P.state P.cut) := by
    intro dead
    rcases step with v|f
    · rw [Valid,show (S.prog.env t).code[_]? = none from dead] at v
      exact v
    · exact f.noStep.1 dead
  refine ⟨live,?_⟩
  rcases P.boundary _ hr with eq|⟨w,v⟩
  · rw [eq]; exact ⟨_,_,_,hit⟩
  obtain ⟨g,i,line,st⟩ := stepFacts v
  obtain ⟨mask,on_,_⟩ := st.meet _ _ _ hit
  obtain ⟨g',i',line',st'⟩ := stepFacts (P.toTrack.valid (i := P.cut) ⟨_,_,v⟩)
  obtain ⟨eg,ei⟩ := Prod.mk.inj (Option.some.inj (line'.symm.trans line))
  subst g i
  obtain ⟨o',ins',mv⟩ := st'.fires on_ mask
  exact ⟨_,_,_,mv⟩

theorem initial {rs : Actions} {n m pc : Nat} {b : Flow.Regs}
    (w : P.toTrack.Walk 0 n pc m b rs)
    (all : ∀ j < m, Found sites P n j)
    (zero : ∀ i, n ≤ i → i ≤ P.cut → m ≤ (P.state i).meets) :
    Scheduled sites (· < m) P := by
  intro i live hi hc l o a off
  have lt : i < n := lt_of_not_ge (fun h => Nat.not_lt_of_ge (zero _ h hi) hc)
  exact unique (P := P) (fun x h => (w.path.at_step (Nat.zero_le x) h).1)
    off lt (all _ hc) l o a off

theorem segment {rs : Actions} {n m pc : Nat} {b : Flow.Regs}
    (w : P.toTrack.Walk 0 n pc m b rs)
    (all : ∀ j < m, Found sites P n j) :
    Scheduled sites (· < m) P := by
  apply initial w all
  intro i lo hi
  rw [← w.here.mt]
  exact bound (P := P) (fun x _ h => P.running _ (h.trans_le hi)) lo

end Lachesis.Dispatch.Meet
#print axioms Lachesis.Dispatch.Meet.unrestricted

import Kernels.DeepSeekRouter.Cluster.Meet

/-! # Each cluster round has a separate arrival and wait

Both instructions rendezvous within the warp. The third stage uses the
cluster's round word, indexed by half of the current barrier counter. -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {S : Launches} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j pc m c W : Nat} {b : Regs} {rs : Events}

def arrive (t : S.Thread) (m pc round : Nat) (u : Told) : Record :=
  let env := S.prog.env t
  ⟨Dispatch.rendezvous (S := S) t m pc 0 u ++
    [[.acc ⟨[env.round round], .rmw (.strong (.relaxed,.release) .cluster)
      .rendezvousArrive none (u.own 2)⟩]],[]⟩

def wait (t : S.Thread) (m pc round : Nat) (u : Told) : Record :=
  let env := S.prog.env t
  ⟨Dispatch.rendezvous (S := S) t m pc 0 u ++
    [[.acc ⟨[env.round round], .read (.strong .acquire .cluster)
      (.wait (.reached env.cluSize)) (u.own 2)⟩]],[]⟩

namespace Segment

variable (q : Segment T i j pc m c b rs)
    (h : OfText (S.prog.env t) cluster.line 2254 W) (hp : Nat.blt pc 2254 = true)

include q h hp

private theorem clusterStep {op : Instr Reg}
    (hc : cluster.line pc = (none,op)) (hm : op.mask = some (.imm full))
    (rest : Told → List (List (Ev Location)))
    (step : ∀ u f, Instr.step (S.prog.env t) (T.state j) u f op =
      meetStep (S.prog.env t) (T.state j) op 0 false u f (rest u) (some {T.state j with clu := c+1}))
    (ha : allow ⟨Dispatch.rendezvous (S := S) t m pc 0 (offers pc 0) ++ rest (offers pc 0),[]⟩) :
    ∃ u, Segment T i (j+1) (pc+1) (m+1) (c+1) b
      (rs ++ [(j,⟨Dispatch.rendezvous (S := S) t m pc 0 u ++ rest u,[]⟩)]) := by
  let v := Dispatch.offer (T.state j) 0
  have ready : Instr.step (S.prog.env t) (T.state j) v .all op =
      some (⟨Dispatch.rendezvous (S := S) t m pc 0 v ++ rest v,[]⟩,
        {T.state j with meets := (T.state j).meets + 1, clu := c+1}.adv) := by
    rw [step,meetStep_some (by rw [hm]; rfl) (names_full hm)
      (by unfold v; rw [Dispatch.meet_offer]; rfl),maskAt_full hm,Dispatch.sync q.here.mt q.here.pc]
  have eq : v = offers pc 0 := by
    unfold v Dispatch.offer offers
    rw [q.here.pc]
  obtain ⟨u,f,hstep,good⟩ := Dispatch.picked T (q.here.fetch h hp hc) ready
    (readyMeet (rest := rest v) (u := v) (x := 0) (m := m) (pc := pc) rfl (by rw [eq]; exact ha))
  rw [step] at hstep
  rcases meetStep_cases hstep with ⟨_,eq,hz⟩|⟨_,eq,_⟩
  · rw [maskAt_full hm,Dispatch.sync q.here.mt q.here.pc] at eq
    refine ⟨u,⟨q.path.act (q.toWalk.active h hp) eq,?_⟩,?_⟩
    · rw [hz]
      exact ⟨q.here.next.pc,congrArg (·+1) q.here.mt,q.here.kn,trivial⟩
    · rw [hz]; rfl
  · exact (good.2.1 _ _ _ eq).elim

theorem arriveAt (hc : cluster.line pc = (none,.cluArrive .release)) (even : c%2 = 0)
    (ha : allow (arrive (S := S) t m pc (c/2) (offers pc 0))) :
    ∃ u, Segment T i (j+1) (pc+1) (m+1) (c+1) b
      (rs ++ [(j,arrive (S := S) t m pc (c/2) u)]) := by
  let env := S.prog.env t
  refine q.clusterStep h hp hc rfl (fun u =>
    [[.acc ⟨[env.round (c/2)], .rmw (.strong (.relaxed,.release) .cluster)
      .rendezvousArrive none (u.own 2)⟩]]) ?_ ha
  intro u f
  rw [Instr.step,q.phase,even]
  rfl

theorem waitAt (hc : cluster.line pc = (none,.cluWait)) (odd : c%2 = 1)
    (ha : allow (wait (S := S) t m pc (c/2) (offers pc 0))) :
    ∃ u, Segment T i (j+1) (pc+1) (m+1) (c+1) b
      (rs ++ [(j,wait (S := S) t m pc (c/2) u)]) := by
  let env := S.prog.env t
  refine q.clusterStep h hp hc rfl (fun u =>
    [[.acc ⟨[env.round (c/2)], .read (.strong .acquire .cluster)
      (.wait (.reached env.cluSize)) (u.own 2)⟩]]) ?_ ha
  intro u f
  rw [Instr.step,q.phase,odd]
  rfl

end Segment
end Lachesis.Router.Cluster

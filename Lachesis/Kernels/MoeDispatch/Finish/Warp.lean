import Kernels.MoeDispatch.Finish.Joined

/-! # Identify the warp barrier arrival

Its ordinal exceeds that of the shuffle. An arrival at that ordinal
therefore belongs to a winning lane and carries release semantics. -/

namespace Lachesis.Dispatch.Finish
open Front Warp Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {n j r z u b : Nat}
    (p : Send.Plan P j r n z u)

theorem pass_wait (hk : t.1.val/8%6 = 1) (hu : u < 32) (yes : p.last.bid.chosen) :
    (P.recd (passAt p.triggerAt n u)).own[1]? =
      some [.acc ⟨[(S.prog.env t).meet Lachesis.full (Send.beforeDone n u+1)],
        .read (.strong .acquire .cta) (.wait (.reached 32)) (p.last.warp.own 1)⟩] := by
  rw [Send.Plan.triggerAt,pass_at p.post.path hu yes]
  conv => rhs; rw [← peers (t:=t) H hk]
  rfl

theorem pass_info (pa : P.Aligned) (hu : u < 32)
    {a : H.E} {sm y o ins}
    (ev : H.X.ev a = .own t (t,b) 0
      (.acc ⟨[(S.prog.env t).meet Lachesis.full (Send.beforeDone n u+1)],
        .rmw sm .rendezvousArrive none y⟩))
    (off : ownAt H.runs t b 0 0 = some (.meet
      ((S.prog.env t).meet Lachesis.full (Send.beforeDone n u+1)) o ins)) :
    p.last.bid.chosen ∧ b = passAt p.triggerAt n u ∧ sm = .strong (.relaxed,.release) .cta := by
  have hb := pa.seen ev
  have h := hb.trans_le (P.upper p.walk)
  rw [ownAt,P.agree _ hb,Option.bind_some] at off
  have m : MeetR (P.recd b) ((S.prog.env t).meet Lachesis.full (Send.beforeDone n u+1)) o ins :=
    ⟨0,0,off⟩
  have lt := Meet.below p.walk h m
  rw [Meet.ordinal p.walk h m,Data.meetings,ite_eq_left hu] at lt
  have yes : p.last.bid.chosen := by
    by_contra no
    rw [ite_eq_right no] at lt
    exact Nat.lt_irrefl _ lt
  have eq : b = passAt p.triggerAt n u := by
    have lim : passAt p.triggerAt n u < p.endStep := (p.post.path.record (pass_mem p.last hu yes)).2.1
    refine Meet.equal p.walk h m lim (b:=Lachesis.full) (p:=⟨Site.passCount,0⟩) (y:=p.last.warp.ins) ⟨0,0,?_⟩
    rw [Send.Plan.triggerAt,pass_at p.post.path hu yes]
    rfl
  refine ⟨yes,eq,?_⟩
  obtain ⟨v,hv⟩ := P.own pa ev
  rw [eq,Send.Plan.triggerAt,pass_at p.post.path hu yes] at hv
  rcases v with _|_|v <;> simp [pass,rendezvous] at hv
  exact hv.1.symm

theorem pass_gpu (pa : P.Aligned) (lane : u = 0) (yes : p.last.bid.chosen)
    {a : H.E} {x : Ev Location}
    (ev : H.X.ev a = .own t (t,b) 0 x) (eq : b = passAt p.triggerAt n u)
    (plain : H.X.tcgen05 a = false) :
    ∃ gpu, H.X.ev gpu = .own t (t,shuffleAt p.triggerAt n 0+5) 0
      (.fence (.thread .acquire .gpu)) ∧ H.X.BasePath gpu a := by
  have lt : shuffleAt p.triggerAt n u+5 < b := by rw [eq,passAt,ite_eq_left lane]; omega
  obtain ⟨g,hg,po⟩ := Exchange.previous pa ev lt (k:=0) (x:=.fence (.thread .acquire .gpu))
    (by rw [Send.Plan.triggerAt,acquire_gpu_at p.post.path lane yes]; rfl)
  have ep := congrArg (fun v => shuffleAt p.triggerAt n v) lane
  rw [ep] at hg
  exact ⟨g,hg,
    (CausalPo.ordinary po (by simp [tcgen05,hg]) plain).base⟩

end Lachesis.Dispatch.Finish
#print axioms Lachesis.Dispatch.Finish.pass_info

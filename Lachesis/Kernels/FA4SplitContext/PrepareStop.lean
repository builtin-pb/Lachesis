import Kernels.FA4SplitContext.PrepareWaiting

/-! # The two kinds of pending wait

Warp waits stop in stage one, after the arrival at stage zero.
A CTA wait in stage three has both earlier arrivals. Neither
a refused meet nor the trailing failure of a shuffle can block. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {m n i j k : Nat}
  {x : Entry Location} {r : StepOut Location} {o : Access Location Empty .thread}

def WaitStage (t : S.Thread) (m k : Nat) (r : StepOut Location)
    (o : Access Location Empty .thread) : Prop :=
  (∃ v, (r.own[0]?).bind (·[1]?) = some (Ev.acc
    ⟨[(S.prog.env t).meet full m],.rmw .weak .rendezvousArrive none v⟩)) ∧
    ((k=1 ∧ ∃ v, o = ⟨[(S.prog.env t).meet full m],
      .read .weak (.wait (.reached ((S.prog.env t).peers full))) v⟩) ∨
    (k=3 ∧ ∃ v, r = Dispatch.barrier (S:=S) t m (site m) v))

private theorem stage_one {s : State} {u : Told} {v : Nat} {tail : List (List (Ev Location))}
    (hm : s.meets=m) (rec : r.own = syncEvs (S.prog.env t) s full v false u ++ tail)
    (hit : (r.own[k]?).bind (·[j]?) = some (Ev.acc o)) (block : o.op.blocks=true)
    (small : k < 2) : WaitStage (S:=S) t m k r o := by
  unfold WaitStage
  rw [rec] at hit
  rw [rec,← hm]
  refine ⟨⟨u.own 0,rfl⟩,.inl ?_⟩
  interval_cases k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv] at hit
  · subst o; contradiction
  · subst o; exact ⟨rfl,_,rfl⟩

private theorem impossible {s : State} {u : Told} {v : Nat}
    (eq : r = StepOut.fail ⟨[[meetEv (S.prog.env t) s full v u.ins]],[]⟩)
    (hit : (r.own[k]?).bind (·[j]?) = some (Ev.acc o)) : False := by
  subst r
  rcases k with _|_|k <;> cases j <;> simp [StepOut.fail,meetEv] at hit

theorem wait_stage (ht : t.1.val=0)
    (role : Role H t m x) (shape : x.shape m r) (one : x.meets=1)
    (hit : (r.own[k]?).bind (·[j]?) = some (Ev.acc o)) (block : o.op.blocks=true) :
    WaitStage (S:=S) t m k r o := by
  cases role with
  | plain zero => omega
  | shfl eq =>
    subst x
    obtain ⟨s,u,_,hm,h⟩ := shape
    rcases h with rfl|⟨rfl,_⟩|⟨eq,_⟩
    · apply stage_one (u:=u) (v:=operand c m (S.prog.env t).lane) (tail:=[]) hm rfl hit block
      rcases k with _|_|k <;> first | decide | simp [syncEvs] at hit
    · apply stage_one (u:=u) (v:=operand c m (S.prog.env t).lane) (tail:=[[.fail]]) hm rfl hit block
      rcases k with _|_|_|k <;> first | decide | (cases j <;> simp [syncEvs,StepOut.fail] at hit)
    exact (impossible (S:=S) (t:=t) (u:=u) eq hit).elim
  | bar eq =>
    subst x
    obtain ⟨s,u,hs,hm,h⟩ := shape
    rcases h with rfl|⟨eq,_⟩
    · by_cases small : k<2
      · exact stage_one (u:=u) (v:=0) (tail:=barEvs ((S.prog.env t).bar 0) (0,none)
          0 (S.prog.env t).ctaSize 1 true (u.own 2) (u.own 3)) hm rfl hit block small
      have three : k=3 := by
        rcases k with _|_|_|_|k <;> try omega
        · cases j <;> simp [syncEvs,barEvs] at hit
          subst o
          contradiction
        · simp [syncEvs,barEvs] at hit
      refine ⟨⟨u.own 0,by rw [←hm]; rfl⟩,.inr ⟨three,u,barrier_record H ht s u hs hm⟩⟩
    exact (impossible (S:=S) (t:=t) (u:=u) eq hit).elim

end Lachesis.FA4SplitContext.Prepare

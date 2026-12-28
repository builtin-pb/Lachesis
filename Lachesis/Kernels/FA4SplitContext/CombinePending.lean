import Kernels.FA4SplitContext.CombineReached

/-! # Only stages one and three can be pending

A cp.async group wait itself has no blocking access in Lachesis. Its
ordering effect is used in the copy proofs. Here we examine every
decoded access at a stalled record, including unsuccessful replies. -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {i j b k m n N M pc : Nat} {z : State}
  {xs : List (Entry Location)} {x : Entry Location} {P : Path H t xs z n}
  {r : Record} {o : Access Location Empty .thread}

def Pending (t : S.Thread) (m k : Nat) (r : Record) (o : Access Location Empty .thread) : Prop :=
  (∃ v, (r.own[0]?).bind (·[1]?) = some (Ev.acc
    ⟨[(S.prog.env t).meet full m],.rmw .weak .rendezvousArrive none v⟩)) ∧
    ((k=1 ∧ ∃ v, o = ⟨[(S.prog.env t).meet full m],
      .read .weak (.wait (.reached ((S.prog.env t).peers full))) v⟩) ∨
    (k=3 ∧ ∃ pc v, r = Dispatch.barrier (S:=S) t m pc v))

private theorem at_offer {v values}
    (shape : (offered (S.prog.env t) pc v values).shape m r)
    (hit : (r.own[k]?).bind (·[j]?) = some (Ev.acc o)) (block : o.op.blocks) :
    Pending t m k r o := by
  obtain ⟨s,u,_,rfl,h⟩ := shape
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩
  all_goals
    rcases k with _|_|_|k <;> rcases j with _|_|j <;>
      simp [StepOut.fail,syncEvs,meetEv] at hit
  all_goals subst o
  all_goals first | contradiction | exact ⟨⟨u.own 0,rfl⟩,.inl ⟨rfl,_,rfl⟩⟩

private theorem at_barrier (H : History c S p f a) (ht : t.1.val = 2)
    (shape : (barrier (S.prog.env t) pc).shape m r)
    (hit : (r.own[k]?).bind (·[j]?) = some (Ev.acc o)) (block : o.op.blocks) :
    Pending t m k r o := by
  obtain ⟨s,u,hs,rfl,h⟩ := shape
  rcases h with rfl|⟨rfl,_⟩
  all_goals
    rcases k with _|_|_|_|k <;> rcases j with _|_|j <;>
      simp [StepOut.fail,syncEvs,meetEv,barEvs] at hit
  all_goals subst o
  all_goals first | contradiction | exact ⟨⟨u.own 0,rfl⟩,.inl ⟨rfl,_,rfl⟩⟩ |
    exact ⟨⟨u.own 0,rfl⟩,.inr ⟨rfl,_,u,cta_record H ht s u hs rfl⟩⟩

private theorem not_blocked (quiet : ∀ a : Access Location Empty .thread,
    Ev.acc a ∈ r.own.flatten → a.op.blocks = false)
    (hit : (r.own[k]?).bind (·[j]?) = some (Ev.acc o)) (block : o.op.blocks) : False := by
  obtain ⟨_,hs,hj⟩ := Option.bind_eq_some_iff.mp hit
  have no := quiet o (List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)
  cases block.symm.trans no

set_option maxHeartbeats 1200000 in
theorem Role.wait_stage (role : Role H t i x) (ht : t.1.val = 2) (shape : x.shape m r)
    (hit : (r.own[k]?).bind (·[j]?) = some (Ev.acc o)) (block : o.op.blocks) :
    x.meets = 1 ∧ Pending t m k r o := by
  have stop : (∀ a : Access Location Empty .thread, Ev.acc a ∈ r.own.flatten →
      a.op.blocks = false) → False := fun no => not_blocked no hit block
  cases role with
  | log _ _ _ eq =>
    subst x
    obtain ⟨_,_,rfl⟩ := shape
    exact (stop (by simp [Op.blocks])).elim
  | out _ _ eq =>
    subst x
    obtain ⟨_,_,_,rfl⟩ := shape
    exact (stop (by simp [Op.blocks])).elim
  | usual role =>
    cases role with
    | shfl => exact ⟨rfl,at_offer shape hit block⟩
    | varied =>
      obtain ⟨_,_,s⟩ := shape
      exact ⟨rfl,at_offer s hit block⟩
    | sync => exact ⟨rfl,at_barrier H ht shape hit block⟩
    | start | grid | finish | close | wait | scalar =>
      cases shape
      exact (stop (by simp [Op.blocks])).elim
    | param | query | count | fetch | single =>
      obtain ⟨_,rfl⟩ := shape
      exact (stop (by simp [copiedBytes,Op.blocks])).elim
    | pair | double | result =>
      obtain ⟨_,_,rfl⟩ := shape
      exact (stop (by simp [Op.blocks])).elim

end Lachesis.FA4SplitContext.Combine

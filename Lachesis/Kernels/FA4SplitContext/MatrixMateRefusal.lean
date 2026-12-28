import Kernels.FA4SplitContext.MatrixMatched

/-! # An aligned load wait has a completion stage

The operand-free wait checks only the meeting site. Inspect a valid
step even when it occurs inside a failure record. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {r : Record} {s z : State}
  {i j m n pc addr q : Nat} {ins ys : Offers}
variable {l : Location}

private theorem enough (H : History c S p f a) (ht : t.1.val = 1)
    (line : lineAt q = (none,.tcWait false))
    (aligned : ∀ d o, ins d = some o → o.site = q)
    (step : Valid (S.prog.env t) s r z)
    (mark : (r.own[0]?).bind (·[0]?) = some (.meet l ⟨q,0⟩ ins)) :
    2 < r.own.length := by
  obtain ⟨_,_,_,facts⟩ := Warp.stepFacts step
  have eq : q = s.pc := (facts.meet _ _ _ ⟨0,0,mark⟩).2.2.2.1
  have code := (decoded_step H ht (.inl step)).2.1
  rw [← eq,line] at code
  have here : (S.prog.env t).code[s.pc]? = some (none,.tcWait false) := by rwa [← eq]
  obtain ⟨u,d,did⟩ := took here rfl step
  change meetStep (S.prog.env t) s (.tcWait false) 0 false u d
    [[.asyncWait (.tc false)]] (some s) = some (r,z) at did
  simp only [meetStep,Instr.mask,show s.val (S.prog.env t) (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,show full % 2^32 = full from rfl,
    show full.testBit (S.prog.env t).lane = true from Prepare.allLanes _,
    ↓reduceIte,Bool.and_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at did
  rw [← did.1] at mark ⊢
  cases good : MeetOk s u.ins
  · rw [good] at mark
    change some (meetEv (S.prog.env t) s full 0 u.ins) = some _ at mark
    have equal := (Ev.meet.inj (Option.some.inj mark)).2.2
    rw [equal] at good
    have ok : MeetOk s ins := by
      simp only [MeetOk,Offers.all,List.all_eq_true]
      intro k _
      cases at_ : ins k with
      | none => rfl
      | some x => simp [aligned k x at_,eq]
    rw [ok] at good; contradiction
  exact Nat.lt_succ_self 2

theorem not_refused (H : History c S p f a) (ht : t.1.val = 1)
    (line : lineAt q = (none,.tcWait false))
    (aligned : ∀ d o, ins d = some o → o.site = q)
    (hr : (H.runs t)[j]? = some (AllReduce.refused l ⟨q,0⟩ ins)) : False := by
  obtain ⟨_,run⟩ := H.issued.1 t
  obtain ⟨s,z,_,step,_⟩ := Dispatch.issues_at run hr
  generalize recd : AllReduce.refused l ⟨q,0⟩ ins = r at step
  have mark : (r.own[0]?).bind (·[0]?) = some (.meet l ⟨q,0⟩ ins) := by rw [← recd]; rfl
  have size : r.own.length = 2 := by rw [← recd]; rfl
  rcases step with step|failed
  · exact (Nat.ne_of_lt (enough H ht line aligned step mark)) size.symm
  cases failed with
  | error => contradiction
  | @unset _ _ r' _ _ _ _ _ _ valid _ =>
    simp only [StepOut.fail,List.length_append,List.length_cons,List.length_nil] at size
    have early : 0 < r'.own.length := by omega
    simp only [StepOut.fail,List.getElem?_append_left early] at mark
    have := enough H ht line aligned valid mark
    omega

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.not_refused

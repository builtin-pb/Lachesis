import Proofs.Snapshot.Shared.Project.Predict

/-!
# Predictable warp calls

Give a site, an operand when it is compared, and a witness that
the line can run. The comparison on the operands is optional for
such instructions as elections. Shuffles, register matrix loads
and stores and warp MMA require additional checks.
-/

namespace Lachesis.Project.Trace
open Flow Warp

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {a i p : Nat} {v : List Nat}

variable [DecidableEq L] {o : Instr Nat} {P : Offer → Prop}

def simpleMeeting (o : Instr Nat) : Bool :=
  o.mask.isSome && !needsLane o && !(o matches .ldmatrix .. | .stmatrix ..)

omit [DecidableEq L] in
private theorem all {ins : Offers} {f : Offer → Bool}
    (agree : ∀ l v, ins l = some v → P v)
    (sat : ∀ v, P v → f v) : ins.all f := by
  apply List.all_eq_true.mpr
  intro l _
  cases eq : ins l with
  | none => rfl
  | some v => exact sat _ (agree _ _ eq)

theorem responds (live : i < rs.length)
    (pc : (x.st i).pc = p)
    (site : e.code[p]? = some (none,o)) (simple : simpleMeeting o)
    (can : Ready e (x.st i))
    (say : ∀ v, (checkedI o → argOf e (x.st i) o = some v) → P ⟨p,v⟩)
    (hear : ∀ msg, P msg → msg.site = p ∧
      (checkedI o → argOf e (x.st i) o = some msg.arg)) :
    x.Responds i P := by
  rw [← pc] at site say hear
  have valid := can.valid (x.step (List.getElem?_eq_getElem live))
  obtain ⟨_,_,_,line,facts⟩ := stepFacts valid
  cases line.symm.trans site
  simp only [simpleMeeting,Bool.and_eq_true,Bool.not_eq_true'] at simple
  have mask := simple.1.1
  refine ⟨?_,?_⟩
  · intro clean
    have tick := facts.meets clean
    have atNext := facts.pc clean
    have next : nextPc e (x.st i) none o = some ((x.st i).pc + 1) := by
      cases o <;> first | rfl | contradiction
    have hit : meeting e.code (x.st i).pc := by simp [meeting,site,mask]
    simp only [Tick,hit,Bool.toNat_true,true_implies]
    exact ⟨by simpa [mask,Guard.eval] using tick,Option.some.inj (atNext.symm.trans next)⟩
  intro r msg ins row offer
  have eq := Option.some.inj (row.symm.trans (List.getElem?_eq_getElem live))
  subst r
  obtain ⟨_,_,_,spot,arg⟩ := facts.meet _ _ _ offer
  refine ⟨?_,?_⟩
  · cases msg
    simp only at spot
    rw [spot]
    exact say _ arg
  intro agree
  cases hf : (x.st (i+1)).fault with
  | false => rfl
  | true =>
    obtain ⟨_,_,v,ys,hsite,_,message,given,failed⟩ := step_fault valid hf
    cases hsite.symm.trans site
    have agree := agree _ _ message
    rcases failed with mis | bad | ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨⟨need,_⟩,_⟩
    · have ok : MeetOk (x.st i) ys := all agree (fun _ a => beq_iff_eq.mpr (hear _ a).1)
      exact Bool.noConfusion (mis.symm.trans ok)
    · have ok : ArgOk v ys :=
        all agree (fun _ a => beq_iff_eq.mpr
          (Option.some.inj (((hear _ a).2 bad.1).symm.trans (given bad.1))))
      exact (Bool.noConfusion (bad.2.symm.trans ok))
    · have no := simple.2; contradiction
    · have no := simple.2; contradiction
    · exact Bool.noConfusion (need.symm.trans simple.1.2)

end Lachesis.Project.Trace

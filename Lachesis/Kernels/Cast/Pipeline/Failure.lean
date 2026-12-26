import Proofs.Kit.Flow.Silent
import Proofs.Kit.Copy

/-! # Failures of the instructions in the script -/

namespace Lachesis.Pipeline
open Flow

/-- Outside the two full-warp operations, steps of these instructions cannot report a failure. -/
def plain : Instr Nat → Bool
  | .bar (.imm 0) (.imm 0) .sync | .cpBulk _ _ _ _ (.bytes _) _ none false => true
  | .shfl .down _ _ _ (.imm _) (.imm 31) (.imm m) => m == full
  | i => i.quiet

private theorem stray {p : Offer → Bool} {ins : Offers} (no : ins.all p = false) : ∃ q o, ins q = some o ∧ p o = false := by
  obtain ⟨q,-,hq⟩ := List.all_eq_false.mp no
  cases ho : ins q with
  | none => simp [ho] at hq
  | some o => exact ⟨q,o,ho,by simpa [ho] using hq⟩

/-- **How a rendezvous fails**: the lane meets one at another line or barrier, and leaves its meeting alone; or it waits
for all, and none has come where it reads. -/
theorem fault_cause {L : Type} [DecidableEq L] {e : Env Nat L} {s s' : State} {r : StepOut L} {g : Guard Nat} {i : Instr Nat}
    (code : e.code[s.pc]? = some (g,i)) (pl : plain i) (hv : Valid e s r s') (bad : r.fails = true) :
    (s'.pc = s.pc + 1 ∨ s'.pc = e.code.length) ∧ ∃ (x : Nat) (mt : Told), r.unit = [] ∧
      (r.own = [[meetEv e s full x mt.ins],[.fail]] ∧
        (∃ q o, mt.ins q = some o ∧ (o.site = s.pc → i = .bar (.imm 0) (.imm 0) .sync ∧ o.arg ≠ 0)) ∨
      r.own = syncEvs e s full x false mt ++ [[.fail]] ∧ ∃ q, mt.ins q = none) := by
  have ht : Took e s i r s' := by
    simp only [Valid,code] at hv
    obtain ⟨told,pick,hc⟩ := hv
    cases hg : g.eval e s with
    | none => simp [step,hg] at hc
    | some v =>
      cases v with
      | false => simp [step,hg] at hc; cases hc.1; cases bad
      | true => exact ⟨told,pick,by simpa [step,hg] using hc⟩
  obtain ⟨told,pick,hc⟩ := ht
  unfold plain at pl
  split at pl
  · have hc : meetStep e s (.bar (.imm 0) (.imm 0) .sync) 0 false told pick
        (barEvs (e.bar 0) (0,none) 0 e.ctaSize (weight e) true (told.own 2) (told.own 3))
        (some s) (ArgOk 0 told.ins) = some (r,s') := by
      simpa [Instr.step,TState.barId,TState.val,Env.barCount] using hc
    obtain ⟨-,hr,hpc⟩ := meetStep_read hc
    by_cases ok : (MeetOk s told.ins && ArgOk 0 told.ins) = true
    · simp only [ok,ite_true,Option.isSome_some] at hr
      subst r; cases bad
    simp only [ite_eq_right ok,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at hr
    subst r
    refine ⟨.inr (by rw [← hpc,ite_eq_right ok]; rfl),0,told,rfl,.inl ⟨rfl,?_⟩⟩
    rcases Bool.and_eq_false_iff.mp (Bool.not_eq_true _ |>.mp ok) with no|no <;> obtain ⟨q,o,hq,ne⟩ := stray no
    · exact ⟨q,o,hq,fun eq => absurd eq (by simpa using ne)⟩
    · exact ⟨q,o,hq,fun _ => ⟨rfl,by simpa using ne⟩⟩
  · obtain ⟨_,_,_,_,_,_,-,-,-,-,-,-,-,-,rfl,-⟩ := bulk_one hc (.inl ⟨_,rfl⟩)
    cases bad
  · obtain rfl := beq_iff_eq.mp pl
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at hc
    obtain ⟨x,-,_,-,_,-,hc⟩ := hc
    obtain ⟨-,hr,hpc⟩ := meetStep_read hc
    simp only [Bool.and_true] at hr hpc
    by_cases ok : MeetOk s told.ins = true
    · simp only [ok,ite_true] at hr hpc
      generalize hval : told.ins _ = v at hr hpc
      cases v with
      | some o => simp only [Option.map_some,Option.isSome_some,ite_true] at hr; subst r; cases bad
      | none =>
        simp only [Option.map_none,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at hr
        subst r
        exact ⟨.inl (by rw [← hpc]; rfl),x % 2^32,told,rfl,.inr ⟨rfl,_,hval⟩⟩
    · simp only [ite_eq_right ok,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at hr
      subst r
      obtain ⟨q,o,hq,ne⟩ := stray (Bool.not_eq_true _ |>.mp ok)
      exact ⟨.inl (by rw [← hpc,ite_eq_right ok]; rfl),x % 2^32,told,rfl,.inl ⟨rfl,q,o,hq,fun eq => absurd eq (by simpa using ne)⟩⟩
  · cases (hv.quiet code pl).symm.trans bad

end Lachesis.Pipeline

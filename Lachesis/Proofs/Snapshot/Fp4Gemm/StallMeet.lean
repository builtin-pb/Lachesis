import Proofs.Snapshot.Fp4Gemm.StallCut
import Proofs.Snapshot.Fp4Gemm.Defined

/-! # A stopped thread lacks a lane that is further behind

A thread stopped at a meeting of its warp waits for a lane that has not come there. That lane goes through the same places
(`same_beats`), so it is stopped at an earlier one. Before anything else a thread stopped at a line that meets has made its own
arrival there. -/
namespace Lachesis.Fp4
open Front Static Project Warp
open Flow (Term Valuation State Took)

section
variable {e : Env Nat Loc} {s z : State} {r : StepOut Loc}

/-- The calls that wait for more than their warp: the barrier's, the cluster's, and the allocator's. -/
def waitsMore : Instr Nat → Bool
  | .bar _ _ .sync | .cluWait | .alloc .. | .dealloc .. | .relinquish => true
  | _ => false

/-- The record of one of them begins with its warp's meeting, or is the offer of a failed one alone. -/
theorem heads_or {i : Instr Nat} (hi : waitsMore i) (run : Took e s i r z) (ok : s.fault = false) :
    (z.fault = false ∧ z.pc = s.pc + 1 ∧ ∃ x mt rest, r.own = syncEvs e s x false mt ++ rest) ∨
      z.fault = true ∧ ∃ x ins, r = ⟨[[meetEv e s x ins]],[]⟩ := by
  obtain ⟨c,step⟩ := run
  cases i <;> try contradiction
  case bar f =>
    cases f <;> try contradiction
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,_,h,step⟩ := step
    cases h
    rcases meetStep_cases step with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    exacts [.inl ⟨ok,rfl,_,_,_,rfl⟩,.inr ⟨rfl,_,_,rfl⟩]
  case cluWait =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,step⟩ := step
    rcases meetStep_cases step with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    exacts [.inl ⟨ok,rfl,_,_,_,rfl⟩,.inr ⟨rfl,_,_,rfl⟩]
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    cases_type* Exists And
    rename_i step
    obtain ⟨_,_,⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩⟩ := tcStep_cases step
    exacts [.inl ⟨ok,rfl,_,_,_,rfl⟩,.inr ⟨rfl,_,_,rfl⟩]

/-- If one of them touches anything, or waits, its meeting did not fail. -/
theorem heads_touch {i : Instr Nat} (hi : waitsMore i) (run : Took e s i r z) (ok : s.fault = false) {l : Loc} {w : Bool} (hit : Touch r l w) : z.fault = false := by
  rcases heads_or hi run ok with ⟨ok,_⟩ | ⟨_,x,ins,rfl⟩
  · exact ok
  rcases hit with ⟨hs,ha,_⟩ | ⟨hu,_⟩
  · cases List.mem_singleton.mp hs; simp [meetEv] at ha
  · cases hu

theorem heads {i : Instr Nat} (hi : waitsMore i) (run : Took e s i r z) (ok : s.fault = false) (wait : Blocks r) :
    z.fault = false ∧ z.pc = s.pc + 1 ∧ ∃ x mt rest, r.own = syncEvs e s x false mt ++ rest := by
  refine (heads_or hi run ok).resolve_right ?_
  rintro ⟨_,x,ins,rfl⟩
  simp [Blocks,meetEv] at wait

/-- The lines of these calls, and of the others that are not a warp's alone. -/
def moreLines : List Nat := [98,116,156,378,643,644,819,834,872,873,881]
def asks : List Nat := [238,338,347,356,365,374,455,464,637,724,879]
def quietLines : List Nat := [189,475,482,489,496,504,511,518,525,532,539,546,553]

theorem lines_only : onlyAt 0 885 (moreLines ++ asks ++ quietLines) program.body = true := by by_computation

theorem more_call {ℓ : KLaunch} {rank tid c i k p : Nat} {x : Nat → Nat} (hp : p ∈ moreLines) : waitsMore (call ℓ rank tid c i k x p) := by
  simp only [moreLines,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem plain_call {ℓ : KLaunch} {rank tid c i k p : Nat} {x : Nat → Nat} (hp : p ∈ asks ++ quietLines) :
    (call ℓ rank tid c i k x p).mask = none := by
  simp only [asks,quietLines,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hp
  iterate 23 (rcases hp with rfl | hp; · rfl)
  subst hp; rfl
end

namespace Halt
variable {ℓ : KLaunch} {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}
  (H : Halt C v live wins) {t t' : Thread ℓ} {i j k m q : Nat} {r r' : StepOut Loc} {c : Slot} {p : Spot}

include H

theorem at_ (hc : (tape t (wins t))[m]? = some c) (pr : Told v wins t m) : c.At ((ℓ.prog program).env t) ((v.run t).st m) :=
  at_slot H.host v t (wins t) hc pr

/-- The meetings a thread has passed are its tape's. -/
theorem clock (le : m ≤ live t) (inside : m ≤ (tape t (wins t)).length) (pr : Told v wins t m) : C.clock t m = tally (tape t (wins t)) m := by
  induction m with
  | zero => change ((C.tape t).st 0).meets = _; rw [(C.tape t).start]; rfl
  | succ m ih =>
    have prev : Told v wins t m := fun m' lt => pr m' (by omega)
    have hc := List.getElem?_eq_getElem (l := tape t (wins t)) (i := m) (by omega)
    obtain ⟨r,row,valid,ok,_⟩ := pr m (by omega) _ hc
    have one := (H.at_ hc prev).counts valid ok
    have here := ih (by omega) (by omega) prev
    rw [tally_succ hc,← here]
    rw [H.actual] at one
    exact one

/-- A thread stopped before the end of its tape waits, and stands at a slot. -/
theorem stands (lt : live t < (tape t (wins t)).length) (pr : Told v wins t (live t)) : C.Waiting t (live t) := by
  rcases (H.cut t).why with wait | ⟨len,out⟩
  · exact wait
  have at' := H.at_ (List.getElem?_eq_getElem lt) pr
  rw [← len,← H.actual] at out
  obtain ⟨_,_,body⟩ := at'
  exfalso
  split at body
  · obtain ⟨⟨r,z,valid⟩,_⟩ := body
    obtain ⟨_,_,_,site,_⟩ := stepFacts valid
    rw [out] at site; cases site
  · obtain ⟨_,_,⟨_,site,_⟩,_⟩ := body
    rw [out] at site; cases site

/-- A waiting thread stands at a slot with a call, and its record is what the table's call leaves. -/
theorem slot (wait : C.Waiting t (live t)) (pr : Told v wins t (live t)) :
    ∃ c r, (tape t (wins t))[live t]? = some c ∧ c.op.isSome ∧ (C.runs t)[live t]? = some r ∧ Blocks r ∧ ((v.run t).st (live t)).pc = c.spot.pc ∧
      Took ((ℓ.prog program).env t) ((v.run t).st (live t)) (callAt t c.spot (data ((v.run t).st (live t)))) r ((v.run t).st (live t+1)) := by
  have row := List.getElem?_eq_getElem (C.record wait)
  have blocks := C.blocks wait row
  obtain ⟨c,hc,op,pc,_,run⟩ := pr.slot H.reckoned H.host row (by intro e; rw [e] at blocks; simp [Blocks] at blocks)
  exact ⟨c,_,hc,op,row,blocks,pc,run⟩

/-- What a waiting thread waits for beside its warp: only at some lines. -/
theorem sorts (wait : C.Waiting t (live t)) : C.Joining t (live t) ∨ ((v.run t).st (live t)).pc ∈ moreLines ++ asks ++ quietLines := by
  have row := List.getElem?_eq_getElem (C.record wait)
  obtain ⟨_,g,o,site,_⟩ := stepFacts (H.valid row)
  have lt : ((v.run t).st (live t)).pc < 885 := by
    rw [size]; exact (List.getElem?_eq_some_iff.mp site).1
  exact ((H.cut t).pause (H.actual t) H.whole lines_only (Nat.zero_le _) lt).2

/-- A thread held by its warp stands at a meeting. -/
theorem joins (join : C.Joining t (live t)) (hc : (tape t (wins t))[live t]? = some c) (pr : Told v wins t (live t)) : c.meets := by
  obtain ⟨_,b,k,sm,w,_,ev⟩ := join
  obtain ⟨_,j,r',eq,row',st⟩ := C.events.upTo.own_at ev
  cases eq
  obtain ⟨pre,y,ord,mt,tail,shape,_⟩ := meet_word ((C.tape t).step row') st (List.mem_singleton_self _)
  have msg : MeetR r' (((ℓ.prog program).env t).meet (C.clock t (live t))) ⟨((C.tape t).st (live t)).pc,y⟩ mt.1 :=
    ⟨pre.length,0,by simp [shape,syncEvs,meetEv]⟩
  exact ((H.at_ hc pr).offers (H.valid row') msg).1

/-- A thread stopped where its warp meets has arrived there. -/
theorem early (wait : C.Waiting t (live t)) (pr : Told v wins t (live t)) (hc : (tape t (wins t))[live t]? = some c) (meets : c.meets) :
    Early C.X C.D t (.meet t.1 (t.2.val/32) (C.clock t (live t))) := by
  rcases H.sorts wait with join | line
  · exact join.1
  obtain ⟨c',r,hc',op,row,blocks,pc,run⟩ := H.slot wait pr
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have mask := (Slot.call_meets (call_line H.reckoned H.host (List.mem_of_getElem? hc) op ((v.run t).st (live t)))).trans meets
  rw [pc,List.append_assoc,List.mem_append] at line
  have more : c.spot.pc ∈ moreLines := line.resolve_right fun q => by
    rw [callAt,plain_call q] at mask; cases mask
  obtain ⟨_,_,x,mt,rest,own⟩ := heads (more_call more) run (H.clean le_rfl) blocks
  rw [H.actual] at own
  rcases C.met H.whole wait row own with join | ⟨early,_⟩
  · exact join.1
  · exact early

/-- A lane that has not arrived where a stopped lane of its warp has is stopped at an earlier place. -/
theorem lane_late (hc : (tape t (wins t))[live t]? = some c) (meets : c.meets) {s : Thread ℓ} (cta : s.1.val = t.1.val) (warp : s.2.val/32 = t.2.val/32)
    (good : ∀ s : Thread ℓ, s.1.val = t.1.val → s.2.val/32 = t.2.val/32 → ∀ m < live s, ∀ a : Slot, (tape s (wins s))[m]? = some a →
      a.spot < c.spot → a.Good (v.run s) m)
    (late : ¬Early C.X C.D s (.meet t.1 (t.2.val/32) (C.clock t (live t)))) :
    C.Waiting s (live s) ∧ ∃ a, (tape s (wins s))[live s]? = some a ∧ a.spot < c.spot := by
  obtain ⟨c',hc',spot,_⟩ := same_beats (win' := wins s) H.reckoned H.host cta.symm warp.symm _ _ (tally_at hc meets)
  obtain ⟨m',hm',tal,meets'⟩ := tally_find hc'
  have sorted := tape_sorted s (wins s)
  have inside := (List.getElem?_eq_some_iff.mp hm').1
  have pr {q : Nat} (le : q ≤ live s) (le' : q ≤ m') : Told v wins s q := fun m lt a ha =>
    good s cta warp m (by omega) a ha (spot ▸ (sorted_index sorted ha hm').1.mpr (by omega))
  have mine : C.clock t (live t) = tally (tape t (wins t)) (live t) := H.clock le_rfl (List.getElem?_eq_some_iff.mp hc).1.le fun m lt a ha =>
    good t rfl rfl m lt a ha ((sorted_index (tape_sorted t (wins t)) ha hc).1.mpr lt)
  rcases Nat.lt_trichotomy (live s) m' with lt | eq | gt
  · exact ⟨H.stands (by omega) (pr le_rfl lt.le),_,List.getElem?_eq_getElem (by omega),
      spot ▸ (sorted_index sorted (List.getElem?_eq_getElem (by omega)) hm').1.mpr lt⟩
  · subst eq
    have pr := pr le_rfl le_rfl
    have := H.early (H.stands inside pr) pr hm' meets'
    rw [H.clock le_rfl inside.le pr,tal,← mine,cta,warp] at this
    exact (late this).elim
  · have pr := pr gt.le le_rfl
    have at' := H.at_ hm' pr
    have row := List.getElem?_eq_getElem (gt.trans_le (H.cut s).bound)
    have one := at'.counts (H.valid row) (H.clean gt)
    have here := H.clock gt.le inside.le pr
    have up := Stall.mono (c := C) (t := s) (show m'+1 ≤ live s from gt) (H.cut s).bound
    rw [H.actual,meets'] at one
    have next : C.clock s (m'+1) = C.clock s m' + 1 := one
    have := (H.cut s).arrived (m := C.clock t (live t)) no_proxy (by omega)
    rw [cta,warp] at this
    exact (late this).elim

/-- **A thread that waits for its warp lacks a lane stopped at an earlier place.** -/
theorem lane_behind (join : C.Joining t (live t)) (hc : (tape t (wins t))[live t]? = some c)
    (good : ∀ s : Thread ℓ, s.1.val = t.1.val → s.2.val/32 = t.2.val/32 → ∀ m < live s, ∀ a : Slot, (tape s (wins s))[m]? = some a →
      a.spot < c.spot → a.Good (v.run s) m) :
    ∃ s : Thread ℓ, s.1.val = t.1.val ∧ C.Waiting s (live s) ∧ ∃ a, (tape s (wins s))[live s]? = some a ∧ a.spot < c.spot := by
  obtain ⟨s,cta,warp,late⟩ := join.lacks H.whole
  have cta := congrArg Fin.val cta
  have meets := H.joins join hc fun m lt a ha => good t rfl rfl m lt a ha ((sorted_index (tape_sorted t (wins t)) ha hc).1.mpr lt)
  exact ⟨s,cta,H.lane_late hc meets cta warp good late⟩

end Halt
end Lachesis.Fp4

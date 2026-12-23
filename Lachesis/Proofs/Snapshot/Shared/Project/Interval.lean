import Proofs.Snapshot.Shared.Project.Law
import Proofs.Kit.Barriers.Program.ResumeProof

/-!
# Carrying registers to a cut across an unexamined region

A checked interval can be entered only at its defining instruction.
Inside it, no line can overwrite the retained registers. This statement
also covers failed meetings and `Prog.Past`. A certificate does not
prescribe a path, the number of visits, or the values of branch guards.
-/

namespace Lachesis.Project

open Flow Warp

variable {L : Type} [DecidableEq L] {e : Env Nat L} {s z : State}
  {r : StepOut L} {g : Guard Nat} {i : Instr Nat}

/-- Include stuttering at a failed meeting, the past-step fall-through
and exit, in addition to the ordinary control-flow edges. -/
def Follows (len p q : Nat) (g : Guard Nat) (i : Instr Nat) : Prop :=
  q = p ∨ q = p+1 ∨ (q = len ∧ i = .exit) ∨ q ∈ succs p g i

private theorem valid_next (line : e.code[s.pc]? = some (g,i)) (v : Valid e s r z) :
    Follows e.code.length s.pc z.pc g i := by
  obtain ⟨_,_,_,site,facts⟩ := stepFacts v
  cases line.symm.trans site
  cases hf : z.fault with
  | true => exact .inl (by rw [fault_state v hf])
  | false =>
    have h := facts.pc hf
    unfold nextPc at h
    split at h
    · rename_i k _ _
      exact .inr (.inr (.inr (by simp [succs,Option.some.inj h]; split <;> simp)))
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨a,_,ha⟩ := h
      exact .inr (.inr (.inr (by simp only [succs]; split <;> simp [List.mem_of_getElem? ha])))
    · exact .inr (.inr (.inl ⟨(Option.some.inj h).symm,rfl⟩))
    · contradiction
    · exact .inr (.inl (Option.some.inj h).symm)
    · contradiction

theorem Issued.frame (issued : Issued e s r z) :
    ∃ g i, e.code[s.pc]? = some (g,i) ∧ Follows e.code.length s.pc z.pc g i ∧
      ∀ d ∉ Instr.dsts i, z.regs d = s.regs d := by
  rcases issued with v | ⟨no,_,past⟩
  · obtain ⟨_,g,i,line,f⟩ := stepFacts v
    refine ⟨g,i,line,valid_next line v,?_⟩
    cases hf : z.fault with
    | false => exact f.regs hf
    | true => rw [fault_state v hf]; exact fun _ _ => rfl
  cases line : e.code[s.pc]? with
  | none => exact (no.1 line).elim
  | some pair =>
    obtain ⟨g,i⟩ := pair
    refine ⟨g,i,rfl,?_,Barriers.past_regs line past⟩
    rcases past.2.1 with h | ⟨a,r,b,he,v,h⟩
    · exact .inr (.inl h)
    rw [h,← he]
    exact valid_next (by rwa [he]) v

/-- `first = 0` selects the initial register file. Otherwise the source
of the carried values is the post-state of PC `first - 1`. -/
structure Interval where
  first : Nat
  last : Nat
  keep : List Nat

namespace Interval

def Inside (a : Interval) (p : Nat) := a.first ≤ p ∧ p ≤ a.last
instance (a : Interval) (p : Nat) : Decidable (a.Inside p) := by unfold Inside; infer_instance

def test (a : Interval) (p : Nat) (g : Guard Nat) (i : Instr Nat) : Bool :=
  if p+1 = a.first then true
  else if a.Inside p then a.keep.all (fun d => !(Instr.dsts i).contains d)
  else decide (¬ a.Inside (p+1)) && (succs p g i).all (fun q => decide (¬a.Inside q))

def check (a : Interval) (code : List Line) : Bool :=
  decide (a.last < code.length) && code.zipIdx.all fun ⟨(g,i),p⟩ => a.test p g i

variable {rs : List (StepOut L)} (a : Interval) (x : Trace e rs) {j : Nat}

theorem origin (cert : a.check e.code) (start : (x.st 0).pc = 0)
    (le : j ≤ rs.length) (hit : a.Inside (x.st j).pc) :
    ∃ k, k ≤ j ∧ ((k = 0 ∧ a.first = 0) ∨
      ∃ i, k = i+1 ∧ (x.st i).pc+1 = a.first ∧ a.Inside (x.st k).pc) ∧
      ∀ d ∈ a.keep, (x.st j).regs d = (x.st k).regs d := by
  obtain ⟨lim,checked⟩ := Bool.and_eq_true_iff.mp cert
  have small := of_decide_eq_true lim
  induction j with
  | zero =>
    have := hit.1
    exact ⟨0,le_rfl,.inl ⟨rfl,by omega⟩,fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨g,i,line,follow,frame⟩ := Issued.frame (x.step (List.getElem?_eq_getElem
      (show j < rs.length from le)))
    have ok := List.all_eq_true.mp checked ((g,i),(x.st j).pc) (List.mk_mem_zipIdx_iff_getElem?.2 line)
    change a.test (x.st j).pc g i = true at ok
    by_cases source : (x.st j).pc+1 = a.first
    · exact ⟨_,le_rfl,.inr ⟨j,rfl,source,hit⟩,fun _ _ => rfl⟩
    simp only [test,ite_eq_right source] at ok
    by_cases prev : a.Inside (x.st j).pc
    · rw [ite_eq_left prev] at ok
      obtain ⟨k,hk,why,eq⟩ := ih (by omega) prev
      refine ⟨k,by omega,why,fun d hd => (frame d ?_).trans (eq _ hd)⟩
      simpa using List.all_eq_true.mp ok d hd
    rw [ite_eq_right prev,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at ok
    rcases follow with he | he | ⟨he,_⟩ | hm
    · exact (prev (he ▸ hit)).elim
    · exact (ok.1 (he ▸ hit)).elim
    · have := hit.2
      omega
    exact ((of_decide_eq_true (ok.2 _ hm)) hit).elim

theorem initial {d p : Nat} (cert : check ⟨0,p,[d]⟩ e.code) (start : x.st 0 = e.start)
    (entry : e.entry = 0) (le : j ≤ rs.length) (hit : (x.st j).pc ≤ p) :
    (x.st j).regs d = e.initial d := by
  obtain ⟨k,_,why,eq⟩ := origin _ x cert (by rw [start]; exact entry) le ⟨Nat.zero_le _,hit⟩
  rcases why with ⟨rfl,_⟩ | ⟨_,_,bad,_⟩
  · rw [eq d List.mem_cons_self,start]; rfl
  cases bad

theorem source {p q : Nat} {ds : List Nat} (cert : check ⟨p+1,q,ds⟩ e.code)
    (start : (x.st 0).pc = 0) (le : j ≤ rs.length) (lo : p < (x.st j).pc) (hi : (x.st j).pc ≤ q) :
    ∃ i, i < j ∧ (x.st i).pc = p ∧ (x.st (i+1)).pc ∈ Set.Icc (p+1) q ∧
      ∀ d ∈ ds, (x.st j).regs d = (x.st (i+1)).regs d := by
  obtain ⟨k,hk,why,eq⟩ := origin _ x cert start le ⟨lo,hi⟩
  rcases why with ⟨_,bad⟩ | ⟨i,rfl,hp,hq⟩
  · cases bad
  exact ⟨i,hk,Nat.succ.inj hp,hq,eq⟩

end Interval

end Lachesis.Project

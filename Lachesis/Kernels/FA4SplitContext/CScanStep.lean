import Kernels.FA4SplitContext.CScanEntry
import Kernels.FA4SplitContext.PrepareVisible

/-! # Before any combine write the parameter registers are known

No assumption about the later branch conditions is needed. Step over
the stream-start wait and its jump, then the nineteen parameter lines
using their actual visible return values, even in an issued prefix.
-/

namespace Lachesis.FA4SplitContext.CScan
open Front Flow Prepare Exec

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {i k j pc : Nat} {event : Ev (Option Nat × Loc)} {regs : Regs}

def AtStep (H : History c S p f a) (t : S.Thread) (i j pc : Nat) (regs : Regs) :=
  ∃ s z, At (fun _ => True) s pc 0 regs ∧ j ≤ i ∧ Issues (S.prog.env t) s ((H.runs t).drop j) z

variable (H : History c S p f a) {w : H.E}
  (ev : H.X.ev w = .own t (t,i) k event) (writes : H.X.Writes w)
include H ev writes

theorem earlier {op : Instr Reg} {pc' : Nat} {after : Regs}
    (at_ : AtStep H t i j pc regs)
    (line : (S.prog.env t).code[pc]? = some (none,op))
    (can : ∀ s, Can (S.prog.env t) s op)
    (did : ∀ s r z, At (fun _ => True) s pc 0 regs → Took (S.prog.env t) s op r z →
      (∀ b, Ev.acc b ∈ r.own.flatten → ¬b.op.writes) ∧
      (H.Visible t j r → At (fun _ => True) z pc' 0 after)) :
    AtStep H t i (j+1) pc' after := by
  obtain ⟨s,z,state,le,run⟩ := at_
  obtain ⟨i',l,eq,hx⟩ := H.own ev
  have idx : i' = i := (Prod.mk.inj eq.symm).2
  subst i'
  obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp hx
  have bound := le.trans_lt (List.getElem?_eq_some_iff.mp hr).1
  have recd := List.getElem?_eq_getElem bound
  rw [List.drop_eq_getElem_cons bound] at run
  obtain ⟨s',step,rest⟩ := run
  have fetch : (S.prog.env t).code[s.pc]? = some (none,op) := state.pc.symm ▸ line
  have valid : Valid (S.prog.env t) s (H.runs t)[j] s' := by
    rcases step with v|fail
    · exact v
    obtain ⟨r,z,hv⟩ := (can s).valid fetch rfl
    exact (fail.noStep.2 _ _ hv).elim
  obtain ⟨no,next⟩ := did _ _ _ state (took fetch rfl valid)
  have lt : j < i := by
    rcases le.eq_or_lt with eq | lt
    · subst j
      cases Option.some.inj (hr.symm.trans recd)
      obtain ⟨st,hs,he⟩ := Option.bind_eq_some_iff.mp he
      have mem := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? he⟩
      cases event <;> simp [Writes,acc?,ev,Warp.writes_mapR] at writes
      exact (no _ mem writes).elim
    exact lt
  exact ⟨_,_,next (H.visible_before ev lt recd),lt,rest⟩

theorem cursor (ht : t.1.val = 2) : AtStep H t i 2 0 (initial t.2.2.val t.2.1.val) := by
  have start : AtStep H t i 0 567 (initial t.2.2.val t.2.1.val) := by
    obtain ⟨z,run⟩ := H.issued.1 t
    exact ⟨_,_,beginAt H ht,Nat.zero_le _,run⟩
  have next : AtStep H t i 1 568 (initial t.2.2.val t.2.1.val) := by
    refine earlier H ev writes (op:=.asyncWait .start) start
      ((lateText H ht).code (pc:=567) rfl) (fun _ => ⟨.all,.all,_,_,rfl⟩) ?_
    rintro s r z hs ⟨_,_,step⟩
    cases step
    exact ⟨by simp,fun _ => hs.next⟩
  refine earlier H ev writes (op:=.bra 0) next
    ((lateText H ht).code (pc:=568) rfl) (fun _ => ⟨.all,.all,_,_,rfl⟩) ?_
  rintro s r z hs ⟨_,_,step⟩
  cases step
  exact ⟨by simp,fun _ => ⟨rfl,hs.mt,hs.kn,trivial⟩⟩

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.cursor

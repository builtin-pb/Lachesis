import Kernels.SpeculativeTree.Arrival
import Kernels.MoeDispatch.Private.Instruction

/-! # Classification of every access, including after failed continuations

The Dispatch proof covers all the ordinary instructions. Redux creates
only a meeting and is handled identically to its warp votes. -/

namespace Lachesis.SpeculativeTree.Private
open Front
export Dispatch.Private (Plain Shape)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  {r : Record} {s z : TState Reg}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
private theorem body (d : KDecoded) (hd : d ∈ programs) :
    d.body.all (fun p => Dispatch.Private.check p.2) = true := by
  simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl <;> decide +kernel

theorem line (H : History S programs n calls) {j : Nat} {g i}
    (hl : (S.prog.env t).code[j]? = some (g,i)) : Dispatch.Private.check i := by
  have h := List.mem_of_getElem? hl
  obtain ⟨κ,c,u⟩ := t
  have good := List.all_eq_true.mp (body _ (H.accepts.2.1 _ (List.getElem_mem κ.isLt)).1)
  simp only [Launches.prog] at h
  split at h
  · exact good (g,i) h
  rcases List.mem_append.mp h with h|h
  · exact good (g,i) h
  simp at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

variable (H : History S programs n calls)
include H

open private Regular source warp from Kernels.MoeDispatch.Private.Instruction in
private theorem valid (hv : Valid (S.prog.env t) s r z) : Regular (S := S) t r := by
  unfold Valid at hv
  split at hv
  next g i hl =>
    rcases post_of_step hv with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
    · rcases Meet.line H hl with hbar|other|other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hbar
        rw [Dispatch.Bar.step (S.prog.env t)] at h
        split at h <;> cases h <;>
          simp [Regular,Dispatch.Bar.arrival,Dispatch.Bar.failed,barEvs,syncEvs,meetEv]
        exact ⟨.inr (.inr ⟨_,_,rfl⟩),.inr (.inr ⟨_,_,rfl⟩),.inr (.inl rfl),.inr (.inl rfl)⟩
      · exact source other (line H hl) h
      · cases i <;> cases other
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨_,_,h⟩ := h
        exact warp h
    · simp [Regular]
  next => contradiction

open private Regular failed from Kernels.MoeDispatch.Private.Instruction in
theorem access {i k j : Nat} {a : Access Location Empty .thread}
    (h : ownAt H.runs t i k j = some (.acc a)) : Shape (S := S) t a := by
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp hit
  have all : Regular (S := S) t r := by
    obtain ⟨_,hz⟩ := H.issued.1 t
    obtain ⟨_,_,_,step,_⟩ := issues_at hz hr
    rcases step with v|f
    · exact valid H v
    cases f with
    | error => simp [Regular,StepOut.fail]
    | unset _ _ _ v _ => exact failed (valid H v)
  exact all st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? ha)

end Lachesis.SpeculativeTree.Private
#print axioms Lachesis.SpeculativeTree.Private.access

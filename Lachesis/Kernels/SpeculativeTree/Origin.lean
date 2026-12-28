import Kernels.SpeculativeTree.Buffer
import Kernels.SpeculativeTree.Sites
import Kernels.MoeDispatch.Meet.Origin

/-! # Every rendezvous word comes from its own warp instruction

Use the Dispatch classification, adding the one missing instruction
family, redux. The same classification handles a failed continuation. -/
namespace Lachesis.SpeculativeTree

namespace History
export Dispatch.History (env_tid meet bar)
end History

namespace Meet
open Front
export Dispatch.Meet (Origin)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {t : S.Thread} {s z : TState Reg} {r : Record}

def extra : Instr Reg → Bool
  | .redux .. => true
  | _ => false

private def check : Guard Reg × Instr Reg → Bool
  | (none,.bar (.imm 0) (.imm 0) .sync) => true
  | (_,i) => Dispatch.Bar.ordinary i || extra i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
private theorem body (d : KDecoded) (hd : d ∈ programs) : d.body.all check = true := by
  simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl <;> decide +kernel

theorem line (H : History S programs n calls) {j : Nat} {g i}
    (hl : (S.prog.env t).code[j]? = some (g,i)) :
    (g,i) = (none,.bar (.imm 0) (.imm 0) .sync) ∨
    Dispatch.Bar.ordinary i = true ∨ extra i = true := by
  have mem : (g,i) ∈ S.launches[t.1].d.body ∨ i = .asyncWait .start ∨ i = .bra 0 := by
    have h := List.mem_of_getElem? hl
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog] at h
    split at h
    · exact .inl h
    simp only [startAfter,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    tauto
  rcases mem with hm|rfl|rfl
  · have hi := List.all_eq_true.mp (body _ (H.accepts.2.1 _ (List.getElem_mem t.1.isLt)).1) (g,i) hm
    unfold check at hi
    split at hi
    · left; assumption
    · right; simp only [Bool.or_eq_true] at hi; grind only
  · exact .inr (.inl rfl)
  · exact .inr (.inl rfl)

private theorem located (h : Dispatch.Bar.Located (S := S) t r) : Origin (S := S) t r := by
  intro k j a at_ o c w μ m hit
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨sp,b,n,loc⟩ := h.2 st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx) _ hit
  rw [History.locate] at loc
  obtain ⟨l,hl,he⟩ := Option.map_eq_some_iff.mp loc
  exact ((Warp.locate_np (ℓ := S.launches[t.1].ℓ) (d := S.launches[t.1].d) t.2 hl).1
    c w μ m (Prod.mk.inj he).2).elim

variable (H : History S programs n calls)
include H

open private sync unsupported warp from Kernels.MoeDispatch.Meet.Origin in

private theorem valid (hv : Valid (S.prog.env t) s r z) : Origin (S := S) t r := by
  unfold Valid at hv
  split at hv
  next g i hl =>
    rcases post_of_step hv with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
    · rcases line H hl with hbar|other|other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hbar
        rw [Dispatch.Bar.step (S.prog.env t)] at h
        split at h
        · cases h
          unfold Dispatch.Bar.arrival
          apply sync
          intro st hs e he
          simp [barEvs] at hs
          rcases hs with rfl|rfl <;> cases List.mem_singleton.mp he <;> simp [Ev.fp,History.bar]
        · cases h
          unfold Dispatch.Bar.failed
          apply unsupported
          simp
      · rcases Dispatch.Bar.source other h with loc|⟨_,_,_,v⟩
        · exact located loc
        · exact warp v
      · cases i <;> cases other
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
        obtain ⟨_,_,h⟩ := h
        exact warp h
    · apply unsupported; simp
  next => contradiction

open private unsupported from Kernels.MoeDispatch.Meet.Origin in
theorem origin {i : Nat} (hr : (H.runs t)[i]? = some r) : Origin (S := S) t r := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := issues_at hz hr
  rcases step with v|f
  · exact valid H v
  cases f with
  | error => apply Dispatch.Meet.Origin.failed; apply unsupported; simp
  | unset _ _ _ v _ => exact Dispatch.Meet.Origin.failed (valid H v)

end Meet
end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.Meet.origin

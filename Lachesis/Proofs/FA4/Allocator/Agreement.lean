import Proofs.FA4.Allocator.Slot
import Proofs.FA4.Warp.Faults

/-! # Agreement of the deallocation addresses

Before admission, the lanes can offer different choices for the
shared slot. Admission makes each such choice zero, even on prefixes.
The offer is the pair encoded by the allocator instruction.
-/

namespace Lachesis.FA4.Allocator.Context

open Lachesis.Front Lachesis.Warp

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {d : KDecoded} {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {i k j pc : Nat} {l : Loc} {o : Offer} {ins : Offers}
  {s : TState Reg} {g : Guard Reg} {a n : Src Reg}

private def freeLine : Instr Reg → Bool
  | .dealloc .. => true
  | _ => false

theorem free_pc (hd : decodeKernelText text = .ok d)
    (h : d.body[pc]? = some (g,.dealloc a n)) : pc = 1110 := by
  have he : (decodeKernelText text).toOption.map (fun d => d.body.zipIdx.all fun x =>
      !freeLine x.1.2 || x.2 == 1110) = some true := by native_decide
  rw [hd] at he
  replace he := List.all_eq_true.mp (Option.some.inj he) _ (List.mk_mem_zipIdx_iff_getElem?.mpr h)
  simpa [freeLine] using he

variable (H : Context d f G) (P : ProgressPoints d f)
include H P

theorem address (ho : ownAt runs t i k j = some (.meet l o ins))
    (hp : o.site = 1110) : o.arg = Nat.pair 512 0 := by
  obtain ⟨r,hr,hm⟩ := Option.bind_eq_some_iff.mp ho
  obtain ⟨_,_,x,hb,h⟩ := H.trace.free hr ((P.sites ho).trans hp)
  obtain rfl := H.zero hb
  rcases h with ⟨s,mt,w,z,rfl⟩ | ⟨⟨_,_,rfl⟩,_⟩
  · split at hm <;> rcases k with _ | _ | _ | k <;> rcases j with _ | _ | j <;>
      simp [syncEvs,meetEv] at hm
    all_goals obtain ⟨_,rfl,_⟩ := hm; rfl
  · cases k <;> cases j <;> simp at hm
    obtain ⟨_,rfl,_⟩ := hm
    rfl

theorem free_agrees (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) : FreeAgrees ℓ d runs := by
  intro t i k j u i' k' j' l o o' ins ins' g a n h h' hcode
  obtain ⟨_,_,_,_,C,hw⟩ := warp_facts hd
  have hp := free_pc hd hcode
  have hP : Warp.Inputs ℓ d runs := warp_inputs hd hc hr H.events H.admitted
  have hh := (meet_sites hw (warp_block hd hc) hr hP h h').1
  rw [H.address P h hp,H.address P h' (hh.symm.trans hp)]

theorem no_fault (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs)
    (hs : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s) : s.fault = false := by
  obtain ⟨_,_,_,_,C,hw⟩ := warp_facts hd
  exact Warp.no_fault hw (warp_block hd hc) H.full hr (warp_inputs hd hc hr H.events H.admitted)
    H.events H.admitted (H.free_agrees P hd hc hr) hs

end Lachesis.FA4.Allocator.Context

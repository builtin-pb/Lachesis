import Proofs.Snapshot.Fp8Cast.Decode.Body
import Proofs.Snapshot.Fp8Cast.Launch
import Proofs.Kit.Realizable

/-! # The claim, from safety

A launch the contract admits is fit to run to completion once it is safe, and the contract admits three
launches (`Target.examples`, here by the kernel's own reduction). -/

namespace Lachesis.Cast
open Front Exist PlacedMaps

variable {ℓ : KLaunch}

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- No line copies a tensor map or a tile. -/
theorem no_tiles : mapsAt [] [] program := by by_reduction

/-- Each `bar` names a literal count and reduces nothing. -/
theorem counts : program.body.all fun p => match p.2 with
    | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive) | _ => true := by by_reduction

theorem size (q : Var) (hq : q ∈ program.params) : q.size = 8 := by
  have := List.mem_map_of_mem (f := fun v : Var => (v.base,v.size,v.align)) hq
  rw [param_layout] at this
  simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at this
  omega

/-- The launch places no tensor map: no parameter holds one's 128 bytes. -/
theorem Host.maps (h : Host ℓ) : ℓ.maps = [] := by
  obtain ⟨-,-,-,-,-,-,-,-,maps,-⟩ := h.admits
  refine List.eq_nil_iff_forall_not_mem.mpr fun p hp => ?_
  obtain ⟨-,⟨q,n,mem,lo,hi,-⟩,-⟩ := maps p hp
  have := size q (List.of_mem_zip mem).1
  omega

/-- Every launch of the host's is fit: a complete run exists if it is safe. -/
theorem fit (h : Host ℓ) : Fit (ℓ.prog program) :=
  fit_of_decoded decoded_program h.cluster single.1 (counts_of_immediate counts) (syncs_of_immediate counts)
    (by simp [Realizable.Elements,h.maps]) (of_mapsAt no_tiles (by simp))

/-- An address below the shared window names no variable's byte. -/
theorem low {dyn c t n : Nat} {C : Clusters} (h : n < sharedGeneric) :
    (program.vars dyn).locateIn C c t .generic 1 n = none := by
  have lt : sharedGeneric < localGeneric := by decide
  simp only [Vars.locateIn_generic,show ¬sharedGeneric ≤ n by omega,show ¬localGeneric ≤ n by omega,false_and,ite_false,
    program.vars_locate _ (sp := .global) (by decide),
    KDecoded.locate_none others (fun q hq => by simpa using (List.mem_filter.mp hq).2) (sp := .global) (by decide) (by decide)]

/-- **The contract admits three of the framework's launches.** -/
theorem admitted : ∀ s ∈ [(2^26,2^38,0,0),(28672*8192,2^38,2^39,one),(16384,0,0,0)],
    Contract (launch s.1 s.2.1 s.2.2.1 s.2.2.2) program := by
  have len : program.params.length = 7 := by simpa using congrArg List.length param_layout
  intro s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl <;> dsimp only <;>
  · refine ⟨⟨by decide,by decide,by rw [len]; rfl,fun p x h => ?_,by decide,launch_disjoint (by decide),
      fun A hA _ _ _ _ hi => low (hi.trans_le ((by decide : ∀ A ∈ (launch _ _ _ _).allocs,A.base + A.size ≤ sharedGeneric) A hA)),
      by decide,fun p hp => by simp [launch] at hp,by rw [dirs,single.1]; decide⟩,
      rfl,rfl,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      fun p hp => ?_,fun _ p hp => ?_,fun p hp => ?_,by decide,by decide⟩
    · rw [size p (List.of_mem_zip h).1]
      exact (by decide : ∀ x ∈ (launch _ _ _ _).args,x < 256^8) x (List.of_mem_zip h).2
    · obtain ⟨A,hA,h,hi⟩ := launch_read (List.mem_append_left _ (List.mem_append_right _ hp))
      exact fun j hj => (launch_buffer (by decide) hA h j hj).2 hi
    · obtain ⟨A,hA,h,hi⟩ := launch_read hp
      exact fun j hj => (launch_buffer (by decide) hA h j hj).2 hi
    · obtain ⟨A,hA,h⟩ := launch_written hp
      exact fun j hj => (launch_buffer (d := program) (by decide) hA h j hj).1

/-- **The claim, from safety**: a safe launch has a complete run. -/
theorem claim (safe : ∀ ℓ, Host ℓ → (ℓ.prog program).Safe) : KernelClaim text Contract :=
  ⟨program,decoded_program,rfl,⟨_,admitted _ (.head _)⟩,fun ℓ h =>
    ⟨safe ℓ (host h),realizable_of_safe (fit (host h)) (safe ℓ (host h))⟩⟩

end Lachesis.Cast

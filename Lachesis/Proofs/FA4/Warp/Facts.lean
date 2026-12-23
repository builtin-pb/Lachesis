import Proofs.FA4.Schedule
import Proofs.Kit.Warp.Slots
import Proofs.Kit.Warp.Shuffle

/-! FA4's input values and shuffle operands, including stalled runs. -/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Warp

variable {d : KDecoded} {ℓ : KLaunch} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {D : E → Prop}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i k x : Nat} {s s' : TState Reg} {r : StepOut Loc} {g : Guard Reg}

theorem warp_facts (hd : decodeKernelText text = .ok d) :
    (d.V.vars.map (·.name)).Nodup ∧ d.body.all (fun gi => !writesParam gi.2) = true ∧
    earlyInputs 17 d.body ∧ slots 262144 d ∧ ∃ C : Cert, C.ok true true d.body d.sregs = true := by
  have h : (decodeKernelText text).toOption.map
      (fun d => Warp.passes true true d && earlyInputs 17 d.body && slots 262144 d) = some true := by
    native_decide
  rw [hd] at h
  simp only [Except.toOption, Option.map, Option.some.injEq, Warp.passes, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hn,hw⟩,hok⟩,he⟩,hs⟩ := h
  exact ⟨hn,hw,he,hs,_,hok⟩

theorem full_warps (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) : ℓ.nthreads % 32 = 0 := by
  rw [hc.threads hd]

theorem warp_block (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) : Blk ℓ :=
  .inl (by rw [block_of hd hc.admits])

theorem warp_inputs (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).Executes runs G) (ha : G.Admitted) : Inputs ℓ d runs := by
  obtain ⟨hn, hw, _⟩ := warp_facts hd
  exact param_steps hc.admits hn hw (fun _ => ⟨[],List.append_nil _⟩) hr.later hx ha

theorem warp_inputs_hang (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D) : Inputs ℓ d runs := by
  obtain ⟨hn, hw, he, _⟩ := warp_facts hd
  exact param_steps_hang hc.admits hn hw he hr hx hh

theorem param_footprint (hd : decodeKernelText text = .ok d)
    {pc : Nat} {sem : Strength Rd} {ds : List Reg}
    (hcode : d.body[pc]? = some (g, .ld sem (.sp .param) k ds (.imm x))) :
    (((ℓ.prog d).env t).elems (.sp .param) k ds.length x).isSome :=
  slot_footprint (warp_facts hd).2.2.2.1 hcode

theorem param_load_values (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    {sem : Strength Rd} {ds : List Reg} {cs : List (Val × Nat)}
    (hP : ParamOk (paramVal d ℓ) ((ℓ.prog d).env t) s r)
    (hcode : d.body[s.pc]? = some (g, .ld sem (.sp .param) k ds (.imm x)))
    (hstep : Instr.step ((ℓ.prog d).env t) s (.ld sem (.sp .param) k ds (.imm x)) cs = some (r, s')) :
    cs.length = ds.length ∧ ∀ j z, cs[j]? = some z → z.2 = arg ℓ (x / 262144 - 1) (x % 262144 + j * k) k :=
  slot_load (warp_facts hd).2.2.2.1 hc.admits (warp_facts hd).1 hP hcode hstep

theorem shfl_values (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    {dst pred : Reg} {a b mask : Src Reg} {mt : Meet}
    (hi : (runs t)[i]? = some r)
    (hcode : d.body[s.pc]? = some (g, .shfl .idx dst pred a b (.imm 31) mask))
    (hstep : Instr.step ((ℓ.prog d).env t) s (.shfl .idx dst pred a b (.imm 31) mask) mt = some (r, s'))
    (hf : s'.fault = false) :
    ∃ x, s.val ((ℓ.prog d).env t) a = some x ∧ s'.regs = ((s.set dst (x % 2 ^ 32)).set pred 1).regs := by
  obtain ⟨_, _, _, _, C, hw⟩ := warp_facts hd
  exact shuffle hw (warp_block hd hc) hr hP hi hcode hstep hf

end Lachesis.FA4

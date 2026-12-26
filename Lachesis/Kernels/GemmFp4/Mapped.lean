import Kernels.GemmFp4.Direct

/-! # Every tensor copy uses the tensor map at its parameter address -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (State Took Can)
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}

/-- When the map is at a parameter address there is no map read after which
the instruction could fail. -/
theorem clean_copy {e : Env Reg Loc} {dw sw : Win} {dst src : Nat}
    {sz : Span Reg} {mb cm : Option (Src Reg)} {g : Bool}
    (ok : (e.tmap (if sw = .sp .global then src else dst)).isSome)
    (took : Took e s (.cpBulk dw sw (.imm dst) (.imm src) sz mb cm g) r z) :
    r.fails = false ∧ z.regs = s.regs := by
  obtain ⟨told,pick,h⟩ := took
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp ok
  simp only [Instr.step,TState.val,Option.bind_eq_bind,Option.bind_some,hm,Option.isNone_some,
    Bool.and_false,Bool.false_eq_true,ite_false,Option.pure_def,Option.isSome_none,or_false] at h
  iterate 5 obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp h
  have good := (Option.guard_eq_some' _).mp ok
  rw [ite_eq_left good.1] at h
  cases h
  exact ⟨by simp [StepOut.fails],rfl⟩

end Lachesis.GemmFp4

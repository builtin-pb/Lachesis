import Kernels.FA4SplitContext.FFixed
import Kernels.FA4SplitContext.FStagePath
import Kernels.FA4SplitContext.FBands

/-! # Resolving the four classes of shared addresses -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {s : State} {t : S.Thread} {d : Src Reg} {addr n : Nat}

noncomputable def fixedAt (pc : Nat) (d : Src Reg) :=
  opd 0 (Live.bank fixed pc 0) d
noncomputable def ringAt (pc x : Nat) (d : Src Reg) :=
  opd 0 (Live.bank Stage.stages pc x) d

structure Addresses (s : State) : Prop where
  base : Live.Known fixed 0 s
  stages : Stage.Index s
  soft : ∃ x < 512, Live.Known SoftRegs.rows x s
  out : ∃ x < 512, Live.Known Epilogue.rows x s

noncomputable def clearAt (pc n : Nat) (d : Src Reg) : Bool :=
  (fixedAt pc d).any (fun x => outside x n) ||
  Band.check SoftRegs.rows pc n d || Band.check Epilogue.rows pc n d ||
  (List.range 16).all (fun x => (ringAt pc x d).any (fun y => outside y n))

variable (H : History c S p f a) (ht : t.1.val = 1) (regs : Addresses s)
include H ht regs

theorem fixed_at (eq : fixedAt s.pc d = some addr) :
    s.val (S.prog.env t) d = some addr :=
  regs.base.knows.opd (text H ht) eq

theorem ring_at {P : Nat → Bool}
    (ok : (List.range 16).all fun x => (ringAt s.pc x d).any P) :
    ∃ addr, s.val (S.prog.env t) d = some addr ∧ P addr := by
  obtain ⟨x,hx,hk⟩ := regs.stages
  have test := List.all_eq_true.mp ok x (List.mem_range.mpr hx)
  cases h : ringAt s.pc x d with
  | none => rw [h] at test; contradiction
  | some y =>
    rw [h] at test
    exact ⟨y,hk.knows.opd (text H ht) h,test⟩

theorem clear_at (ok : clearAt s.pc n d) :
    ∃ addr, s.val (S.prog.env t) d = some addr ∧ outside addr n := by
  simp only [clearAt,Bool.or_eq_true] at ok
  rcases ok with ((base|soft)|out)|ring
  · cases h : fixedAt s.pc d with
    | none => rw [h] at base; contradiction
    | some y =>
      rw [h] at base
      exact ⟨y,fixed_at H ht regs h,base⟩
  · obtain ⟨x,hx,hk⟩ := regs.soft
    exact Band.address hk (SoftRegs.bands hx) soft
  · obtain ⟨x,hx,hk⟩ := regs.out
    exact Band.address hk (Epilogue.bands hx) out
  exact ring_at H ht regs ring

end Lachesis.FA4SplitContext.Tile

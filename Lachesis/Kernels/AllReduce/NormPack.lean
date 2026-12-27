import Kernels.AllReduce.NormData

/-! # The packing of the two output vectors -/

namespace Lachesis.AllReduce
open Lachesis.Float

private theorem bf16_fits {x : Ex} {v : ℕ}
    (h : bf16.round .rn false false x = some v) : v < 2^16 := by
  have hs : ∀ neg, bf16.sign neg ≤ 2^15 := by intro neg; cases neg <;> decide
  have hm : bf16.maxFin = 0x7F7F := by decide
  have hi : ∀ neg, bf16.inf neg = some (bf16.sign neg + 0x7F80) := by intro neg; cases neg <;> decide
  have hl : bf16.low = 0 := rfl
  cases x with
  | nan c => cases c <;> simp [Fmt.round,hl] at h; rw [← h]; decide
  | inf neg =>
    have := hs neg
    simp only [Fmt.round,hi,hm,hl,pow_zero,mul_one,Option.map_id'] at h
    split_ifs at h <;> (simp only [Option.some.injEq] at h; omega)
  | num neg n d q =>
    have := hs neg
    simp only [Fmt.round,hi,hm,hl,pow_zero,mul_one,Option.map_id'] at h
    split_ifs at h <;> (simp only [Option.some.injEq] at h; omega)

theorem PlusHalf.lt {x y v : ℕ} (h : PlusHalf x y v) : v < 2^16 := by
  cases hr : bf16.round .rn false false
      (if false then (Arith.add.eval .rn ([x,y].map (bf16.ex false))).sat
       else Arith.add.eval .rn ([x,y].map (bf16.ex false))) with
  | none => exact ((AluOp.gives_flt_none hr).1 h).1
  | some r => rw [(AluOp.gives_flt_some hr).1 h]; exact bf16_fits hr

theorem Narrow.lt {x v : ℕ} (h : Narrow x v) : v < 2^16 := by
  cases hr : bf16.round .rn false false (f32.ex false x) with
  | none =>
    simp [Narrow,AluOp.gives,AluOp.unspec,AluOp.lanes,CvtSrc.ex,cvtFtz,hr] at h
    exact h.1
  | some r =>
    have hv : v = r := by
      simpa [Narrow,AluOp.gives,AluOp.apply,AluOp.unspec,AluOp.lanes,CvtSrc.ex,cvtFtz,hr] using h
    exact hv ▸ bf16_fits hr

theorem PackFour.bits_eq {a b c d lo hi v : ℕ} (h : PackFour a b c d lo hi v)
    (ha : a < 2^16) (hb : b < 2^16) (hc : c < 2^16) (hd : d < 2^16) :
    a = bits v 0 16 ∧ b = bits v 16 16 ∧ c = bits v 32 16 ∧ d = bits v 48 16 := by
  obtain ⟨hh,hl,hv⟩ := h
  simp only [AluOp.gives,AluOp.unspec,AluOp.lanes,AluOp.apply,beq_iff_eq,cat] at hh hl hv
  unfold bits
  omega

end Lachesis.AllReduce

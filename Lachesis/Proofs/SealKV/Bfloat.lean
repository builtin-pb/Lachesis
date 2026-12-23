import Proofs.SealKV.Pack
import Proofs.Kit.Value.Packed
import Proofs.Kit.Value.Round.Arithmetic

/-! The BF16 epilogue uses round-to-nearest with gradual underflow. -/

namespace Lachesis.SealKV

open Lachesis.Float
open FloatLib.Floats.Formats.BinaryInterchange

/-- BF16 nearest rounding in the finite range needed by the merge. -/
theorem bfloat_round {x : Nat} (hx : (f32.ex false x).fin = true)
    (hb : |((f32.ex false x).toRat : ℝ)| ≤ 2^20) :
    let a := ((f32.ex false x).toRat : ℝ)
    ∃ w, bf16.round .rn false false (f32.ex false x) = some w ∧ (bf16.ex false w).fin = true ∧
      |((bf16.ex false w).toRat : ℝ)-a| ≤ max (|a|/2^8) (1/2^134) := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin hx
  rw [Fmt.ex,ht] at hb ⊢
  obtain ⟨w,round,fin,err,-⟩ := bf16_nearest _ (by decide : 0 < 1) (hb.trans (by norm_num))
  exact ⟨w,round,fin,err⟩

/-- Projection of the chosen half of the actual packed conversion. -/
theorem packed_round {hi lo z w : Nat} (j : Fin 2) (h : outCvt.gives [hi,lo] z)
    (hr : bf16.round .rn false false (f32.ex false (if j = 0 then lo else hi)) = some w) :
    z < 2^32 ∧ bits z (16*j.val) 16 = w := by
  let a := bf16.round .rn false false (f32.ex false lo)
  let b := bf16.round .rn false false (f32.ex false hi)
  let es := [a,b]
  have hlanes : (AluOp.fcvt (.flt f32) bf16 2 1 .rn false false false).lanes [hi,lo] =
      some (bf16,es) := by
    simp [AluOp.lanes,CvtSrc.bits,CvtSrc.ex,cvtFtz,a,b,es,-Nat.reducePow]
  have hfield : es[j.val]? = some (some w) := by
    fin_cases j <;> exact congrArg some hr
  unfold outCvt at h
  simp only [AluOp.gives,AluOp.apply,AluOp.unspec,hlanes,show bf16.bits = 16 from rfl] at h
  by_cases hall : es.all Option.isSome = true
  · rw [ite_eq_left hall] at h
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall a (List.Mem.head _))
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall b (List.Mem.tail _ (List.Mem.head _)))
    have h₀ := roundBF_lt hu
    have h₁ := roundBF_lt hv
    have hz : z = cat 16 v u := by
      simpa [es,hu,hv,cat,Nat.mod_eq_of_lt h₀,Nat.mod_eq_of_lt h₁,-Nat.reducePow] using beq_iff_eq.mp h
    rw [hz]
    refine ⟨by unfold cat; omega,?_⟩
    rw [bits_cat j.isLt h₀ h₁]
    fin_cases j <;> simpa [es,hu,hv] using hfield
  · rw [ite_eq_right hall] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    refine ⟨by simpa [es] using h.1,?_⟩
    have hv := h.2 (some w,j.val) (List.mem_zipIdx_iff_getElem?.mpr hfield)
    simpa [Nat.mul_comm] using hv

#print axioms bfloat_round
#print axioms packed_round

end Lachesis.SealKV

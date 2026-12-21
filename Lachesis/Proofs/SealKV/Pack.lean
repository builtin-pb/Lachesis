import Proofs.SealKV.Code

/-! Packing two BF16 outputs always has a result, including for NaN inputs. -/

namespace Lachesis.SealKV

open Lachesis.Float Flow

theorem roundBF_lt {e : Ex} {w : Nat}
    (h : bf16.round .rn false false e = some w) : w < 2^16 := by
  have hs (s : Bool) : bf16.sign s ≤ 32768 := by cases s <;> decide
  have hm : bf16.maxFin = 32639 := by decide
  have hi (s : Bool) : bf16.inf s = some (bf16.sign s + 32640) := by cases s <;> decide
  have hl : bf16.low = 0 := rfl
  cases e with
  | nan c => cases c <;> simp [Fmt.round,hl] at h; rw [← h]; decide
  | inf s =>
    have := hs s
    simp only [Fmt.round,hi,Bool.false_eq_true,ite_false,hl,pow_zero,mul_one,Option.map_id',Option.some.injEq] at h
    omega
  | num s n d q =>
    have := hs s
    simp only [Fmt.round,hi,hm,hl,pow_zero,mul_one,Option.map_id'] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega

private theorem fill_lt (e : Ex) :
    (bf16.round .rn false false e).getD bf16.canon < 2^16 := by
  cases h : bf16.round .rn false false e with
  | none => decide
  | some w => exact roundBF_lt h

private theorem pack_choices (lo hi : Option Nat) (out : Nat) (hb : out < 2^32)
    (hlo : bits out 0 16 = lo.getD bf16.canon) (hhi : bits out 16 16 = hi.getD bf16.canon) :
    (decide (out < 2^(bf16.bits * [lo,hi].length)) &&
      [lo,hi].zipIdx.all (fun (e,i) => match e with
        | some w => bits out (i*bf16.bits) bf16.bits == w
        | none => (bf16.model (bits out (i*bf16.bits) bf16.bits)).isNaN)) = true := by
  have can : (bf16.model bf16.canon).isNaN = true := by decide
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true hb, List.all_eq_true.mpr ?_⟩
  rintro ⟨w,i⟩ hw
  change (w,i) ∈ [(lo,0),(hi,1)] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hw
  rcases hw with ⟨hw,hj⟩ | ⟨hw,hj⟩
  · subst w
    subst i
    have hbf : bf16.bits = 16 := rfl
    cases lo <;> simp only [Nat.zero_mul,hbf,hlo,Option.getD_none,Option.getD_some,can,beq_self_eq_true]
  · subst w
    subst i
    have hbf : bf16.bits = 16 := rfl
    cases hi <;> simp only [Nat.one_mul,hbf,hhi,Option.getD_none,Option.getD_some,can,beq_self_eq_true]

theorem pack_total (x y : Nat) : ∃ w, outCvt.gives [x,y] w := by
  let lo := bf16.round .rn false false (f32.ex false y)
  let hi := bf16.round .rn false false (f32.ex false x)
  let v := lo.getD bf16.canon
  let u := hi.getD bf16.canon
  let out := v + 2^16*u
  have hv : v < 2^16 := fill_lt _
  have hu : u < 2^16 := fill_lt _
  have hbound : out < 2^32 := by dsimp [out]; omega
  have hlo : bits out 0 16 = v := by
    simp only [bits,out,pow_zero,Nat.div_one]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv]
  have hhi : bits out 16 16 = u := by
    simp only [bits,out]
    rw [show (v+2^16*u)/2^16 = u by omega,Nat.mod_eq_of_lt hu]
  have hbits : bf16.bits = 16 := rfl
  refine ⟨out,?_⟩
  have ho : outCvt.apply [x, y] = out := by
    simp [AluOp.apply,outCvt,CvtSrc.ex,CvtSrc.bits,cvtFtz,out,v,u,hbits,lo,hi,show bf16.low = 0 from rfl]
  have hu' : outCvt.unspec [x,y] =
      (if [lo,hi].all Option.isSome then none else some fun n =>
        decide (n < 2^(bf16.bits * [lo,hi].length)) &&
        ([lo,hi].zipIdx.all fun (e,i) => match e with
          | some w => bits n (i*bf16.bits) bf16.bits == w
          | none => (bf16.model (bits n (i*bf16.bits) bf16.bits)).isNaN)) := by
    simp [AluOp.unspec,outCvt,lo,hi,CvtSrc.ex,CvtSrc.bits,cvtFtz]
    rfl
  unfold AluOp.gives
  rw [hu']
  by_cases h : [lo,hi].all Option.isSome = true
  · rw [ite_eq_left h]
    simp [ho]
  · rw [ite_eq_right h]
    exact pack_choices lo hi out hbound hlo hhi

end Lachesis.SealKV

import Proofs.Router.Launch
import Proofs.Kit.AluTotal

/-! # Optional BF16 or FP32 correction bias, PCs 16–41 -/

namespace Lachesis.Router

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d}

theorem Launch.end_address (hc : Launch ℓ d) {x : Tensor} (hn : ptr ℓ x ≠ 0) :
    ptr ℓ x + bytes ℓ x ≤ 2^64 := by
  obtain ⟨_,A,ha,_,he⟩ := hc.buffers x hn
  exact he.trans (hc.admits.2.2.2.2.1 _ ha)

theorem ptr_lt (ℓ : KLaunch) (x : Tensor) : ptr ℓ x < 2^64 := by
  cases x <;> exact Nat.mod_lt _ (by decide : 0 < 256^8)

theorem ptr_null (ℓ : KLaunch) (x : Tensor) :
    AluOp.apply (.setp .eq 64 false) [ptr ℓ x,0] = if ptr ℓ x = 0 then 1 else 0 := by
  simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,↓reduceIte,Nat.mod_eq_of_lt (ptr_lt ℓ x)]
  simp

theorem disp_zero {w x : Nat} (hx : x < 2^w) : ofInt w ((x : Int)+0) = x := by
  rw [Int.add_zero,ofInt_natCast,Nat.mod_eq_of_lt hx]

theorem bias_address {n : Nat} (hn : ptr ℓ .bias ≠ 0) (hw : width ℓ .bias = n)
    (hc : Launch ℓ d) {i : Nat} (hi : i < 256) :
    ofInt 64 ((AluOp.apply (.add 64)
      [ptr ℓ .bias, AluOp.apply (.mulWide 32 true) [i,n]] : Nat) + (0 : Int)) =
      ptr ℓ .bias + n*i := by
  have h := hc.end_address hn
  rw [bytes,hw,elements] at h
  have hkw : n = 2 ∨ n = 4 := by rw [← hw,width]; split <;> simp
  have hm : ptr ℓ .bias + n*i < 2^64 := by rcases hkw with rfl|rfl <;> omega
  rw [mulWide32 true (by omega) (by omega),Nat.mul_comm i n,AluOp.apply,
    Nat.mod_eq_of_lt hm,disp_zero hm]

/-- The ordinary load at the given offset, including its actual reply.
`HostRead.value` identifies that reply with the caller's bytes. -/
def HostRead (y : Challenge ℓ d) (x : Tensor) (off n v : Nat) : Prop :=
  x.input = true ∧ 0 < n ∧ ∃ (i : Nat) (w : Val) (fp : List Loc),
    y.env.bytes (.sp .global) n n (ptr ℓ x + off) = some fp ∧ InBuffer ℓ x off n fp ∧
    y.rs[i]? = some ⟨[[.acc ⟨fp,.read .weak .ret w⟩]],[]⟩ ∧ Loaded n w v

theorem Point.hostLoad {pc m k δ n x off : Nat} {b : Regs} {a : Src Reg}
    {src : Tensor} {fp : List Loc} (h : Point y pc m k δ b)
    (hc : instruction pc = (none,.ld .weak (.sp .global) n [x] a))
    (ha : operand y b a = some (ptr ℓ src + off)) (hp : pc < 692) (hb : pc + δ ≤ 800)
    (he : y.env.bytes (.sp .global) n n (ptr ℓ src + off) = some fp)
    (hi : src.input = true) (hn : 0 < n) (hf : InBuffer ℓ src off n fp) :
    ∃ v, HostRead y src off n v ∧ Point y (pc+1) m k δ ((x,v)::b) :=
  h.loadWith hc ha hp hb he (P := HostRead y src off n) fun _ _ _ _ _ hr hl =>
    ⟨.host hi hn hf,hi,hn,_,_,fp,he,hf,hr,hl⟩

/-- Bias loaded for expert `i`, rounded to BF16. In the no-bias path an
integer zero overwrites the conversion of minus infinity at PC 38. -/
inductive Correction (ℓ : KLaunch) (read : Nat → Nat → Nat → Prop) (i bias : Nat) : Prop where
  | absent {discarded} (hn : ptr ℓ .bias = 0)
      (hd : (AluOp.fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false).gives
        [4286578688] discarded)
      (hb : (AluOp.fcvt (.int 32 true) Float.bf16 1 1 .rn false false false).gives [0] bias)
  | bf16 {v w} (hn : ptr ℓ .bias ≠ 0) (ht : biasType ℓ = 1052672) (hr : read (2*i) 2 v)
      (hw : (AluOp.fcvt (.flt Float.bf16) Float.f32 1 1 .rn false false false).gives [v] w)
      (hb : (AluOp.fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false).gives [w] bias)
  | f32 {v} (hn : ptr ℓ .bias ≠ 0) (ht : biasType ℓ = 1056776) (hr : read (4*i) 4 v)
      (hb : (AluOp.fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false).gives [v] bias)

private theorem biasLoad (y : Challenge ℓ d) {n : Nat} (hn : ptr ℓ .bias ≠ 0)
    (hw : width ℓ .bias = n) :
    ∃ fp, y.env.bytes (.sp .global) n n (ptr ℓ .bias + n*y.t.2.val) = some fp ∧
      InBuffer ℓ .bias (n*y.t.2.val) n fp := by
  have ht := y.threads
  have hkw : n = 2 ∨ n = 4 := by rw [← hw,width]; split <;> simp
  apply global_bytes y.decoded y.hc y.t .bias hn (by omega) (by rw [hw,Nat.mod_self])
    (Nat.mul_mod_right _ _)
  rw [bytes,hw,elements]; rcases hkw with rfl|rfl <;> omega

private theorem convert (h : Point y 35 1 0 0 ((26,v)::launchRegs y)) :
    ∃ bias, (AluOp.fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false).gives [v] bias ∧
      Point y 42 1 0 0 (beforeCount y bias) := by
  obtain ⟨bias,hb,h⟩ := h.alu rfl rfl rfl (bf16_gives _ _) (by decide) (by decide)
  have h := h.jump rfl (by decide) (by decide) (by decide)
  exact ⟨bias,hb,h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

private theorem withBias (hn : ptr ℓ .bias ≠ 0)
    (h : Point y 20 1 0 0 ((21,ptr ℓ .bias)::launchRegs y)) :
    ∃ bias, Correction ℓ (HostRead y .bias) y.t.2 bias ∧
      Point y 42 1 0 0 (beforeCount y bias) := by
  router_alu h 1
  have h := h.arg rfl rfl (by decide) (by decide) 184 rfl
    (by decide) (by decide) (by decide) (by decide)
  rcases y.hc.bias hn with ht|ht
  · have hw : width ℓ .bias = 2 := by simp [width,ht]
    obtain ⟨fp,hf,hin⟩ := biasLoad y hn hw
    have h := h.pin ht
    router_alu h 2
    have h := h.branch (q := 31) (ε := 0) rfl rfl (by decide) (by decide) rfl (by decide)
    router_alu h 2
    obtain ⟨v,hr,h⟩ := h.hostLoad rfl (by
      exact congrArg some (bias_address hn hw y.hc y.threads)) (by decide) (by decide)
      hf rfl (by decide) hin
    obtain ⟨v',hc,h⟩ := h.alu rfl rfl rfl (AluOp.gives_total _ (by decide) _) (by decide) (by decide)
    obtain ⟨bias,hb,h⟩ := convert (v := v') (h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    exact ⟨bias,.bf16 hn ht hr hc hb,h⟩
  · have hw : width ℓ .bias = 4 := by simp [width,ht]
    obtain ⟨fp,hf,hin⟩ := biasLoad y hn hw
    have h := h.pin ht
    router_alu h 2
    have h := h.branch (q := 25) (ε := 0) rfl rfl (by decide) (by decide) rfl (by decide)
    router_alu h 1
    have h := h.branch (q := 27) (ε := 0) rfl rfl (by decide) (by decide) rfl (by decide)
    router_alu h 2
    obtain ⟨v,hr,h⟩ := h.hostLoad rfl (by
      exact congrArg some (bias_address hn hw y.hc y.threads)) (by decide) (by decide)
      hf rfl (by decide) hin
    have h := h.jump rfl (by decide) (by decide) (by decide)
    obtain ⟨bias,hb,h⟩ := convert (v := v) (h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
    exact ⟨bias,.f32 hn ht hr hb,h⟩

theorem correction_exact (y : Challenge ℓ d) :
    ∃ bias, Correction ℓ (HostRead y .bias) y.t.2 bias ∧
      Point y 42 1 0 0 (beforeCount y bias) := by
  have h := (launch y).arg rfl rfl (by decide) (by decide) 176 rfl
    (by decide) (by decide) (by decide) (by decide)
  router_alu h 1
  have h := h.pin (ptr_null ℓ .bias)
  by_cases hn : ptr ℓ .bias = 0
  · rw [ite_eq_left hn] at h
    router_alu h 1
    have h := h.branch (q := 37) (ε := 0) rfl rfl (by decide) (by decide) rfl (by decide)
    router_alu h 1
    obtain ⟨_,hd,h⟩ := h.alu rfl rfl rfl (bf16_gives _ _) (by decide) (by decide)
    have h := h.branch (q := 40) (ε := 0) rfl rfl (by decide) (by decide) rfl (by decide)
    router_alu h 1
    obtain ⟨bias,hb,h⟩ := h.alu rfl rfl rfl (bf16_gives _ _) (by decide) (by decide)
    exact ⟨bias,.absent hn hd hb,h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  · rw [ite_eq_right hn] at h
    router_alu h 1
    have h := h.branch (q := 20) (ε := 0) rfl rfl (by decide) (by decide) rfl (by decide)
    exact withBias hn (h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

#print axioms correction_exact

end Lachesis.Router

import Kernels.DeepSeekRouter.Producer.Maximum

namespace Lachesis.Router.Producer.Key

variable {x y b : Nat} {q : Fin 32}

/-! ## Encoding, splitting and extracting indices -/

/-- The score word computed by the router's signed comparison and XOR.
The comparison uses the bits of the score, including any NaN payload. -/
def score (s : Nat) : Nat :=
  AluOp.apply (.xor 32) [AluOp.apply .selp [2147483648,4294967295,
    AluOp.apply (.setp .gt 32 true) [s,4294967295]],s]

/-- The widened high and low words joined by the router. -/
def pack (h l : Nat) : Nat :=
  AluOp.apply (.or 64) [AluOp.apply (.shl 64) [AluOp.apply (.cvt 64 32 false) [h],32],
    AluOp.apply (.cvt 64 32 false) [l]]

/-- The router replaces a winning group or an exhausted expert list
with the key for negative infinity and an index from the same lane. -/
def reset (l : Nat) : Nat :=
  AluOp.apply (.or 64) [AluOp.apply (.cvt 64 32 false) [l],36028792723996672]

theorem score_lt (s : Nat) : score s < 2^32 :=
  Nat.mod_lt _ (Nat.two_pow_pos 32)

theorem score_neg_inf : score 4286578688 = 8388607 := by decide +kernel

theorem pack_eq (h l : Nat) : pack h l = 2^32 * (h % 2^32) + l % 2^32 := by
  have wide (z : Nat) : AluOp.apply (.cvt 64 32 false) [z] = z % 2^32 := by
    change z % 2^32 % 2^64 = z % 2^32
    omega
  have shift : AluOp.apply (.shl 64) [h % 2^32,32] = 2^32 * (h % 2^32) := by
    change ((h % 2^32) <<< 32) % 2^64 = _
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
    omega
  rw [pack, wide, wide, shift, AluOp.apply,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt l (Nat.two_pow_pos 32))]
  omega

theorem reset_eq (l : Nat) : reset l = 2^32 * 8388607 + l % 2^32 := by
  have e : reset l = pack 8388607 l := by
    unfold reset pack
    rw [AluOp.apply, Nat.or_comm]
    rfl
  exact e.trans (pack_eq _ _)

theorem xor_width {n : Nat} (hw : x < 2^n) : x ^^^ (2^n - 1) = 2^n - (x+1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_succ hw]
  by_cases hi : i < n
  · simp [hi]
  · have hh := Nat.testBit_lt_two_pow
      (hw.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_lt hi)))
    simp [hi,hh]

theorem xor_index (hx : x ≤ 65535) :
    AluOp.apply (.xor 32) [x,65535] = 65535 - x := by
  change (x ^^^ (2^16 - 1)) % 2^32 = _
  rw [xor_width (by omega)]
  omega

private theorem mask (x : Nat) : AluOp.apply (.and 32) [x,65535] = x % 65536 := by
  change (x &&& (2^16 - 1)) % 2^32 = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem and_index (hx : x ≤ 65535) : AluOp.apply (.and 32) [x,65535] = x := by
  rw [mask]
  omega

theorem not_index (hx : x ≤ 65535) :
    AluOp.apply (.and 32) [AluOp.apply (.not 32) [x],65535] = 65535 - x := by
  rw [mask, AluOp.apply]
  omega

theorem high (hx : x < 2^64) : bits x 32 32 = x / 2^32 := by
  unfold bits
  omega

theorem low (x : Nat) : AluOp.apply (.cvt 32 64 false) [x] = x % 2^32 := by
  change x % 2^64 % 2^32 = _
  omega

theorem keep (hx : x < 2^32) (hy : y < 2^32) (v : Nat) :
    AluOp.apply .selp [v,0,AluOp.apply (.setp .eq 32 false) [x,y]] =
    if y = x then v else 0 := by
  simp only [AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy, beq_iff_eq, Int.ofNat_inj]
  split <;> simp_all [eq_comm]

/-- The first pair of reductions uses the score and complemented index directly. -/
theorem pack_offered {h l : Offers} {p r : Nat}
    (hw : reduxOf (.max 32 false) 0 h < 2^32) (hx : x < 2^32) (hy : y < 2^32)
    (hh : h q = some ⟨p,x⟩)
    (hl : l q = some ⟨r,AluOp.apply .selp [y,0,
      AluOp.apply (.setp .eq 32 false) [reduxOf (.max 32 false) 0 h,x]]⟩) :
    Offered h l q (pack x y) := by
  rw [keep hw hx] at hl
  refine ⟨_,_,hh,hl,?_,?_⟩
  · change x = _
    rw [pack_eq]
    omega
  · have e : pack x y % 2^32 = y := by rw [pack_eq]; omega
    rw [e]

/-- Subsequent reductions split one 64-bit register using mov.b64 and cvt.u32.u64. -/
theorem split_offered {h l : Offers} {p r : Nat}
    (hw : reduxOf (.max 32 false) 0 h < 2^32) (hx : x < 2^64)
    (hh : h q = some ⟨p,bits x 32 32⟩)
    (hl : l q = some ⟨r,AluOp.apply .selp [AluOp.apply (.cvt 32 64 false) [x],0,
      AluOp.apply (.setp .eq 32 false) [reduxOf (.max 32 false) 0 h,bits x 32 32]]⟩) :
    Offered h l q x := by
  rw [keep hw (show bits x 32 32 < 2^32 from Nat.mod_lt _ (Nat.two_pow_pos _)),low] at hl
  exact ⟨_,_,hh,hl,high hx,rfl⟩

/-- Repacking both maxima gives the largest offered key. -/
theorem selected_pack {h l : Offers} {P : Fin 32 → Nat → Prop}
    (hw : ∀ q x, P q x → x < 2^64) (hh : ∀ q, ∃ x, P q x ∧ Offered h l q x) :
    let m := pack (reduxOf (.max 32 false) 0 h) (reduxOf (.max 32 false) 0 l)
    (∃ q, P q m) ∧ ∀ q x, Offered h l q x → x ≤ m := by
  obtain ⟨⟨q,x,hp,hi,lo⟩,hle⟩ := selected hw hh
  have := hw q x hp
  dsimp
  rw [pack_eq, ← hi, ← lo]
  refine ⟨⟨q,?_⟩,fun a y hy => ?_⟩
  · convert hp using 1
    omega
  · have := hle a y hy
    omega

/-! ## Preserving the key ranges -/

theorem Good.pack (h : Nat) (hx : x ≤ b) :
    Good b (pack h (AluOp.apply (.and 32) [AluOp.apply (.not 32) [x],65535])) := by
  rw [pack_eq, mask, AluOp.apply]
  unfold Good
  omega

theorem Good.reset (hx : x ≤ b) :
    Good b (reset (AluOp.apply (.and 32) [AluOp.apply (.not 32) [x],65535])) := by
  rw [reset_eq, mask, AluOp.apply]
  unfold Good
  omega

theorem Group.pack {s : Nat} (hp : 8 ≤ q.val → s = 4286578688) :
    Group q (pack (score s) (AluOp.apply (.xor 32) [q.val,65535])) := by
  rw [pack_eq, xor_index (by omega)]
  refine ⟨by omega,by omega,fun h => ?_⟩
  rw [hp h, score_neg_inf]
  omega

theorem Group.reset (q : Fin 32) :
    Group q (reset (AluOp.apply (.xor 32) [q.val,65535])) := by
  rw [reset_eq, xor_index (by omega)]
  unfold Group
  omega

theorem Good.min (hx : Good b x) (hy : Good b y) :
    Good b (AluOp.apply (.min 64 false) [x,y]) := by
  rw [min_eq hx.1 hy.1]
  rcases min_choice x y with e|e <;> rwa [e]

theorem Good.max (hx : Good b x) (hy : Good b y) :
    Good b (AluOp.apply (.max 64 false) [x,y]) := by
  rw [max_eq hx.1 hy.1]
  rcases max_choice x y with e|e <;> rwa [e]

theorem Good.selp {p : Nat} (hx : Good b x) (hy : Good b y) :
    Good b (AluOp.apply .selp [x,y,p]) := by
  rw [AluOp.apply]
  split <;> assumption

theorem Group.selp {p : Nat} (hx : Group q x) (hy : Group q y) :
    Group q (AluOp.apply .selp [x,y,p]) := by
  rw [AluOp.apply]
  split <;> assumption

#print axioms group_range
#print axioms expert_range

end Lachesis.Router.Producer.Key

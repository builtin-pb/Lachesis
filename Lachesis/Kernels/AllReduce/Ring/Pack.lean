import Kernels.AllReduce.Spec

/-! # Neither the ordinary nor the multicast store can write the empty marker -/

namespace Lachesis.AllReduce.Word

/-- One ordinary word. A marker would require bf16 negative zero in
the high half. Both halves have already undergone the sign check. -/
theorem pair {x y v : Nat} (h : (AluOp.pack 16).gives [sent x,sent y] v)
    (hx : x < 2^16) (hy : y < 2^16) :
    v < 2^32 ∧ v ≠ 2^31 ∧ bits v 0 16 = sent x ∧ bits v 16 16 = sent y := by
  simp only [AluOp.gives,AluOp.unspec,AluOp.lanes,AluOp.apply,beq_iff_eq,cat] at h
  unfold sent bits at *
  split_ifs at * <;> omega

section
variable {a b c d u v w z : Nat}
    (h0 : AluOp.mov.gives [a] u)
    (h1 : (AluOp.pack 32).gives [u,b] v)
    (h2 : (AluOp.pack 64).gives [v,c] w)
    (h3 : (AluOp.pack 96).gives [w,d] z)
include h0 h1 h2 h3

/-- `packInto` of four 32-bit registers. Each destination of the
multicast instruction extracts these same four words. -/
theorem pack (ha : a < 2^32) (hb : b < 2^32) (hc : c < 2^32) (hd : d < 2^32)
    {i : Nat} (hi : i < 4) : bits z (32*i) 32 = [a,b,c,d].getD i 0 := by
  simp only [AluOp.gives,AluOp.unspec,AluOp.lanes,AluOp.apply,beq_iff_eq,cat] at h0 h1 h2 h3
  interval_cases i <;> simp [bits,List.getD_eq_getElem?_getD] <;> omega

theorem packed_full (ha : a < 2^32 ∧ a ≠ 2^31) (hb : b < 2^32 ∧ b ≠ 2^31)
    (hc : c < 2^32 ∧ c ≠ 2^31) (hd : d < 2^32 ∧ d ≠ 2^31)
    {i : Nat} (hi : i < 4) :
    bits z (32*i) 32 < 2^32 ∧ bits z (32*i) 32 ≠ 2^31 := by
  rw [pack h0 h1 h2 h3 ha.1 hb.1 hc.1 hd.1 hi]
  interval_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

end
end Lachesis.AllReduce.Word

import Proofs.Kit.Lines

/-!
# The router's optional histogram initialization

The count buffer has exactly 512 entries. A thread beginning at index
`g` writes every `s`th entry below `e`, where the stride is at least 256.
The signed comparisons are valid under the launch's stride bound.
Consequently only the scalar loop runs, at most twice.
-/

namespace Lachesis.Router.Producer.Count

variable {g s e n j : Nat}

/-- Register 59 computes the zero-based number of the last write by
this thread. The starting slot has already passed the test at PC 59. -/
def last (g s e : Nat) : Nat :=
  let r48 := AluOp.apply (.add 32) [g,s]
  let r49 := AluOp.apply (.max 32 true) [e,r48]
  let r50 := AluOp.apply (.setp .lt 32 true) [r48,e]
  let r51 := AluOp.apply .selp [1,0,r50]
  let r52 := AluOp.apply (.add 32) [r48,r51]
  let r53 := AluOp.apply (.sub 32) [r49,r52]
  let r54 := AluOp.apply (.div 32 false) [r53,s]
  AluOp.apply (.add 32) [r54,r51]

/-- The divisor in the unsigned division at PC 66 cannot truncate to zero. -/
theorem div_unspec (x : Nat) (hs : 256 ≤ s) (hw : s < 2^32) :
    AluOp.unspec (.div 32 false) [x,s] = none := by
  simp only [AluOp.unspec,Nat.mod_eq_of_lt hw,ite_eq_right (show s ≠ 0 by omega)]

private theorem add {x y : Nat} (h : x+y < 2^32) :
    AluOp.apply (.add 32) [x,y] = x+y := Nat.mod_eq_of_lt h

private theorem sub {x y : Nat} (h : y ≤ x) (hx : x < 2^32) :
    AluOp.apply (.sub 32) [x,y] = x-y := by
  rw [AluOp.apply,← Int.ofNat_sub h,ofInt_natCast,Nat.mod_eq_of_lt (by omega)]

private theorem div {x : Nat} (hx : x < 2^32) (hs : s < 2^32) :
    AluOp.apply (.div 32 false) [x,s] = x / s := by
  simp only [AluOp.apply,Bool.false_eq_true,↓reduceIte,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hs]

theorem last_eq (hg : g < e) (hs : 256 ≤ s) (hw : s + e ≤ 2^31) :
    last g s e = (e - (g+1)) / s := by
  have eg : g+s < 2^31 := by omega
  have ee : e < 2^31 := by omega
  have m : AluOp.apply (.max 32 true) [e,g+s] = max e (g+s) := by
    simp only [AluOp.apply,Cmp.on,Cmp.test,↓reduceIte,toInt_small eg,toInt_small ee,
      decide_eq_true_eq,Int.ofNat_lt]
    split <;> omega
  have b : AluOp.apply .selp [1,0,AluOp.apply (.setp .lt 32 true) [g+s,e]] =
      if g+s < e then 1 else 0 := by
    rw [setp_s32 eg ee]
    simp only [AluOp.apply,Cmp.test,decide_eq_true_eq,Int.ofNat_lt]
    split_ifs <;> simp_all
  simp only [last,add (show g+s < 2^32 by omega),m,b]
  split
  · rename_i h
    have hq := Nat.div_le_self (e - (g+s+1)) s
    rw [max_eq_left h.le,add (x := g+s) (by omega),sub (by omega) (by omega),div (by omega) (by omega),
      add (by omega)]
    rw [show e - (g+1) = e - (g+s+1) + s by omega,Nat.add_div_right _ (by omega)]
  · rw [max_eq_right (by omega),add (x := g+s) (by omega),Nat.add_zero,sub le_rfl (by omega),
      Nat.sub_self,div (by omega) (by omega),Nat.zero_div,add (by omega),Nat.add_zero,
      Nat.div_eq_of_lt (by omega)]

theorem last_rows {rows : Nat} (hr : 1 ≤ rows) (hb : rows ≤ 256)
    (hg : g < 512) (hgr : g < rows * 256) :
    last g (rows * 256) 512 = if rows = 1 then 1 else 0 := by
  rw [last_eq hg (by omega) (by omega)]
  split
  · subst rows; omega
  · exact Nat.div_eq_of_lt (by omega)

end Lachesis.Router.Producer.Count

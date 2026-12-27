import Kernels.GatedDelta.NumInverse

/-! # The weights of a pair of chunks

A thread holds the row `row p` of both chunks' matrices, and of its 64 columns the 32 `column p c`: sixteen from `col p`,
sixteen from `col p + 32`. -/

namespace Lachesis.GatedDelta
open Front Flow
open Lachesis.Float (bf16 f32 Arith)
namespace Inverse

def column (p c : Nat) := col p + c%16 + 32*(c/16)

/-- The decay for column `c` of chunk `u`, and the registers that it and its logarithm are in. -/
def powerReg (u c : Nat) : Nat := if c = 0 then 508+u else 515 + 4*(2*(c-1)+u)
def logReg (u c : Nat) : Nat := if c = 0 then 510+2*u else 516 + 4*(2*(c-1)+u)
def kkReg (u c : Nat) : Nat := [816,824,988,996].getD (2*u+c/16) 0 + c
def qkReg (u c : Nat) : Nat := [1999,2047,2131,2179].getD (2*u+c/16) 0 + c
/-- The registers of the entries stored and loaded, two in each. -/
def productReg (u x : Nat) : Nat := [913,995,1085,1167].getD (2*u+x/8) 0 - 3*x
def weightReg (u x : Nat) : Nat := [2062,2150,2194,2282].getD (2*u+x/8) 0 - 3*x
def solvedReg (u x : Nat) : Nat := [1639,1828].getD u 0 + 5*(x/4) + x%4
def scaledReg (u x : Nat) : Nat := [1801,1990].getD u 0 - 3*x
def betaReg (u x : Nat) : Nat := [1622,1811].getD u 0 + x

/-! The lines that make an entry, by the chunk `u` and the pair `x` of columns. -/

def productLines (u x : Nat) : List Nat :=
  let y := 2*u + x/8
  let z := x%8
  [[1035,1044,1171,1180].getD y 0 - z,1048+136*u] ++ (List.range' ([1049,1101,1185,1237].getD y 0 + 3*z) 3) ++ List.range' ([1087,1139,1223,1275].getD y 0 - 2*z) 2
def scaledLines (u x : Nat) : List Nat := List.range' (1691+142*u-4*x) 4 ++ [1695+142*u+x] ++ List.range' (1741+142*u-2*x) 2
def weightLines (u x : Nat) : List Nat :=
  let y := 2*u + x/8
  let z := x%8
  [[1908,1951,2004,2047].getD y 0 - z] ++ List.range' ([1909,1952,2005,2048].getD y 0 + 2*z) 2 ++ List.range' ([1939,1982,2035,2078].getD y 0 - 2*z) 2

theorem productTerm : ∀ u < 2, ∀ c < 32, term (edgesAt (productLines u (c/2))) 9 (.reg (productReg u (c/2)) (c%2) 16) =
    .cast f32 bf16 (.two f32 .mul (.two f32 .mul (.leaf (.reg (kkReg u c) 0 32)) (.leaf (.reg (powerReg u c) 0 32))) (.leaf (.reg (792+12*u) 0 32))) := by decide +kernel

theorem scaledTerm : ∀ u < 2, ∀ c < 32, term (edgesAt (scaledLines u (c/2))) 9 (.reg (scaledReg u (c/2)) (c%2) 16) =
    .cast f32 bf16 (.two f32 .mul (.cast bf16 f32 (.leaf (.reg (solvedReg u (c/2)) (c%2) 16))) (.leaf (.reg (betaReg u (c/2)) (c%2) 32))) := by decide +kernel

/-- The decays, packed two and two before the first products. -/
def pairReg (u c : Nat) : Nat := ([866,924,1038,1096].getD (2*u+c/16) 0) + 3*(c%16/2)
theorem pairTerm : ∀ u < 2, ∀ c < 32, term (edgesAt (productLines u (c/2))) 1 (.reg (pairReg u c) (c%2) 32) = .leaf (.reg (powerReg u c) 0 32) := by decide +kernel

theorem weightTerm : ∀ u < 2, ∀ c < 32, term (edgesAt (weightLines u (c/2))) 9 (.reg (weightReg u (c/2)) (c%2) 16) =
    .cast f32 bf16 (.two f32 .mul (.two f32 .mul (.leaf (.reg (qkReg u c) 0 32)) (.leaf (.reg (pairReg u c) (c%2) 32))) (.leaf (.reg 415 (c%2) 32))) := by decide +kernel

theorem lines_in : ∀ u < 2, ∀ x < 16, (∀ q ∈ productLines u x, q ∈ linesOf (scaled 0 0 0)) ∧ (∀ q ∈ scaledLines u x, q ∈ linesOf (kept 0 0 0)) ∧
    ∀ q ∈ weightLines u x, q ∈ linesOf (weighed 0 0 0) := by
  have h : ((List.range 2).all fun u => (List.range 16).all fun x => ((productLines u x).all (linesOf (scaled 0 0 0)).contains) &&
    ((scaledLines u x).all (linesOf (kept 0 0 0)).contains) && (weightLines u x).all (linesOf (weighed 0 0 0)).contains) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.and_eq_true,List.contains_iff_mem] at h
  exact fun u hu x hx => ⟨(h u hu x hx).1.1,(h u hu x hx).1.2,(h u hu x hx).2⟩

/-- What the registers of the 128 threads hold of a pair's numbers: the products `KK` and `QK` of the tensor cores, the logarithms' sums `L`
with the decays made of them, the weights `β`, the factor `s`; and the entries of the products `M`, of their inverses `U`, and of the results `A` and `W`. -/
structure Filled (F : Nat → Nat → Nat) (s : Nat) (KK QK : Nat → Mat) (β L : Nat → Nat → Nat) (M U A W : Nat → Mat) : Prop where
  kk : ∀ p < 128, ∀ u < 2, ∀ c < 32, bits (F p (kkReg u c)) 0 32 = KK u (row p) (column p c)
  qk : ∀ p < 128, ∀ u < 2, ∀ c < 32, bits (F p (qkReg u c)) 0 32 = QK u (row p) (column p c)
  beta : ∀ p < 128, ∀ u < 2, bits (F p (792+12*u)) 0 32 = β u (row p)
  betas : ∀ p < 128, ∀ u < 2, ∀ c < 32, bits (F p (betaReg u (c/2))) (32*(c%2)) 32 = β u (column p c)
  power : ∀ p < 128, ∀ u < 2, ∀ c < 32, let t := bits (F p (powerReg u c)) 0 32
    if column p c ≤ row p then ∃ d, Calc f32 .sub [L u (row p),L u (column p c)] d ∧ Float.Holds .ex2 true [d] t else t = 0
  scale : ∀ p < 128, ∀ h < 2, bits (F p 415) (32*h) 32 = s
  made : ∀ p < 128, ∀ u < 2, ∀ c < 32, bits (F p (productReg u (c/2))) (16*(c%2)) 16 = M u (row p) (column p c)
  solved : ∀ p < 128, ∀ u < 2, ∀ c < 32, bits (F p (solvedReg u (c/2))) (16*(c%2)) 16 = U u (row p) (column p c)
  scaled : ∀ p < 128, ∀ u < 2, ∀ c < 32, bits (F p (scaledReg u (c/2))) (16*(c%2)) 16 = A u (row p) (column p c)
  weight : ∀ p < 128, ∀ u < 2, ∀ c < 32, bits (F p (weightReg u (c/2))) (16*(c%2)) 16 = W u (row p) (column p c)

/-- **Warps 0 to 3 compute the claim's weights.** -/
theorem weights_of {F : Nat → Nat → Nat} {s : Nat} {KK QK M U A W : Nat → Mat} {β L : Nat → Nat → Nat} (f : Filled F s KK QK β L M U A W)
    (lines : ∀ p < 128, ∀ u < 2, ∀ x < 16, ∀ q ∈ productLines u x ++ scaledLines u x ++ weightLines u x, eqAt (F p) q) {u : Nat} (hu : u < 2) {Q K : Mat}
    (inv : Inverse (M u) (U u)) (hk : ∀ i < 64, ∀ j < 64, Product .tc 16 8 (K i) (K j) 0 (KK u i j)) (hq : ∀ i < 64, ∀ j < 64, Product .tc 16 8 (Q i) (K j) 0 (QK u i j)) :
    Weights s Q K (β u) (L u) (A u) (W u) := by
  refine ⟨M u,U u,inv,fun i hi j hj => ?_⟩
  obtain ⟨p,c,hp,hc,rfl,rfl⟩ : ∃ p c, p < 128 ∧ c < 32 ∧ i = row p ∧ j = column p c :=
    ⟨32*(i/16)+i%16+16*(j/16%2),j%16+16*(j/32),by omega,by omega,by unfold row; omega,by unfold column col; omega⟩
  have get := lines p hp u hu (c/2) (by omega)
  have g1 := fun q h => get q (List.mem_append_left _ (List.mem_append_left _ h))
  have g2 := fun q h => get q (List.mem_append_left _ (List.mem_append_right _ h))
  have g3 := fun q h => get q (List.mem_append_right _ h)
  obtain ⟨m3,⟨m2,b,⟨m1,t,h1,h2,h3⟩,h4,h5⟩,h6⟩ := Lachesis.GatedDelta.made g1 (productTerm u hu c hc)
  obtain ⟨w3,⟨w2,b',⟨w1,t',k1,k2,k3⟩,k4,k5⟩,k6⟩ := Lachesis.GatedDelta.made g3 (weightTerm u hu c hc)
  obtain ⟨v,⟨x,y,⟨z,l1,l2⟩,l3,l4⟩,l5⟩ := Lachesis.GatedDelta.made g2 (scaledTerm u hu c hc)
  have e : t' = t := by
    have := Lachesis.GatedDelta.made g1 (pairTerm u hu c hc)
    cases h2; cases k2; exact this
  subst e
  cases h1; cases h2; cases h4; cases k1; cases k4; cases l1; cases l3
  simp only [Num.val] at *
  rw [Nat.mul_zero] at *
  rw [f.kk p hp u hu c hc] at h3
  rw [f.beta p hp u hu] at h5
  rw [f.made p hp u hu c hc] at h6
  rw [f.qk p hp u hu c hc] at k3
  rw [f.scale p hp _ (by omega)] at k5
  rw [f.weight p hp u hu c hc] at k6
  rw [f.solved p hp u hu c hc] at l2
  rw [f.betas p hp u hu c hc] at l4
  rw [f.scaled p hp u hu c hc] at l5
  exact ⟨_,_,_,_,_,f.power p hp u hu c hc,hk _ hi _ hj,⟨_,_,h3,h5,h6⟩,hq _ hi _ hj,⟨_,_,k3,k5,k6⟩,l2,l4,l5⟩

end Inverse
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Inverse.weights_of

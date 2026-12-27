import Kernels.AllReduce.Butterfly
import Proofs.Kit.Step

/-! # Register facts for the active path through the norm

R takes a decoded register number to its value. After the polling loop
each numeric register has a single relevant value, including 95 (the
eight-square sum) and 301 (a warp result, padded with zeros). -/

namespace Lachesis.AllReduce
open Lachesis.Float

/-- Four bf16 numbers, packed in pairs and then as a 64-bit word. -/
structure PackFour (a b c d lo hi v : ℕ) : Prop where
  high : (AluOp.pack 16).gives [c,d] hi
  low : (AluOp.pack 16).gives [a,b] lo
  both : (AluOp.pack 32).gives [lo,hi] v

/-- Input pairs and the two scalar bf16 additions at PC 102 + 4j. -/
structure ResidualPair (R : ℕ → ℕ) (j : ℕ) : Prop where
  s0 : R (104+6*j) = bits (R (96+j)) 0 16
  s1 : R (105+6*j) = bits (R (96+j)) 16 16
  r0 : R (106+6*j) = bits (R (100+j)) 0 16
  r1 : R (107+6*j) = bits (R (100+j)) 16 16
  y0 : PlusHalf (R (104+6*j)) (R (106+6*j)) (R (108+6*j))
  y1 : PlusHalf (R (105+6*j)) (R (107+6*j)) (R (109+6*j))

/-- A pair's two steps in the sum of squares. The first addition at
PC 134 takes its square on the left. -/
structure SquarePair (R : ℕ → ℕ) (j p v : ℕ) : Prop where
  wide0 : Widen (R (108+6*j)) (R (140+6*j))
  mul0 : Times (R (140+6*j)) (R (140+6*j)) (R (141+6*j))
  add0 : if j = 0 then Plus (R (141+6*j)) 0 (R (142+6*j)) else Plus (R p) (R (141+6*j)) (R (142+6*j))
  wide1 : Widen (R (109+6*j)) (R (143+6*j))
  mul1 : Times (R (143+6*j)) (R (143+6*j)) (R (144+6*j))
  add1 : Plus (R (142+6*j)) (R (144+6*j)) (R v)

/-- Five shuffles alternate with these additions from PC 271 and PC 296. -/
structure WarpAdds (R : ℕ → ℕ) (a b c : ℕ) : Prop where
  add16 : Plus (R a) (R b) (R (b+2))
  add8 : Plus (R (b+2)) (R (b+3)) (R (b+5))
  add4 : Plus (R (b+5)) (R (b+6)) (R (b+8))
  add2 : Plus (R (b+8)) (R (b+9)) (R (b+11))
  add1 : Plus (R (b+11)) (R (b+12)) (R c)

/-- Each shuffle reads the partner's source register. Here V is indexed
by lane and register number. -/
structure Replies (V : ℕ → ℕ → ℕ) (a b : ℕ) : Prop where
  at16 : ∀ l < 32, V l b = V (l ^^^ 16) a
  at8 : ∀ l < 32, V l (b+3) = V (l ^^^ 8) (b+2)
  at4 : ∀ l < 32, V l (b+6) = V (l ^^^ 4) (b+5)
  at2 : ∀ l < 32, V l (b+9) = V (l ^^^ 2) (b+8)
  at1 : ∀ l < 32, V l (b+12) = V (l ^^^ 1) (b+11)

/-- PC 307–312 and the zero used in the addition to each weight. -/
structure NormScale (R : ℕ → ℕ) : Prop where
  size : R 16 = 7168
  convert : (AluOp.fcvt (.int 32 true) f32 1 1 .rn false false false).gives [R 16] (R 320)
  div : Holds (.div false) true [R 278,R 320] (R 321)
  eps : R 322 = epsilon
  add : Plus (R 321) (R 322) (R 323)
  rsqrt : Holds .rsqrt true [R 323] (R 324)
  zero : R 329 = 0

/-- PC 315 + 11j, including both uses of the earlier widened values. -/
structure WeightPair (R : ℕ → ℕ) (j : ℕ) : Prop where
  a0 : R (330+12*j) = bits (R (325+j)) 0 16
  a1 : R (331+12*j) = bits (R (325+j)) 16 16
  wide0 : Widen (R (330+12*j)) (R (332+12*j))
  add0 : Plus (R 329) (R (332+12*j)) (R (333+12*j))
  prod0 : Times (R (333+12*j)) (R (140+6*j)) (R (334+12*j))
  scale0 : Times (R 324) (R (334+12*j)) (R (335+12*j))
  out0 : Narrow (R (335+12*j)) (R (336+12*j))
  wide1 : Widen (R (331+12*j)) (R (337+12*j))
  add1 : Plus (R 329) (R (337+12*j)) (R (338+12*j))
  prod1 : Times (R (338+12*j)) (R (143+6*j)) (R (339+12*j))
  scale1 : Times (R 324) (R (339+12*j)) (R (340+12*j))
  out1 : Narrow (R (340+12*j)) (R (341+12*j))

structure NormData (R : ℕ → ℕ) : Prop where
  residual0 : ResidualPair R 0
  residual1 : ResidualPair R 1
  residual2 : ResidualPair R 2
  residual3 : ResidualPair R 3
  yhi : PackFour (R 120) (R 121) (R 126) (R 127) (R 135) (R 134) (R 136)
  ylo : PackFour (R 108) (R 109) (R 114) (R 115) (R 138) (R 137) (R 139)
  square0 : SquarePair R 0 0 145
  square1 : SquarePair R 1 145 151
  square2 : SquarePair R 2 151 157
  square3 : SquarePair R 3 157 95
  first : WarpAdds R 95 280 294
  second : WarpAdds R 301 305 278
  scale : NormScale R
  weight0 : WeightPair R 0
  weight1 : WeightPair R 1
  weight2 : WeightPair R 2
  weight3 : WeightPair R 3
  whi : PackFour (R 360) (R 365) (R 372) (R 377) (R 384) (R 383) (R 385)
  wlo : PackFour (R 336) (R 341) (R 348) (R 353) (R 387) (R 386) (R 388)

end Lachesis.AllReduce

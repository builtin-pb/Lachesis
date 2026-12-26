import Kernels.Gemm.LoadingLines

/-! # The loading warp: a stage filled, whichever lane is elected

Written by `scripts/loading.py`. -/

namespace Lachesis.Gemm
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n m : Nat} {q : St} {F : List Entry}

abbrev lFill10 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 0), (194, 0), (199, 16777216), (204, 16777216), (207, 2), (211, 2), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, (1 - g / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (354, ((v + 1) % 2)), (355, (1 - (v + 1) / 2 % 2)), (373, ((firstRow k t.1 a v) + 128)), (375, ((firstCol k t.1 a v) + 64)), (377, ((firstRow k t.1 a v) + 192)), (378, (128 * j)), (379, ((4294967297 - min (steps k) 8 + j) % 4294967296)), (380, (g % 8))]

abbrev lOut10 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 0), (194, 0), (199, 16777216), (204, 16777216), (207, 2), (211, 2), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, (1 - (g + 1) / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (353, ((g + 1) % 8)), (354, ((v + 1) % 2)), (355, (1 - (v + 1) / 2 % 2)), (373, ((firstRow k t.1 a v) + 128)), (375, ((firstCol k t.1 a v) + 64)), (377, ((firstRow k t.1 a v) + 192)), (378, (128 * j)), (379, ((4294967297 - min (steps k) 8 + j) % 4294967296))]

abbrev lFill20 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 0), (194, 0), (199, 16777216), (204, 16777216), (207, 2), (211, 2), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, (1 - g / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (354, ((v + 1) % 2)), (355, (1 - (v + 1) / 2 % 2)), (373, ((firstRow k t.1 a v) + 128)), (375, ((firstCol k t.1 a v) + 64)), (376, j), (416, (steps k)), (417, ((firstRow k t.1 a v) + 192)), (418, (g % 8))]

abbrev lOut20 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 0), (194, 0), (199, 16777216), (204, 16777216), (207, 2), (211, 2), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, (1 - (g + 1) / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (353, ((g + 1) % 8)), (354, ((v + 1) % 2)), (355, (1 - (v + 1) / 2 % 2)), (373, ((firstRow k t.1 a v) + 128)), (375, ((firstCol k t.1 a v) + 64)), (376, j), (416, (steps k)), (417, ((firstRow k t.1 a v) + 192))]

abbrev lFull0 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 0), (194, 0), (199, 16777216), (204, 16777216), (207, 2), (211, 2), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, (1 - g / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (353, (g % 8)), (354, ((v + 1) % 2)), (355, (1 - (v + 1) / 2 % 2))]

abbrev lHead0 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 0), (193, (down2 k t.1 a v)), (194, 0), (199, 16777216), (204, 16777216), (207, 2), (211, 2), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, (1 - g / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (353, (g % 8)), (354, (v % 2)), (355, (1 - v / 2 % 2))]

abbrev lFill11 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 1), (194, 1), (199, 4278190080), (204, 4278190080), (207, 4), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 0), (348, 0), (349, (1 - g / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (354, 0), (355, 1), (373, (firstRow k t.1 a v)), (375, (firstCol k t.1 a v)), (377, ((firstRow k t.1 a v) + 64)), (378, (128 * j)), (379, ((4294967297 - min (steps k) 8 + j) % 4294967296)), (380, (g % 8))]

abbrev lOut11 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 1), (194, 1), (199, 4278190080), (204, 4278190080), (207, 4), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 0), (348, 0), (349, (1 - (g + 1) / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (353, ((g + 1) % 8)), (354, 0), (355, 1), (373, (firstRow k t.1 a v)), (375, (firstCol k t.1 a v)), (377, ((firstRow k t.1 a v) + 64)), (378, (128 * j)), (379, ((4294967297 - min (steps k) 8 + j) % 4294967296))]

abbrev lFill21 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 1), (194, 1), (199, 4278190080), (204, 4278190080), (207, 4), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 0), (348, 0), (349, (1 - g / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (354, 0), (355, 1), (373, (firstRow k t.1 a v)), (375, (firstCol k t.1 a v)), (376, j), (416, (steps k)), (417, ((firstRow k t.1 a v) + 64)), (418, (g % 8))]

abbrev lOut21 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 1), (194, 1), (199, 4278190080), (204, 4278190080), (207, 4), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 0), (348, 0), (349, (1 - (g + 1) / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (353, ((g + 1) % 8)), (354, 0), (355, 1), (373, (firstRow k t.1 a v)), (375, (firstCol k t.1 a v)), (376, j), (416, (steps k)), (417, ((firstRow k t.1 a v) + 64))]

abbrev lFull1 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 1), (194, 1), (199, 4278190080), (204, 4278190080), (207, 4), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 0), (348, 0), (349, (1 - g / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (353, (g % 8)), (354, 0), (355, 1)]

abbrev lHead1 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 1), (193, (down2 k t.1 a v)), (194, 1), (199, 4278190080), (204, 4278190080), (207, 4), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 0), (348, 0), (349, (1 - g / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (353, (g % 8)), (354, 0), (355, 1)]

abbrev lFill12 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 2), (194, 0), (199, 16777216), (204, 16777216), (207, 8), (211, 8), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, (1 - g / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (354, 0), (355, 1), (373, ((firstRow k t.1 a v) + 128)), (375, ((firstCol k t.1 a v) + 64)), (377, ((firstRow k t.1 a v) + 192)), (378, (128 * j)), (379, ((4294967297 - min (steps k) 8 + j) % 4294967296)), (380, (g % 8))]

abbrev lOut12 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 2), (194, 0), (199, 16777216), (204, 16777216), (207, 8), (211, 8), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, (1 - (g + 1) / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (353, ((g + 1) % 8)), (354, 0), (355, 1), (373, ((firstRow k t.1 a v) + 128)), (375, ((firstCol k t.1 a v) + 64)), (377, ((firstRow k t.1 a v) + 192)), (378, (128 * j)), (379, ((4294967297 - min (steps k) 8 + j) % 4294967296))]

abbrev lFill22 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 2), (194, 0), (199, 16777216), (204, 16777216), (207, 8), (211, 8), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, (1 - g / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (354, 0), (355, 1), (373, ((firstRow k t.1 a v) + 128)), (375, ((firstCol k t.1 a v) + 64)), (376, j), (416, (steps k)), (417, ((firstRow k t.1 a v) + 192)), (418, (g % 8))]

abbrev lOut22 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 2), (194, 0), (199, 16777216), (204, 16777216), (207, 8), (211, 8), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, (1 - (g + 1) / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (353, ((g + 1) % 8)), (354, 0), (355, 1), (373, ((firstRow k t.1 a v) + 128)), (375, ((firstCol k t.1 a v) + 64)), (376, j), (416, (steps k)), (417, ((firstRow k t.1 a v) + 192))]

abbrev lFull2 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 2), (194, 0), (199, 16777216), (204, 16777216), (207, 8), (211, 8), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, (1 - g / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (353, (g % 8)), (354, 0), (355, 1)]

abbrev lHead2 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 2), (193, (down2 k t.1 a v)), (194, 0), (199, 16777216), (204, 16777216), (207, 8), (211, 8), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 128), (348, 64), (349, (1 - g / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (353, (g % 8)), (354, 0), (355, 1)]

abbrev lFill13 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 3), (194, 1), (199, 4278190080), (204, 4278198272), (207, 16), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 64), (348, 0), (349, (1 - g / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (354, 0), (355, 1), (373, ((firstRow k t.1 a v) + 64)), (375, (firstCol k t.1 a v)), (377, ((firstRow k t.1 a v) + 128)), (378, (128 * j)), (379, ((4294967297 - min (steps k) 8 + j) % 4294967296)), (380, (g % 8))]

abbrev lOut13 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 3), (194, 1), (199, 4278190080), (204, 4278198272), (207, 16), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 64), (348, 0), (349, (1 - (g + 1) / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (353, ((g + 1) % 8)), (354, 0), (355, 1), (373, ((firstRow k t.1 a v) + 64)), (375, (firstCol k t.1 a v)), (377, ((firstRow k t.1 a v) + 128)), (378, (128 * j)), (379, ((4294967297 - min (steps k) 8 + j) % 4294967296))]

abbrev lFill23 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 3), (194, 1), (199, 4278190080), (204, 4278198272), (207, 16), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 64), (348, 0), (349, (1 - g / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (354, 0), (355, 1), (373, ((firstRow k t.1 a v) + 64)), (375, (firstCol k t.1 a v)), (376, j), (416, (steps k)), (417, ((firstRow k t.1 a v) + 128)), (418, (g % 8))]

abbrev lOut23 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 3), (194, 1), (199, 4278190080), (204, 4278198272), (207, 16), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 64), (348, 0), (349, (1 - (g + 1) / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (353, ((g + 1) % 8)), (354, 0), (355, 1), (373, ((firstRow k t.1 a v) + 64)), (375, (firstCol k t.1 a v)), (376, j), (416, (steps k)), (417, ((firstRow k t.1 a v) + 128))]

abbrev lFull3 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 3), (194, 1), (199, 4278190080), (204, 4278198272), (207, 16), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 64), (348, 0), (349, (1 - g / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (353, (g % 8)), (354, 0), (355, 1)]

abbrev lHead3 {k : KLaunch} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=
  [(10, 262144), (23, 3), (193, (down2 k t.1 a v)), (194, 1), (199, 4278190080), (204, 4278198272), (207, 16), (211, 5), (212, (cx k t.1 % 2)), (213, (cy k t.1 % 2)), (240, (across2 k t.1 a v)), (241, (slice k t.1 a v)), (242, 0), (300, (field k 1968 4)), (323, (steps k)), (324, (min (steps k) 8)), (325, ((K k) + 254)), (330, 4398046773376), (331, 4398046773632), (333, (adr (mate (rk k t.1)) 0)), (340, (min (steps k) 8)), (341, (steps k - min (steps k) 8)), (342, ((4294967297 - min (steps k) 8) % 4294967296)), (346, 64), (348, 0), (349, (1 - g / 8 % 2)), (350, (v % 2)), (351, x), (352, (v / 2 % 2)), (353, (g % 8)), (354, 0), (355, 1)]

theorem ent1_01 (hr : rk k t.1 = 0) (hw : ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 448 =
    [⟨v + 1, j + 1, 453, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .acquire .cluster, false⟩, ⟨v + 1, j + 1, 456, m, .arrive 0 (fullAt (g % 8)) 49152 .release .cta, false⟩, ⟨v + 1, j + 1, 465, m, .elect, false⟩, ⟨v + 1, j + 1, 479, m + 1, .load [1] (rowsAt (g % 8) + 0) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 128) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 484, m + 1, .load [1] (rowsAt (g % 8) + 8192) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 192) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 492, m + 1, .load [1] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) (firstCol k t.1 a v + 64) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [rowTo, hr, hw, show 0 % 2 = 0 by decide, show (0 : Nat) = 0 by decide, true_and, and_true, ite_true, ite_false]; rfl

theorem ent1_00 (hr : rk k t.1 = 0) (hw : ¬ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 448 =
    [⟨v + 1, j + 1, 453, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .acquire .cluster, false⟩, ⟨v + 1, j + 1, 465, m, .elect, false⟩, ⟨v + 1, j + 1, 479, m + 1, .load [1] (rowsAt (g % 8) + 0) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 128) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 484, m + 1, .load [1] (rowsAt (g % 8) + 8192) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 192) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 492, m + 1, .load [1] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) (firstCol k t.1 a v + 64) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [rowTo, hr, hw, show 0 % 2 = 0 by decide, show (0 : Nat) = 0 by decide, true_and, and_true, ite_true, ite_false]; rfl

theorem fill1_0 (h : Setup k d) (hr : rk k t.1 = 0) {v j g x : Nat} (hx : x = if ln t = el t then 0 else 1) (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n 493 (m + 1) 2 q' (lOut10 t a x v g j) F) :
    Go k d t a (n + 45) 448 m 2 q (lFill10 t a x v g j) (load1 k t.1 (ln t) (el t) a v j g m 448 ++ F) := by
  have tail (x' u z : Nat) := fun (c : Go k d t a n 493 (m + 1) 2 { q with fl := u != 0 } (lOut10 t a x' v g j) F) =>
    show Go k d t a (n + 27) _ _ _ { q with fl := u != 0 } _ _ from dite (u = 0) (fun hu => (load1_0_b0 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simp [hu]) c).mono (show _ ≤ n + 27 by omega)) (fun hu => load1_0_b1 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simpa using hu) c)
  by_cases hw : ln t = el t
  · rw [ent1_01 hr hw]; obtain rfl : x = 0 := by rw [hx, ite_eq_left hw]
    exact load1_0_a1 h hr (.inr hj) (fun u z => tail 0 u z (cont _))
  · rw [ent1_00 hr hw]; obtain rfl : x = 1 := by rw [hx, ite_eq_right hw]
    refine (load1_0_a0 h hr (.inr hj) (fun u z => tail 1 u z (cont _))).mono (by omega)

theorem ent2_01 (hr : rk k t.1 = 0) (hw : ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 504 =
    [⟨v + 1, j + 1, 509, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .acquire .cluster, false⟩, ⟨v + 1, j + 1, 512, m, .arrive 0 (fullAt (g % 8)) 49152 .release .cta, false⟩, ⟨v + 1, j + 1, 521, m, .elect, false⟩, ⟨v + 1, j + 1, 536, m + 1, .load [1] (rowsAt (g % 8) + 0) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 128) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 541, m + 1, .load [1] (rowsAt (g % 8) + 8192) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 192) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 547, m + 1, .load [1] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) (firstCol k t.1 a v + 64) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [rowTo, hr, hw, show 0 % 2 = 0 by decide, show (0 : Nat) = 0 by decide, true_and, and_true, ite_true, ite_false]; rfl

theorem ent2_00 (hr : rk k t.1 = 0) (hw : ¬ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 504 =
    [⟨v + 1, j + 1, 509, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .acquire .cluster, false⟩, ⟨v + 1, j + 1, 521, m, .elect, false⟩, ⟨v + 1, j + 1, 536, m + 1, .load [1] (rowsAt (g % 8) + 0) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 128) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 541, m + 1, .load [1] (rowsAt (g % 8) + 8192) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 192) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 547, m + 1, .load [1] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) (firstCol k t.1 a v + 64) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [rowTo, hr, hw, show 0 % 2 = 0 by decide, show (0 : Nat) = 0 by decide, true_and, and_true, ite_true, ite_false]; rfl

theorem fill2_0 (h : Setup k d) (hr : rk k t.1 = 0) {v j g x : Nat} (hx : x = if ln t = el t then 0 else 1) (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n 548 (m + 1) 2 q' (lOut20 t a x v g j) F) :
    Go k d t a (n + 44) 504 m 2 q (lFill20 t a x v g j) (load1 k t.1 (ln t) (el t) a v j g m 504 ++ F) := by
  have tail (x' u z : Nat) := fun (c : Go k d t a n 548 (m + 1) 2 { q with fl := u != 0 } (lOut20 t a x' v g j) F) =>
    show Go k d t a (n + 26) _ _ _ { q with fl := u != 0 } _ _ from dite (u = 0) (fun hu => (load2_0_b0 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simp [hu]) c).mono (show _ ≤ n + 26 by omega)) (fun hu => load2_0_b1 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simpa using hu) c)
  by_cases hw : ln t = el t
  · rw [ent2_01 hr hw]; obtain rfl : x = 0 := by rw [hx, ite_eq_left hw]
    exact load2_0_a1 h hr (.inr hj) (fun u z => tail 0 u z (cont _))
  · rw [ent2_00 hr hw]; obtain rfl : x = 1 := by rw [hx, ite_eq_right hw]
    refine (load2_0_a0 h hr (.inr hj) (fun u z => tail 1 u z (cont _))).mono (by omega)

theorem ent1_10 (hr : rk k t.1 = 1) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 448 =
    [⟨v + 1, j + 1, 453, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .acquire .cluster, false⟩, ⟨v + 1, j + 1, 465, m, .elect, false⟩, ⟨v + 1, j + 1, 479, m + 1, .load [0, 2] (rowsAt (g % 8) + 0) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 0) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 492, m + 1, .load [0] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) (firstCol k t.1 a v + 0) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [rowTo, hr, show 1 % 2 = 1 by decide, show ¬(1 : Nat) = 0 by decide, false_and, ite_true, ite_false]; rfl

theorem fill1_1 (h : Setup k d) (hr : rk k t.1 = 1) {v j g x : Nat} (hx : x = 1) (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n 493 (m + 1) 2 q' (lOut11 t a x v g j) F) :
    Go k d t a (n + 39) 448 m 2 q (lFill11 t a x v g j) (load1 k t.1 (ln t) (el t) a v j g m 448 ++ F) := by
  have tail (x' u z : Nat) := fun (c : Go k d t a n 493 (m + 1) 2 { q with fl := u != 0 } (lOut11 t a x' v g j) F) =>
    show Go k d t a (n + 23) _ _ _ { q with fl := u != 0 } _ _ from dite (u = 0) (fun hu => (load1_1_b0 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simp [hu]) c).mono (show _ ≤ n + 23 by omega)) (fun hu => load1_1_b1 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simpa using hu) c)
  rw [ent1_10 hr]; subst hx
  exact load1_1_a0 h hr (.inr hj) (fun u z => tail 1 u z (cont _))

theorem ent2_10 (hr : rk k t.1 = 1) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 504 =
    [⟨v + 1, j + 1, 509, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .acquire .cluster, false⟩, ⟨v + 1, j + 1, 521, m, .elect, false⟩, ⟨v + 1, j + 1, 536, m + 1, .load [0, 2] (rowsAt (g % 8) + 0) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 0) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 547, m + 1, .load [0] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) (firstCol k t.1 a v + 0) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [rowTo, hr, show 1 % 2 = 1 by decide, show ¬(1 : Nat) = 0 by decide, false_and, ite_true, ite_false]; rfl

theorem fill2_1 (h : Setup k d) (hr : rk k t.1 = 1) {v j g x : Nat} (hx : x = 1) (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n 548 (m + 1) 2 q' (lOut21 t a x v g j) F) :
    Go k d t a (n + 38) 504 m 2 q (lFill21 t a x v g j) (load1 k t.1 (ln t) (el t) a v j g m 504 ++ F) := by
  have tail (x' u z : Nat) := fun (c : Go k d t a n 548 (m + 1) 2 { q with fl := u != 0 } (lOut21 t a x' v g j) F) =>
    show Go k d t a (n + 22) _ _ _ { q with fl := u != 0 } _ _ from dite (u = 0) (fun hu => (load2_1_b0 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simp [hu]) c).mono (show _ ≤ n + 22 by omega)) (fun hu => load2_1_b1 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simpa using hu) c)
  rw [ent2_10 hr]; subst hx
  exact load2_1_a0 h hr (.inr hj) (fun u z => tail 1 u z (cont _))

theorem ent1_21 (hr : rk k t.1 = 2) (hw : ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 448 =
    [⟨v + 1, j + 1, 453, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .acquire .cluster, false⟩, ⟨v + 1, j + 1, 456, m, .arrive 2 (fullAt (g % 8)) 49152 .release .cta, false⟩, ⟨v + 1, j + 1, 465, m, .elect, false⟩, ⟨v + 1, j + 1, 479, m + 1, .load [3] (rowsAt (g % 8) + 0) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 128) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 484, m + 1, .load [3] (rowsAt (g % 8) + 8192) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 192) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 492, m + 1, .load [3] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) (firstCol k t.1 a v + 64) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [rowTo, hr, hw, show 2 % 2 = 0 by decide, show (0 : Nat) = 0 by decide, true_and, and_true, ite_true, ite_false]; rfl

theorem ent1_20 (hr : rk k t.1 = 2) (hw : ¬ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 448 =
    [⟨v + 1, j + 1, 453, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .acquire .cluster, false⟩, ⟨v + 1, j + 1, 465, m, .elect, false⟩, ⟨v + 1, j + 1, 479, m + 1, .load [3] (rowsAt (g % 8) + 0) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 128) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 484, m + 1, .load [3] (rowsAt (g % 8) + 8192) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 192) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 492, m + 1, .load [3] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) (firstCol k t.1 a v + 64) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [rowTo, hr, hw, show 2 % 2 = 0 by decide, show (0 : Nat) = 0 by decide, true_and, and_true, ite_true, ite_false]; rfl

theorem fill1_2 (h : Setup k d) (hr : rk k t.1 = 2) {v j g x : Nat} (hx : x = if ln t = el t then 0 else 1) (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n 493 (m + 1) 2 q' (lOut12 t a x v g j) F) :
    Go k d t a (n + 45) 448 m 2 q (lFill12 t a x v g j) (load1 k t.1 (ln t) (el t) a v j g m 448 ++ F) := by
  have tail (x' u z : Nat) := fun (c : Go k d t a n 493 (m + 1) 2 { q with fl := u != 0 } (lOut12 t a x' v g j) F) =>
    show Go k d t a (n + 27) _ _ _ { q with fl := u != 0 } _ _ from dite (u = 0) (fun hu => (load1_2_b0 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simp [hu]) c).mono (show _ ≤ n + 27 by omega)) (fun hu => load1_2_b1 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simpa using hu) c)
  by_cases hw : ln t = el t
  · rw [ent1_21 hr hw]; obtain rfl : x = 0 := by rw [hx, ite_eq_left hw]
    exact load1_2_a1 h hr (.inr hj) (fun u z => tail 0 u z (cont _))
  · rw [ent1_20 hr hw]; obtain rfl : x = 1 := by rw [hx, ite_eq_right hw]
    refine (load1_2_a0 h hr (.inr hj) (fun u z => tail 1 u z (cont _))).mono (by omega)

theorem ent2_21 (hr : rk k t.1 = 2) (hw : ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 504 =
    [⟨v + 1, j + 1, 509, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .acquire .cluster, false⟩, ⟨v + 1, j + 1, 512, m, .arrive 2 (fullAt (g % 8)) 49152 .release .cta, false⟩, ⟨v + 1, j + 1, 521, m, .elect, false⟩, ⟨v + 1, j + 1, 536, m + 1, .load [3] (rowsAt (g % 8) + 0) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 128) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 541, m + 1, .load [3] (rowsAt (g % 8) + 8192) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 192) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 547, m + 1, .load [3] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) (firstCol k t.1 a v + 64) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [rowTo, hr, hw, show 2 % 2 = 0 by decide, show (0 : Nat) = 0 by decide, true_and, and_true, ite_true, ite_false]; rfl

theorem ent2_20 (hr : rk k t.1 = 2) (hw : ¬ln t = el t) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 504 =
    [⟨v + 1, j + 1, 509, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .acquire .cluster, false⟩, ⟨v + 1, j + 1, 521, m, .elect, false⟩, ⟨v + 1, j + 1, 536, m + 1, .load [3] (rowsAt (g % 8) + 0) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 128) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 541, m + 1, .load [3] (rowsAt (g % 8) + 8192) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 192) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 547, m + 1, .load [3] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) (firstCol k t.1 a v + 64) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [rowTo, hr, hw, show 2 % 2 = 0 by decide, show (0 : Nat) = 0 by decide, true_and, and_true, ite_true, ite_false]; rfl

theorem fill2_2 (h : Setup k d) (hr : rk k t.1 = 2) {v j g x : Nat} (hx : x = if ln t = el t then 0 else 1) (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n 548 (m + 1) 2 q' (lOut22 t a x v g j) F) :
    Go k d t a (n + 44) 504 m 2 q (lFill22 t a x v g j) (load1 k t.1 (ln t) (el t) a v j g m 504 ++ F) := by
  have tail (x' u z : Nat) := fun (c : Go k d t a n 548 (m + 1) 2 { q with fl := u != 0 } (lOut22 t a x' v g j) F) =>
    show Go k d t a (n + 26) _ _ _ { q with fl := u != 0 } _ _ from dite (u = 0) (fun hu => (load2_2_b0 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simp [hu]) c).mono (show _ ≤ n + 26 by omega)) (fun hu => load2_2_b1 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simpa using hu) c)
  by_cases hw : ln t = el t
  · rw [ent2_21 hr hw]; obtain rfl : x = 0 := by rw [hx, ite_eq_left hw]
    exact load2_2_a1 h hr (.inr hj) (fun u z => tail 0 u z (cont _))
  · rw [ent2_20 hr hw]; obtain rfl : x = 1 := by rw [hx, ite_eq_right hw]
    refine (load2_2_a0 h hr (.inr hj) (fun u z => tail 1 u z (cont _))).mono (by omega)

theorem ent1_30 (hr : rk k t.1 = 3) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 448 =
    [⟨v + 1, j + 1, 453, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .acquire .cluster, false⟩, ⟨v + 1, j + 1, 465, m, .elect, false⟩, ⟨v + 1, j + 1, 479, m + 1, .load [0, 2] (rowsAt (g % 8) + 8192) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 64) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 492, m + 1, .load [2] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) (firstCol k t.1 a v + 0) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [rowTo, hr, show 3 % 2 = 1 by decide, show ¬(1 : Nat) = 0 by decide, false_and, ite_true, ite_false]; rfl

theorem fill1_3 (h : Setup k d) (hr : rk k t.1 = 3) {v j g x : Nat} (hx : x = 1) (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n 493 (m + 1) 2 q' (lOut13 t a x v g j) F) :
    Go k d t a (n + 39) 448 m 2 q (lFill13 t a x v g j) (load1 k t.1 (ln t) (el t) a v j g m 448 ++ F) := by
  have tail (x' u z : Nat) := fun (c : Go k d t a n 493 (m + 1) 2 { q with fl := u != 0 } (lOut13 t a x' v g j) F) =>
    show Go k d t a (n + 23) _ _ _ { q with fl := u != 0 } _ _ from dite (u = 0) (fun hu => (load1_3_b0 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simp [hu]) c).mono (show _ ≤ n + 23 by omega)) (fun hu => load1_3_b1 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simpa using hu) c)
  rw [ent1_30 hr]; subst hx
  exact load1_3_a0 h hr (.inr hj) (fun u z => tail 1 u z (cont _))

theorem ent2_30 (hr : rk k t.1 = 3) {v j g : Nat} : load1 k t.1 (ln t) (el t) a v j g m 504 =
    [⟨v + 1, j + 1, 509, m, .wait (emptyAt (g % 8)) (odd (g / 8)) .acquire .cluster, false⟩, ⟨v + 1, j + 1, 521, m, .elect, false⟩, ⟨v + 1, j + 1, 536, m + 1, .load [0, 2] (rowsAt (g % 8) + 8192) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + 64) (slice k t.1 a v), true⟩, ⟨v + 1, j + 1, 547, m + 1, .load [2] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) (firstCol k t.1 a v + 0) (slice k t.1 a v), true⟩] := by
  unfold load1; simp only [rowTo, hr, show 3 % 2 = 1 by decide, show ¬(1 : Nat) = 0 by decide, false_and, ite_true, ite_false]; rfl

theorem fill2_3 (h : Setup k d) (hr : rk k t.1 = 3) {v j g x : Nat} (hx : x = 1) (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n 548 (m + 1) 2 q' (lOut23 t a x v g j) F) :
    Go k d t a (n + 38) 504 m 2 q (lFill23 t a x v g j) (load1 k t.1 (ln t) (el t) a v j g m 504 ++ F) := by
  have tail (x' u z : Nat) := fun (c : Go k d t a n 548 (m + 1) 2 { q with fl := u != 0 } (lOut23 t a x' v g j) F) =>
    show Go k d t a (n + 22) _ _ _ { q with fl := u != 0 } _ _ from dite (u = 0) (fun hu => (load2_3_b0 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simp [hu]) c).mono (show _ ≤ n + 22 by omega)) (fun hu => load2_3_b1 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simpa using hu) c)
  rw [ent2_30 hr]; subst hx
  exact load2_3_a0 h hr (.inr hj) (fun u z => tail 1 u z (cont _))

end
end Lachesis.Gemm

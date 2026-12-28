import Kernels.FA4SplitContext.CombineStart
import Kernels.FA4SplitContext.CombineLoad

/-! # Choosing the reply tables

The log and ring tables are slices of the preceding launch's actual
stores. Reduction operands and weights are the chosen floating-point
results observed in this CTA. Arbitrary defaults cover unused entries.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec

variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k n l m b pc : Nat}

def Stored (H : History c S p f a) (x w j v : Nat) : Prop :=
  ∃ t : S.Thread, t.1.val = 2 ∧ t.2.1.val = x ∧ t.2.2.val/32 = w ∧ t.2.2.val%32 = j ∧
    ∃ e i, 0 < H.barIndex t i ∧
      H.X.ev e = .own t (t,i) 0 (.acc ⟨logBytes t,.write .weak v⟩)

open Classical in
noncomputable def stored (H : History c S p f a) (x w j : Nat) :=
  if h : ∃ v, Stored H x w j v then h.choose else 0

noncomputable def expectedLog (H : History c S p f a) (t : S.Thread) (b j : Nat) :=
  word H (c.base .logs + 4*c.logIndex (token c t b) (head c t b) j)

noncomputable def expectedVector (H : History c S p f a) (t : S.Thread) (b k j : Nat) :=
  word H (c.base .part + 4*c.vector (token c t b) (head c t b) (4*(t.2.2.val%32)) k + 4*j)

noncomputable def expected (H : History c S p f a) (t : S.Thread) (b : Nat) : Replies where
  log := expectedLog H t b
  max k := spoken H t.2.1.val (t.2.2.val/32) (scanCount b + peakAt k)
  sums k := spoken H t.2.1.val (t.2.2.val/32) (scanCount b + sumAt k)
  weight := stored H t.2.1.val (t.2.2.val/32)
  lo k := halves (expectedVector H t b k) 0
  hi k := halves (expectedVector H t b k) 2

theorem expected_same (H : History c S p f a) (b : Nat) {u : S.Thread}
    (ux : u.2.1.val = t.2.1.val) (uw : u.2.2.val/32 = t.2.2.val/32) :
    (expected H u b).log = (expected H t b).log ∧
    (expected H u b).max = (expected H t b).max ∧
    (expected H u b).sums = (expected H t b).sums ∧
    (expected H u b).weight = (expected H t b).weight := by
  simp only [expected,ux,uw,and_true]
  funext j
  simp only [expectedLog,token,head,flat,startRow,ux,uw]

theorem padded_same (H : History c S p f a) (b : Nat) {u : S.Thread}
    (ux : u.2.1.val = t.2.1.val) (uw : u.2.2.val/32 = t.2.2.val/32) :
    (expected H u b).padded (c.count b) = (expected H t b).padded (c.count b) := by
  funext j
  simp only [Replies.padded,(expected_same H b ux uw).1]

abbrev Lane (H : History c S p f a) (t : S.Thread) (b : Nat) (z : State) :=
  Path H t (trace t c p a b (expected H t b)) z 790

theorem lane (H : History c S p f a) (A : Active c t b) : ∃ z, Nonempty (Lane H t b z) :=
  path H A.third A.request A.lo A.hi _

end Lachesis.FA4SplitContext.Combine

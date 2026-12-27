import Kernels.SparseAttention.OutputAddress

/-! # CTA publication of each batch -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow Output

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {b : Regs} {q : Tree}
  {r i j n m a : Nat} {live : Bool}

namespace Output

noncomputable def resume (t : Thread k) (r i j : Nat) (live : Bool) (a : Nat) : Regs :=
  (if j = 3 then [] else dead (j+1) live) ++ regs t (i%3) (j+1) live a ++ base t r i

noncomputable def offer (t : Thread k) (r i j : Nat) (live : Bool) (a : Nat) : Regs :=
  (testReg j,ind (1 < wp t)) :: resume t r i j live a

def sendPC (j : Nat) := electPC j - 4

def publishPC (j : Nat) := if j = 0 then 1533 else loadPC j+171

def pubCost (j : Nat) := sendPC j - publishPC j

theorem upper {z : Regs} {bound : Nat}
    (low : ∀ x v, b.lookup x = some v → x < 1557) (hb : 1557 ≤ bound)
    (ok : z.all (fun p => p.1 < bound) = true) :
    ∀ x v, (z ++ b).lookup x = some v → x < bound := by
  intro x v hx
  rw [List.lookup_append] at hx
  cases h : z.lookup x with
  | some w => exact Walk.low ok x w h
  | none => rw [h,Option.none_or] at hx; exact (low x v hx).trans_le hb

end Output

namespace Walk

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option pp.maxSteps 150

theorem oDrop {z : Regs} {pc bound : Nat} (cut : Nat)
    (cont : Walk (env k d t) n pc m z q)
    (low : ∀ x v, z.lookup x = some v → x < bound)
    (fresh : (b.take cut).all (fun p => bound ≤ p.1) = true) (tail : b.drop cut = z) :
    Walk (env k d t) n pc m b q := by
  refine carry (keep := []) cut cont low ?_ tail trivial
  simpa only [List.lookup_nil,Option.isSome_none,Bool.or_false] using fresh

theorem oBarrier (h : Setup k d) (hw : wp t < 4) (hj : j < 4)
    (low : ∀ x v, b.lookup x = some v → x < 1557)
    (cont : Walk (env k d t) n (sendPC j) (m+1) (offer t r i j live a ++ b) q) :
    Walk (env k d t) (n+pubCost j) (publishPC j) m
      ((done t (i%3) j live a ++ base t r i) ++ b) (Tree.oBarrier t j q) := by
  have ht := h.ofText t
  have sh : AluOp.apply (.shl 32) [i%3,16] = 65536*(i%3) := by
    rw [a_shl (P := 65536) rfl]; omega
  have sc : AluOp.apply (.add 32) [1024,65536*(i%3)] = adr (65536*(i%3)) := by
    rw [a_add]; unfold adr; omega
  have wh : AluOp.apply (.shl 32) [wp t,14] = 16384*wp t := by
    rw [a_shl (P := 16384) rfl]; omega
  have add : AluOp.apply (.add 32) [adr (65536*(i%3)),16384*wp t] = source t (i%3) := by
    rw [a_add]; unfold source adr; omega
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl|rfl|rfl|rfl <;> (
    refine fence h rfl rfl ?_
    iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_)
  · refine bar h (x := .all) rfl rfl rfl rfl ?_
    refine Go.alu ht (ns := [i%3,16]) rfl rfl (by cases live <;> rfl) rfl rfl sh ?_
    refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu ht rfl rfl rfl rfl rfl sc ?_
    refine Go.alu ht (ns := [wp t,14]) rfl rfl (by cases live <;> rfl) rfl rfl wh ?_
    refine Go.alu ht rfl rfl rfl rfl rfl add ?_
    cases live
    · refine carry 90 cont low rfl rfl ?_
      repeat' first | refine And.intro rfl ?_ | exact True.intro
    · refine carry 26 cont low rfl rfl ?_
      repeat' first | refine And.intro rfl ?_ | exact True.intro
  · refine bar h (x := .all) rfl rfl rfl rfl ?_
    cases live <;> exact oDrop 2 cont (upper (bound := 2118) low (by decide) rfl) rfl rfl
  · refine bar h (x := .all) rfl rfl rfl rfl ?_
    cases live <;> exact oDrop 2 cont (upper (bound := 2324) low (by decide) rfl) rfl rfl
  · refine fence h rfl rfl ?_
    refine bar h (x := .all) rfl rfl rfl rfl ?_
    exact oDrop 2 cont (upper (bound := 2466) low (by decide) rfl) rfl rfl

end Walk
end Lachesis.SparseAttention

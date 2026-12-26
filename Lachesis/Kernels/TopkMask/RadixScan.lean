import Kernels.TopkMask.RadixFlow
import Kernels.TopkMask.Instructions
import Kernels.TopkMask.Bar
import Kernels.TopkMask.RangeShared

/-! # The eight suffix stages, one block of instructions

After the first global copy the text repeats eleven decoded instructions
per scan distance. The register numbers move by three. All lanes meet
on both sides of each store, even those which skip every load and store.
The low registers stay live across all eight stages. -/

namespace Lachesis.TopkMask.Radix.Scan
open Front Flow

def pc (a : Nat) := 469 + 11*a
abbrev readEnd (a : Nat) := pc a + 7
abbrev writeEnd (a : Nat) := pc a + 10
def dest (a : Nat) := 381 + 3*a

/-- K586 tests equality. K599 and subsequent distances instead use
an unsigned comparison with the largest lane which has a neighbor. -/
def cmp (a : Nat) : AluOp :=
  .setp (if a = 0 then .eq else .gt) 32 (a == 0)

def limit (a : Nat) : Nat := if a = 0 then 255 else 255 - 2^a

/-- Each instruction number here refers to the actual decoded text. -/
structure Lines (a : Nat) : Prop where
  start : text.line (pc a) = (none, .alu .mov (dest a) [.imm 0])
  left : text.line (pc a + 1) = (some (306,true), .bra (readEnd a))
  test : text.line (pc a + 2) = (none, .alu (cmp a) (dest a + 1) [.reg 16, .imm (limit a)])
  self : text.line (pc a + 3) =
    (none, .ld .weak (.sp .shared) 4 [dest a] (.disp 43 32 1024))
  edge : text.line (pc a + 4) = (some (dest a + 1,true), .bra (readEnd a))
  other : text.line (pc a + 5) =
    (none, .ld .weak (.sp .shared) 4 [dest a + 2] (.disp 43 32 (1024 + 4 * 2^a : Nat)))
  add : text.line (pc a + 6) =
    (none, .alu (.add 32) (dest a) [.reg (dest a + 2), .reg (dest a)])
  before : text.line (readEnd a) = (none, .bar (.imm 0) (.imm 0) .sync)
  skip : text.line (pc a + 8) = (some (306,true), .bra (writeEnd a))
  save : text.line (pc a + 9) =
    (none, .st .weak (.sp .shared) 4 (.disp 43 32 1024) [.reg (dest a)])
  after : text.line (writeEnd a) = (none, .bar (.imm 0) (.imm 0) .sync)

theorem lines {a : Nat} (ha : a < 8) : Lines a := by
  interval_cases a <;> constructor <;> rfl

theorem neighbor {a u : Nat} (ha : a < 8) (hu : u < 256) :
    (cmp a).apply [u, limit a] = ind (256 ≤ u + 2^a) := by
  by_cases zero : a = 0
  · subst a
    change AluOp.apply (.setp .eq 32 true) [u,255] = _
    rw [setp_s32 (by omega) (by decide)]
    simp only [Cmp.test, beq_iff_eq, Int.ofNat_inj, ind]
    split_ifs <;> omega
  · have pow : 2^a ≤ 128 := Nat.pow_le_pow_right (by decide) (by omega : a ≤ 7)
    simp only [cmp, limit, zero, ↓reduceIte, beq_eq_false_iff_ne.mpr zero, a_gtu]
    rw [Nat.mod_eq_of_lt (by omega : u < 2^32),
      Nat.mod_eq_of_lt ((Nat.sub_le 255 (2^a)).trans_lt (by decide : 255 < 2^32))]
    have := Nat.sub_add_cancel (pow.trans (by decide : 128 ≤ 255))
    unfold ind
    split_ifs <;> omega

variable {S : Launches} (t : S.Thread)

/-- Byte list of one scan register in the dynamic shared allocation. -/
def word (i : Nat) : List (Option Nat × Loc) :=
  (List.range 4).map fun b =>
    (some t.1.val, Loc.byte smem (some (t.2.1.val, none)) (1024 + 4*i + b))

theorem elems (H : History S) {i : Nat} (hi : i < 256) :
    (S.prog.env t).elems (.sp .shared) 4 1 (1040 + (1024 + 4*i)) = some [word t i] := by
  obtain ⟨_, h⟩ := H.call t.1
  rw [Env.elems_one, h.shared_word (H.program _) t.2 (by rw [h.shared]; omega) (by omega)]
  rfl

/-- The second half is the same whether a neighbor was read or not. -/
def finish (a v : Nat) (tail : Route) : Route :=
  let e := S.prog.env t
  let next := Bar.sync e (writeEnd a) tail
  Bar.sync e (readEnd a)
    (if t.2.2.val < 256 then
      Script.put (pc a + 9) (Action.writes .weak [word t t.2.2.val] [v]) next
    else next)

def stage (a : Nat) (tail : Route) : Route :=
  let u := t.2.2.val
  if u < 256 then
    Script.ask (pc a + 3) fun m x p =>
      let v := (x.own 0).loaded 4 (p.num 0)
      (Action.reads [word t u] x, m,
        if u + 2^a < 256 then
          Script.ask (pc a + 5) fun m y r =>
            let w := (y.own 0).loaded 4 (r.num 0)
            (Action.reads [word t (u + 2^a)] y, m, finish t a (AluOp.apply (.add 32) [w,v]) tail)
        else finish t a v tail)
  else finish t a 0 tail

/-- Starting at distance 2^a, run count consecutive stages. -/
def script (tail : Route) (a : Nat) : Nat → Route
  | 0 => tail
  | count + 1 => stage t a (script tail (a+1) count)

end Lachesis.TopkMask.Radix.Scan
#print axioms Lachesis.TopkMask.Radix.Scan.lines
#print axioms Lachesis.TopkMask.Radix.Scan.neighbor
#print axioms Lachesis.TopkMask.Radix.Scan.elems

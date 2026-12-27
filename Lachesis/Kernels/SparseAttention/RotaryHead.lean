import Kernels.SparseAttention.RotaryRegs

/-! # The rotary thread's addresses

The lane calculation is a closed computation on 64 inputs. Check the
decoded arithmetic directly, including the swizzle of the generic
shared address. The remaining seven pieces differ by steps of 512. -/

namespace Lachesis.SparseAttention
open Front Flow

def Tree.rotaryStart (k : KLaunch) (q : Tree) : Tree :=
  param k 72 8 <| param k 24 4 <| param k 56 8 <| param k 96 4 <|
    param k 48 8 <| param k 88 4 <| param k 4 4 q

namespace Walk
open Rotary
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option pp.maxSteps 300
variable {k : KLaunch} {d : KDecoded} {th : Thread k} {m n l : Nat} {q : Tree}

private theorem coords {b : Regs} {x y z : Nat}
    (hx : b.lookup 3171 = some x) (hy : b.lookup 3172 = some y) (hz : b.lookup 3203 = some z)
    (e : x = l%8 ∧ y = l/8 ∧ z = 2^40 + adr (offset l 0)) :
    Keeps b [(3171,l%8),(3172,l/8),(3203,2^40 + adr (offset l 0))] :=
  ⟨hx.trans (congrArg some e.1),hy.trans (congrArg some e.2.1),
    hz.trans (congrArg some e.2.2),trivial⟩

private theorem rotaryLane (h : Setup k d) (hl : l < 64)
    (cont : Walk (env k d th) n 3039 m
      [(1,th.1),(3,2^18),(3171,l%8),(3172,l/8),(3203,2^40 + adr (offset l 0))] q) :
    Walk (env k d th) (n+38) 3001 m [(5,320+l),(1,th.1),(3,2^18)] q := by
  have T := h.ofText th
  iterate 38 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ cont
  refine And.intro rfl (And.intro rfl (coords (l := l) rfl rfl rfl ?_))
  clear cont
  revert l
  decide +kernel

private theorem shift_offset :
    ∀ l < 64, ∀ g < 8, AluOp.apply (.add 32) [adr (offset l 0),512*g] =
      adr (offset l g) := by decide +kernel

private theorem rotaryBase (h : Setup k d) (hl : l < 64)
    (cont : Walk (env k d th) n 3064 m (row k l th.1 0 0) q) :
    Walk (env k d th) (n+25) 3039 m
      [(1,th.1),(3,2^18),(3171,l%8),(3172,l/8),(3203,2^40 + adr (offset l 0))]
      (Tree.rotaryStart k q) := by
  have T := h.ofText th
  have conv : ∀ l < 64, AluOp.apply (.cvt 64 16 true) [l/8] = l/8 := by decide +kernel
  have pitch : ∀ l < 64, AluOp.apply (.mulWide 16 true) [l%8,8] = 8*(l%8) := by decide +kernel
  have lo : adr (offset l 0) < 2^24 := by
    have := (fit hl (g := 0) (by decide)).1
    unfold smBytes at this; unfold adr; omega
  have room : Arr.ids.addr k + 128 < 2^64 := by
    have ha := h.area .ids
    simp only [Arr.size] at ha
    have := h.host.grid.1
    omega
  refine Go.alu T rfl rfl rfl rfl rfl (w := th.1) rfl ?_
  refine param h (o := 72) rfl rfl rfl (by decide) ?_
  refine param h (o := 24) rfl rfl rfl (by decide) ?_
  refine param h (o := 56) rfl rfl rfl (by decide) ?_
  refine param h (o := 96) rfl rfl rfl (by decide) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (conv l hl) ?_
  refine param h (o := 48) rfl rfl rfl (by decide) ?_
  refine param h (o := 88) rfl rfl rfl (by decide) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (pitch l hl) ?_
  refine param h (o := 4) rfl rfl rfl (by decide) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (offset l 0)) ?_ ?_
  · rw [a_sub_nat (by omega) (by omega)]; omega
  refine Go.alu T rfl rfl rfl rfl rfl (w := 1) ?_ ?_
  · rw [a_ltu]; exact ind_one (by omega)
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (offset l 0)) (by rw [a_add]; omega) ?_
  refine Go.alu T rfl rfl rfl rfl (div_ok (by decide)) (w := adr (offset l 0))
    (by rw [a_div_nat (by omega) (by decide), Nat.div_one]) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (offset l 0)) (by rw [a_cvt]; omega) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (shift_offset l hl 1 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (shift_offset l hl 2 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (shift_offset l hl 3 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (shift_offset l hl 4 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (shift_offset l hl 5 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (shift_offset l hl 6 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl (shift_offset l hl 7 (by decide)) ?_
  refine Go.alu T rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt room)) ?_
  iterate 2 refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  rw [h.host.topk, h.host.strides.1, h.host.strides.2]
  refine Go.sel ?_ cont
  repeat' first | exact True.intro | refine And.intro rfl ?_

theorem rotaryHead (h : Setup k d) (ht : 320 ≤ th.2.val)
    (cont : Walk (env k d th) n 3064 m (row k (th.2.val-320) th.1 0 0) q) :
    Walk (env k d th) (n+66) 2998 m (common th) (Tree.rotaryStart k q) := by
  have T := h.ofText th
  have hu := h.thread th
  have hw : wp th = 10 ∨ wp th = 11 := by unfold wp; omega
  refine Go.alu T rfl rfl rfl rfl rfl (w := 10) ?_ ?_
  · rcases hw with he|he <;> rw [he] <;> rfl
  refine Go.alu T rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.past T rfl rfl rfl rfl ?_
  have hl : th.2.val-320 < 64 := by omega
  refine Go.sel ?_ (rotaryLane h hl (rotaryBase h hl cont))
  rw [Nat.add_sub_of_le ht]
  exact ⟨rfl,rfl,rfl,trivial⟩

end Walk
end Lachesis.SparseAttention

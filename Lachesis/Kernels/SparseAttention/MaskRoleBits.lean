import Kernels.SparseAttention.Input
import Proofs.Kit.Flow.Arith

/-! # Eight signed slot tests in one mask byte

The high bit is formed as the 16-bit value 0xff80. Its sign extension
disappears in the byte store. The low bit uses predicate conjunctions
where the other seven use three conditional moves. -/

namespace Lachesis.SparseAttention
open Front Flow

def maskByte (k : KLaunch) (r i : Nat) : Nat :=
  ofBits 8 fun j => selected k r (i+j)

namespace MaskRole
variable {k : KLaunch} {d : KDecoded} {r i : Nat}

private theorem selected_iff (h : Setup k d) (hr : r < rows k) (hi : i < 2048) :
    selected k r i = true ↔
      toInt 32 4294967295 < toInt 32 (slot k r i) ∧
      toInt 32 (slot k r i) < toInt 32 (pool k) ∧
      toInt 32 i < toInt 32 (count k r) := by
  have hs : slot k r i < 2^32 := Box.word_lt k _
  have := h.pool_lt
  have := h.host.bounded r hr
  simp only [selected, Bool.and_eq_true, decide_eq_true_eq, toInt]
  split_ifs <;> omega

theorem choose (h : Setup k d) (hr : r < rows k) (hi : i < 2048) (n : Nat) :
    let s := slot k r i
    let positive := AluOp.apply (.setp .gt 32 true) [s,4294967295]
    let inside := AluOp.apply (.setp .lt 32 true) [s,pool k]
    let live := AluOp.apply (.setp .lt 32 true) [i,count k r]
    let x := AluOp.apply .selp [n,0,live]
    let y := AluOp.apply .selp [x,0,inside]
    AluOp.apply .selp [y,0,positive] = if selected k r i then n else 0 := by
  simp only [a_gts, a_lts, a_sel_ind, selected_iff h hr hi, ite_and]

theorem low (h : Setup k d) (hr : r < rows k) (hi : i < 2048) :
    let s := slot k r i
    let positive := AluOp.apply (.setp .gt 32 true) [s,4294967295]
    let inside := AluOp.apply (.setp .lt 32 true) [s,pool k]
    let live := AluOp.apply (.setp .lt 32 true) [i,count k r]
    let x := AluOp.apply (.and 1) [inside,live]
    let y := AluOp.apply (.and 1) [x,positive]
    AluOp.apply .selp [1,0,y] = if selected k r i then 1 else 0 := by
  simp only [a_gts, a_lts, ind_and, a_sel_ind, selected_iff h hr hi]
  exact if_congr and_comm rfl rfl

/-- The register just before truncation. -/
def packed (s : Nat → Bool) :=
  [6,5,4,3,2,1,0].foldl (fun w j => AluOp.apply (.or 16) [w, if s j then 2^j else 0])
    (if s 7 then 65408 else 0)

set_option maxHeartbeats 2000000 in
private theorem patterns : ∀ a b c d e f g h : Bool,
    let s := fun i => [a,b,c,d,e,f,g,h].getD i false
    packed s % 2^8 = ofBits 8 s ∧
    ∀ j : Fin 8, (ofBits 8 s).testBit j = s j := by
  decide +kernel

theorem stored (k : KLaunch) (r i : Nat) :
    packed (fun j => selected k r (i+j)) % 2^8 = maskByte k r i :=
  (patterns (selected k r (i+0)) (selected k r (i+1)) (selected k r (i+2)) (selected k r (i+3))
    (selected k r (i+4)) (selected k r (i+5)) (selected k r (i+6)) (selected k r (i+7))).1

theorem tested (k : KLaunch) (r i : Nat) {j : Nat} (hj : j < 8) :
    (maskByte k r i).testBit j = selected k r (i+j) := by
  have a := (patterns (selected k r (i+0)) (selected k r (i+1)) (selected k r (i+2))
    (selected k r (i+3)) (selected k r (i+4)) (selected k r (i+5)) (selected k r (i+6))
    (selected k r (i+7))).2 ⟨j,hj⟩
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact a

end MaskRole

theorem Walk.unpackPair {k : KLaunch} {d : KDecoded} {t : Thread k} {q : Tree}
    {pc n m r i x y : Nat} {b : Regs} {a : Src Nat} (h : Setup k d)
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none, .unpack 32 [x,y] a))
    (ha : opd 0 b a = some (slot k r i + 2^32 * slot k r (i+1)))
    (cont : Walk (env k d t) n (pc+1) m ((y,slot k r (i+1))::(x,slot k r i)::b) q) :
    Walk (env k d t) (n+1) pc m b q := by
  have hl : slot k r i < 2^32 := Box.word_lt k _
  have hh : slot k r (i+1) < 2^32 := Box.word_lt k _
  refine Go.unpack (h.ofText t) hp hc ha ?_
  rw [show bits (slot k r i + 2^32*slot k r (i+1)) 0 32 = slot k r i by unfold bits; omega,
      show bits (slot k r i + 2^32*slot k r (i+1)) 32 32 = slot k r (i+1) by unfold bits; omega]
  exact cont

end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.MaskRole.tested

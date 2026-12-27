import Kernels.SparseAttention.SoftRead
import Kernels.SparseAttention.MaskUse

/-! # Eight reads, sixteen packed additions, then release the mask -/

namespace Lachesis.SparseAttention.Walk
open Front Flow Soft
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

local macro "four_scores" h:term:max hw:term:max T:term:max
    s:ident hs:ident z:ident hz:ident : tactic =>
  `(tactic| (
    refine Go.alu $T rfl rfl rfl rfl rfl rfl ?_
    refine softRead $h $hw (by decide) rfl rfl rfl rfl fun _ _ => ?_
    refine Go.any $T rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun $s $hs => ?_
    refine Go.alu $T rfl rfl rfl rfl rfl rfl ?_
    refine Go.any $T rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun $z $hz => ?_))

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

theorem softAdd (h : Setup k d) {a word n m : Nat} {b : Regs} {f : Nat → Nat}
    {next : (Nat → Nat) → Tree} (hw : wp t < 4)
    (live : ∀ x v, b.lookup x = some v → x < 228)
    (base : b.lookup 208 = some 1024) (w : b.lookup 206 = some (4096*wp t))
    (l : b.lookup 212 = some (16*ln t)) (stage : b.lookup 132 = some (adr (8*(a%3))))
    (cont : ∀ score, Walk (env k d t) n 460 m (sums score ++ b) (next score)) :
    Walk (env k d t) (n+44) 416 m (masked word f ++ b)
      (Tree.softAdd t a (fun i => if word.testBit i then f i else negInf) next) := by
  have T := h.ofText t
  have hl : ln t < 32 := Nat.mod_lt _ (by decide)
  refine Go.alu T rfl rfl (valsPair base w) rfl rfl (w := adr (4096*wp t))
    (by rw [a_add]; unfold adr; omega) ?_
  refine Go.alu T rfl rfl (valsPair rfl l) rfl rfl (w := adr (4096*wp t + 16*ln t))
    (by rw [a_add]; unfold adr; omega) ?_
  four_scores h hw T s0 g0 s1 g1
  four_scores h hw T s2 g2 s3 g3
  four_scores h hw T s4 g4 s5 g5
  four_scores h hw T s6 g6 s7 g7
  four_scores h hw T s8 g8 s9 g9
  four_scores h hw T s10 g10 s11 g11
  four_scores h hw T s12 g12 s13 g13
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine softRead h hw (by decide) rfl rfl rfl rfl fun _ _ => ?_
  refine Go.any T rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun s14 g14 => ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine remember h rfl rfl rfl rfl (AluOp.gives_total _ (by decide) _) fun s15 g15 => ?_
  let score := fun i => [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15].getD i 0
  refine ⟨score,?_,?_⟩
  · intro i hi
    rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨
      i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exact g0
    exact g1
    exact g2
    exact g3
    exact g4
    exact g5
    exact g6
    exact g7
    exact g8
    exact g9
    exact g10
    exact g11
    exact g12
    exact g13
    exact g14
    exact g15
  refine Go.alu T rfl rfl (valsPair stage rfl) rfl rfl (w := adr (229600+8*(a%3)))
    (by rw [a_add]; unfold adr; omega) ?_
  refine arrive h rfl rfl (.inl rfl) ?_ rfl rfl (by unfold smBytes; omega) fun _ => ?_
  · change some (ofInt 32 (((adr (229600+8*(a%3))) : Int) + 0)) = _
    rw [add_zero,ofInt_nat (by unfold adr; omega : adr (229600+8*(a%3)) < 2^32)]
  refine carry 84 (cont score) live rfl rfl ?_
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Lachesis.SparseAttention.Walk

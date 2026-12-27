import Kernels.SparseAttention.OutputWords
import Kernels.SparseAttention.Tree

/-! # Four lines for two normalized outputs -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow Output

private theorem scalar {x a p : Nat} (h : G .mul [x%2^32,a] p) : G .mul [x,a] p := by
  have lanes : (op .mul).lanes [x%2^32,a] = (op .mul).lanes [x,a] := by
    simp only [op,AluOp.lanes,List.range_one,List.map_cons,List.map_nil,
      Nat.zero_mul,pow_zero,Nat.div_one,Float.f32_ex_mod]
  unfold op at lanes
  simpa only [G,op,AluOp.gives,AluOp.unspec,AluOp.apply,lanes] using h

def Output.masked (live : Bool) (x : Nat) := if live then x else 0

theorem Walk.oPair {k : KLaunch} {d : KDecoded} {t : Thread k} {b : Regs}
    {n pc m x y a c f lo hi dst : Nat} {q : Tree} {u v : Src Nat}
    (h : Setup k d) (live : Bool) (ha : a < 2^32)
    (h0 : Nat.blt pc Site.length = true)
    (l0 : line pc = (none,.alu (.pack 32) c [u,v]))
    (h1 : Nat.blt (pc+1) Site.length = true)
    (l1 : line (pc+1) = (none,.alu times f [.reg c,.reg 1640]))
    (h2 : Nat.blt (pc+2) Site.length = true)
    (l2 : line (pc+2) = (none,.unpack 32 [lo,hi] (.reg f)))
    (h3 : Nat.blt (pc+3) Site.length = true)
    (l3 : line (pc+3) = (none,.alu roundPair dst [.reg hi,.reg lo]))
    (sel : c ≠ 1640 ∧ lo ≠ hi)
    (hv : vals 0 b [u,v] = some [x,y])
    (hs : b.lookup 1640 = some (cat 32 a a))
    (hd : live = false → x = 0 ∧ y = 0 ∧ a = one)
    (cont : ∀ p w, Output.Pair x y a p w → Walk (env k d t) n (pc+4) m
      ((dst,w)::(hi,masked live (bits p 32 32))::(lo,masked live (bits p 0 32))::(f,p)::(c,cat 32 y x)::b) q) :
    Walk (env k d t) (n+4) pc m b q := by
  have ht := h.ofText t
  refine Go.alu ht h0 l0 hv rfl rfl (w := cat 32 y x) rfl ?_
  refine Go.any ht h1 l1 (ns := [cat 32 y x,cat 32 a a]) ?_ rfl (times_total _) ?_
  · simp [vals,opd,List.lookup_cons,hs,beq_eq_false_iff_ne.mpr (Ne.symm sel.1)]
  intro p hm
  refine Go.unpack ht h2 l2 (v := p) ?_ ?_
  · simp [opd]
  refine Go.any ht h3 l3 (ns := [bits p 32 32,bits p 0 32]) ?_ rfl (round_total _) ?_
  · simp [vals,opd,List.lookup_cons,beq_eq_false_iff_ne.mpr sel.2]
  intro w hc
  have z := pair (x := x%2^32) (y := y%2^32) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) ha (p := p) (by simpa only [cat,Nat.mod_mod] using hm) hc
  have step : Output.Pair x y a p w := ⟨scalar z.lo,scalar z.hi,z.first,z.second,z.width⟩
  have next := cont p w step
  cases live
  · obtain ⟨rfl,rfl,rfl⟩ := hd rfl
    rw [step.zeros.1,step.zeros.2]
    exact next
  · exact next

end Lachesis.SparseAttention

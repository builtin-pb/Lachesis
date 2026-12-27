import Kernels.SparseAttention.MmaRegs

/-! # Two interleaved columns of four PV instructions, PCs 2752–2803 -/

namespace Lachesis.SparseAttention
open Front Flow SparseAttention.Mma

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000


def Tree.valuesTile (c s e : Nat) (acc : Bool) (q : Tree) : Tree :=
  wait c 229552 (e+1) <| fence (.thread .release .cta) <| fence .tcAfter <|
    (List.range 4).foldr (fun l q =>
      let a := if l = 0 then acc else true
      pv c s 0 l a <| pv c s 1 l a q)
      (commit c (229464+8*s) (e/3) q)

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m s p i j N e : Nat} {q : Tree}

private theorem enable (hj : j < 2^32) :
    let x := AluOp.apply (.setp .ne 32 false) [j,1]
    let y := AluOp.apply .selp [1,0,x]
    (AluOp.apply (.setp .ne 32 false) [y,0] != 0) = (j != 1) := by
  intro x y
  unfold y x
  rw [a_ne (x := j),Nat.mod_eq_of_lt hj]
  by_cases he : j = 1
  · subst j; rfl
  rw [show ind (¬ j = 1%2^32) = 1 by exact ite_eq_left he,show (j != 1) = true by simp [he]]
  rfl

theorem valuesTile (h : Setup k d) (hs : s < 3) (hj : j < 2^32)
    (cont : Walk (env k d t) n 2804 m (turn k p i j N) q) :
    Walk (env k d t) (n+52) 2752 m ((2946,s)::(2947,e%2)::turn k p i j N)
      (Tree.valuesTile t.1 s e (j != 1) q) := by
  have T := h.ofText t
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine wait h rfl rfl rfl rfl rfl (by decide) (response_phase e) ?_
  refine fence h rfl rfl ?_
  refine fence h rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (65536*s)) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.vWord s 0 0) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.unpack T rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine pv h rfl rfl hs (by decide) (by decide) rfl rfl rfl rfl rfl (enable hj) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.vWord s 1 0) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine pv h rfl rfl hs (by decide) (by decide) rfl rfl rfl rfl rfl (enable hj) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.vWord s 0 1) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine pv h rfl rfl hs (by decide) (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.vWord s 1 1) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine pv h rfl rfl hs (by decide) (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.vWord s 0 2) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine pv h rfl rfl hs (by decide) (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.vWord s 1 2) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine pv h rfl rfl hs (by decide) (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.vWord s 0 3) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine pv h rfl rfl hs (by decide) (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := Layout.vWord s 1 3) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine pv h rfl rfl hs (by decide) (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu T rfl rfl rfl rfl rfl (w := adr (229464+8*s)) (by rcases stages hs with rfl|rfl|rfl <;> rfl) ?_
  refine commit h rfl rfl (by rcases stages hs with rfl|rfl|rfl <;> rfl) (by unfold smBytes; omega) ?_
  exact Go.sel (b' := turn k p i j N) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ cont

end Walk
end Lachesis.SparseAttention

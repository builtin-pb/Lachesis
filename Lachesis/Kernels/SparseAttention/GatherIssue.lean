import Kernels.SparseAttention.GatherLoop

/-! # The elected loader's row

The short row has no tile 2 on which to wait for the output reads.
It does the same wait at PC 2401 before acknowledging the return.
-/

namespace Lachesis.SparseAttention
open Front Flow

def Gather.after (k : KLaunch) (u p I : Nat) : Regs :=
  (2504,p%2)::(2507,I)::base k u

namespace Tree

def gDone (k : KLaunch) (c r p u : Nat) (q : Tree) : Tree :=
  let next := arrive c 229568 p u 0 q
  if tiles k r = 2 then wait c 229560 (p+1) next else next

def gIssue (k : KLaunch) (c r p I u : Nat) (q : Tree) : Tree :=
  (List.range (tiles k r)).foldr (gTile k c r p I u) (gDone k c r p u q)

end Tree

namespace Walk
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m u r p I : Nat} {q : Tree}

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option pp.maxSteps 240

private theorem gAck (h : Setup k d)
    (cont : Walk (env k d t) n 2405 m (Gather.after k u p (I+tiles k r)) q) :
    Walk (env k d t) (n+3) 2402 m (Gather.loop k u r p I (tiles k r))
      (Tree.arrive t.1 229568 p u 0 q) := by
  have ht := h.ofText t
  iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine arrive h rfl rfl (.inl rfl) rfl rfl rfl (by decide) (fun _ => Go.sel ?_ cont)
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem gDone (h : Setup k d) (hr : r < rows k)
    (cont : Walk (env k d t) n 2405 m (Gather.after k u p (I+tiles k r)) q) :
    Walk (env k d t) (n+9) 2396 m (Gather.loop k u r p I (tiles k r))
      (Tree.gDone k t.1 r p u q) := by
  have ht := h.ofText t
  have hc := h.host.bounded r hr
  have eq : AluOp.apply (.setp .gt 32 true) [count k r,128] = ind (128 < count k r) := by
    rw [a_gts]
    simp [signed32 (show count k r < 2^31 by omega),signed32 (show 128 < 2^31 by decide)]
  have post := gAck (r := r) (I := I) h cont
  dsimp only [Tree.gDone]
  refine Go.alu ht rfl rfl rfl rfl rfl eq ?_
  refine Go.bra ht rfl rfl rfl ?_ ?_
  · intro yes
    have := ind_ne.mp yes
    rw [ite_eq_right (by unfold tiles; omega : tiles k r ≠ 2)]
    refine Go.mono (Go.sel ?_ post) (by omega)
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  intro no
  have := ind_eq.mp no
  rw [ite_eq_left (by unfold tiles; omega : tiles k r = 2)]
  iterate 3 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine wait h rfl rfl rfl rfl rfl (by decide) (Gather.parity p) (Go.sel ?_ post)
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem gIssue (h : Setup k d) (hu : u < 4) (hr : r < rows k) (hi : I+tiles k r < 2^28)
    (cont : Walk (env k d t) n 2405 m (Gather.after k u p (I+tiles k r)) q) :
    Walk (env k d t) (n+6099) 2179 m ((2509,count k r)::Gather.row k u r p I)
      (Tree.gIssue k t.1 r p I u q) := by
  have ht := h.ofText t
  have eq : AluOp.apply .selp [1,0,ind (¬ (p%2)%2^32 = 0%2^32)] = p%2 := by
    rw [a_sel_ind]
    split <;> omega
  refine Go.alu ht rfl rfl rfl rfl rfl (a_ne _ _) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (h.ids_offset hr) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl eq ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (h.add63 hr) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (h.len_sign hr) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (h.len_add hr) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (h.len_shr hr) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (h.len_max hr) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.mono (Go.sel ?_ (gLoop h hu hr hi (gDone h hr cont))) (by have := h.tiles_le hr; omega)
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Walk.gIssue

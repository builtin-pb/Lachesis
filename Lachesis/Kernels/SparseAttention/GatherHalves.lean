import Kernels.SparseAttention.GatherMove

/-! # PCs 2264–2378, two groups of sixteen gathers

The same four vectors select every strip. The first four strips take
their x coordinate from a mov, the later groups retain it. The two
mad.lo instructions compute stage bases with different pitches.
-/

namespace Lachesis.SparseAttention.Walk
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m u r p I j : Nat} {q : Tree}

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.maxSteps 300

local macro "stripBase " ht:ident hs:ident hu:ident g:num i:num : tactic =>
  `(tactic| refine Go.alu $ht rfl rfl rfl rfl rfl
    (Gather.shift (g := $g) (i := $i) $hs $hu (by decide) (by decide)) ?_)

local macro "sendStrip " h:ident hs:ident hu:ident g:num i:num : tactic =>
  `(tactic| refine gMove (g := $g) (i := $i) $h $hs $hu (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_)

theorem gSecond (h : Setup k d) (hu : u < 4)
    (cont : Walk (env k d t) n 2392 m (Gather.loop k u r p I j) q) :
    Walk (env k d t) (n+54) 2325 m (Gather.second k u r p I j)
      (Tree.gHalf k t.1 r j ((I+j)%3) u 4 ((I+j)/3) q) := by
  have ht := h.ofText t
  have hs : (I+j)%3 < 3 := Nat.mod_lt _ (by decide)
  refine Go.alu ht rfl rfl rfl rfl rfl (Gather.target (i := 4) hs (by decide)) ?_
  stripBase ht hs hu 0 4
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  sendStrip h hs hu 0 4
  stripBase ht hs hu 0 5
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  sendStrip h hs hu 0 5
  stripBase ht hs hu 0 6
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  sendStrip h hs hu 0 6
  stripBase ht hs hu 0 7
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  sendStrip h hs hu 0 7
  stripBase ht hs hu 1 4
  sendStrip h hs hu 1 4
  stripBase ht hs hu 1 5
  sendStrip h hs hu 1 5
  stripBase ht hs hu 1 6
  sendStrip h hs hu 1 6
  stripBase ht hs hu 1 7
  sendStrip h hs hu 1 7
  stripBase ht hs hu 2 4
  sendStrip h hs hu 2 4
  stripBase ht hs hu 2 5
  sendStrip h hs hu 2 5
  stripBase ht hs hu 2 6
  sendStrip h hs hu 2 6
  stripBase ht hs hu 2 7
  sendStrip h hs hu 2 7
  stripBase ht hs hu 3 4
  sendStrip h hs hu 3 4
  stripBase ht hs hu 3 5
  sendStrip h hs hu 3 5
  stripBase ht hs hu 3 6
  sendStrip h hs hu 3 6
  stripBase ht hs hu 3 7
  sendStrip h hs hu 3 7
  refine Go.jump ht rfl rfl (Go.sel ?_ cont)
  repeat' first | refine And.intro rfl ?_ | exact True.intro

theorem gFirst (h : Setup k d) (hu : u < 4)
    (cont : Walk (env k d t) n 2325 m (Gather.second k u r p I j) q) :
    Walk (env k d t) (n+61) 2264 m (Gather.ready k u r p I j)
      (Tree.gHalf k t.1 r j ((I+j)%3) u 0 ((I+j)/3) q) := by
  have ht := h.ofText t
  let s := (I+j)%3
  have hs : s < 3 := Nat.mod_lt _ (by decide)
  have h1 : AluOp.apply (.madLo 32) [s,65528,adr (8*s)] = adr (65536*s) := by
    rw [a_mad]; unfold adr; omega
  have h2 : AluOp.apply (.madLo 32) [s,4294901776,adr (65536*s)] = adr (16*s) := by
    rw [a_mad]; unfold adr; omega
  have h3 : AluOp.apply (.add 32) [adr (65536*s),512*u] = adr (Box.start s u 0 0) := by
    rw [a_add]; unfold adr Box.start Box.first; omega
  refine Go.alu ht rfl rfl rfl rfl rfl h1 ?_
  refine Go.alu ht rfl rfl rfl rfl rfl h2 ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (Gather.target (i := 0) hs (by decide)) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl h3 ?_
  iterate 7 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  sendStrip h hs hu 0 0
  stripBase ht hs hu 0 1
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  sendStrip h hs hu 0 1
  stripBase ht hs hu 0 2
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  sendStrip h hs hu 0 2
  stripBase ht hs hu 0 3
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  sendStrip h hs hu 0 3
  stripBase ht hs hu 1 0
  sendStrip h hs hu 1 0
  stripBase ht hs hu 1 1
  sendStrip h hs hu 1 1
  stripBase ht hs hu 1 2
  sendStrip h hs hu 1 2
  stripBase ht hs hu 1 3
  sendStrip h hs hu 1 3
  stripBase ht hs hu 2 0
  sendStrip h hs hu 2 0
  stripBase ht hs hu 2 1
  sendStrip h hs hu 2 1
  stripBase ht hs hu 2 2
  sendStrip h hs hu 2 2
  stripBase ht hs hu 2 3
  sendStrip h hs hu 2 3
  stripBase ht hs hu 3 0
  sendStrip h hs hu 3 0
  stripBase ht hs hu 3 1
  sendStrip h hs hu 3 1
  stripBase ht hs hu 3 2
  sendStrip h hs hu 3 2
  stripBase ht hs hu 3 3
  sendStrip h hs hu 3 3
  refine Go.sel ?_ cont
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Lachesis.SparseAttention.Walk

#print axioms Lachesis.SparseAttention.Walk.gFirst
#print axioms Lachesis.SparseAttention.Walk.gSecond

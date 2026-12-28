import Kernels.SpeculativeTree.FineGatherRead
import Kernels.SpeculativeTree.FineSweep

/-! # Thread zero folds the 32 warp results in order

Only the arithmetic operation differs between the sum and maximum
folds. Both keep word zero in a register and load 31 from shared. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open Chunk (weights)

structure Fold (op : AluOp) (f acc : Nat → Nat) : Prop where
  arity : op.arity = 2
  bound : ∀ w < 32, f w < 2^32
  start : acc 1 = f 0
  step : ∀ i < 32, 0 < i → ∀ v, op.gives [acc i,f i] v ↔ v = acc (i+1)

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {i j pc m : Nat} {b : Regs} {rs : List (Nat × Record)} {op : AluOp}
  {f acc : Nat → Nat} {x : Batch} {c y : Nat}

theorem apply_step (p : T.Walk i j pc m b rs)
    (h : OfText (S.prog.env t) finalText.line 681 0) (fit : Fold op f acc)
    {a v d : Nat} (k : Nat) (hk : k < 32) (hp : 0 < k)
    (hlt : Nat.blt pc 681 = true)
    (hc : finalText.line pc = (none,.alu op d [.reg a,.reg v]))
    (hs : vals 0 b [.reg a,.reg v] = some [acc k,f k]) :
    T.Walk i (j+1) (pc+1) m ((d,acc (k+1))::b) rs := by
  obtain ⟨w,hw,p⟩ := p.any h hlt hc hs fit.arity.symm ⟨_,(fit.step _ hk hp _).mpr rfl⟩
  rwa [(fit.step _ hk hp _).mp hw] at p

def sumThrough (x : Batch) (b c : Nat) : Nat → Nat := sequential (warpSum x b c)

theorem sum_fit (x : Batch) (b c : Nat) :
    Fold Chunk.add (warpSum x b c) (sumThrough x b c) := by
  have hr : ∀ w, warpSum x b c w ≤ 0x7f800000 :=
    fun _ => Chunk.balanced_le (Chunk.residual_le _ _ _) _ _
  refine ⟨rfl,fun w _ => (hr w).trans_lt (by decide),Chunk.sum_zero (hr 0),?_⟩
  intro i _ _ v
  unfold sumThrough
  rw [sequential_succ]
  exact ⟨(Chunk.sum_word (Chunk.sequential_le hr _) (hr _)).2.2 _,
    fun e => e.symm ▸ AluOp.gives_f32_apply .add .rn false false _⟩

local macro "warp_fold " H:ident ht:ident p:ident h:ident fit:ident ok:ident hk:term : tactic => `(tactic| (
  have q := $p
  have q := gather_load $H $ht q (g:=0) rfl rfl rfl (by decide) $ok ($fit).bound
  have q := apply_step q $h $fit 1 (by decide) (by decide) rfl rfl rfl
  have q := gather_load $H $ht q (g:=1) rfl rfl rfl (by decide) $ok ($fit).bound
  have q := apply_step q $h $fit 2 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 3 (by decide) (by decide) rfl rfl rfl
  have q := gather_load $H $ht q (g:=2) rfl rfl rfl (by decide) $ok ($fit).bound
  have q := apply_step q $h $fit 4 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 5 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 6 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 7 (by decide) (by decide) rfl rfl rfl
  have q := gather_load $H $ht q (g:=3) rfl rfl rfl (by decide) $ok ($fit).bound
  have q := apply_step q $h $fit 8 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 9 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 10 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 11 (by decide) (by decide) rfl rfl rfl
  have q := gather_load $H $ht q (g:=4) rfl rfl rfl (by decide) $ok ($fit).bound
  have q := apply_step q $h $fit 12 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 13 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 14 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 15 (by decide) (by decide) rfl rfl rfl
  have q := gather_load $H $ht q (g:=5) rfl rfl rfl (by decide) $ok ($fit).bound
  have q := apply_step q $h $fit 16 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 17 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 18 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 19 (by decide) (by decide) rfl rfl rfl
  have q := gather_load $H $ht q (g:=6) rfl rfl rfl (by decide) $ok ($fit).bound
  have q := apply_step q $h $fit 20 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 21 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 22 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 23 (by decide) (by decide) rfl rfl rfl
  have q := gather_load $H $ht q (g:=7) rfl rfl rfl (by decide) $ok ($fit).bound
  have q := apply_step q $h $fit 24 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 25 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 26 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 27 (by decide) (by decide) rfl rfl rfl
  have q := gather_load $H $ht q (g:=8) rfl rfl rfl (by decide) $ok ($fit).bound
  have q := apply_step q $h $fit 28 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 29 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 30 (by decide) (by decide) rfl rfl rfl
  have q := apply_step q $h $fit 31 (by decide) (by decide) rfl rfl rfl
  exact q.keep _ $hk))

def at431 (x : Batch) (t : S.Thread) (c y v : Nat) : Regs :=
  [(305,v),(309,7184+4*(t.2.2.val/32))] ++ forScan x t c y

include H
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem gather_sum (ht : t.1.val%3 = 2)
    (ok : GatherReads (S:=S) t (warpSum x t.2.1.val c) allow)
    (p : T.Walk j j 391 8 (at431 x t c y (warpSum x t.2.1.val c 0)) []) :
    T.Walk j (j+40) 431 8 (at431 x t c y (chunkSum (weights x t.2.1.val) c))
      (gatherEvents t (warpSum x t.2.1.val c) j) := by
  have h := H.final_text (t:=t) ht
  have fit := sum_fit x t.2.1.val c
  have p : T.Walk j j 391 8 (at431 x t c y (sumThrough x t.2.1.val c 1)) [] := by
    rw [fit.start]; exact p
  warp_fold H ht p h fit ok ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem gather_max (ht : t.1.val%3 = 2)
    (fit : Fold (.max 32 true) f acc)
    (ok : GatherReads (S:=S) t f allow)
    (p : T.Walk j j 617 m ((550,f 0)::lastRegs x t) []) :
    T.Walk j (j+40) 657 m ((550,acc 32)::lastRegs x t) (gatherEvents t f j) := by
  have h := H.final_text (t:=t) ht
  rw [←fit.start] at p
  warp_fold H ht p h fit ok ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.SpeculativeTree.Fine

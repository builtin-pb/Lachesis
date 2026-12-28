import Kernels.FA4SplitContext.CScanEntry
import Kernels.FA4SplitContext.PreparePrefix
import Kernels.FA4SplitContext.TileSuffix
import Kernels.FA4SplitContext.TileArith
import Kernels.FA4SplitContext.CombineRows

/-! # C57–76. The active prefix lanes contribute two blocks per new query

Lane batch is needed as a source in the down-shuffle even though its
own difference is masked. Only the first batch+1 words are accessed.
-/

namespace Lachesis.FA4SplitContext.CScan
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Reg L} {n m tid x l : Nat} {rest : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched}

private theorem unit (H : Host c p f a) (lane : l < 32) :
    let diff := AluOp.apply (.sub 32) [supplied c c.q (neighbor l),supplied c c.q l]
    let bits := AluOp.apply (.shl 32) [diff,4]
    let blocks := AluOp.apply (.shr 32 true) [bits,3]
    let ne := AluOp.apply (.setp .ne 32 false) [l,31]
    let lt := AluOp.apply (.setp .lt 32 true) [l,c.batch]
    let val := AluOp.apply .selp [blocks,0,lt]
    AluOp.apply .selp [val,0,ne] = Combine.contribution c l := by
  have := H.batch_le
  try dsimp only
  rw [a_ne,a_lts,toInt_small (by omega),toInt_small (by omega),a_sel_ind,a_sel_ind,
    Combine.contribution]
  by_cases h : l < c.batch
  · obtain ⟨same,inc⟩ := Prepare.nearby H h c.q
    have nq := (H.nq_bounds h).2
    have bound := (H.prefix_mono (show l+1 ≤ c.batch from h) le_rfl).1.trans H.queries_le
    have ordered : c.q l ≤ c.q (l+1) := (H.prefix_mono (Nat.le_succ l) h).1
    rw [if_pos (by omega),if_pos (by omega),if_pos h,same,inc,a_sub_nat ordered (by omega),
      a_shl (P:=16) rfl,Nat.mod_eq_of_lt (by omega),GatedDelta.sar_nat (by omega) (by decide)]
    unfold Call.nq
    omega
  · rw [if_neg (show ¬(l:Int) < c.batch by omega),if_neg h]
    split <;> rfl

def base (c : FA4SplitContext.Call) (tid x l : Nat) : Regs :=
  (25,1024)::(27,tid)::(28,x)::(29,l)::frame c

def unitFrame (c : FA4SplitContext.Call) (tid x l : Nat) : Regs :=
  (42,Combine.contribution c l)::base c tid x l

def readQ (e : Env Reg L) (c : FA4SplitContext.Call) (word : List L) :=
  fetch c e.lane 29 word c.q ++ [exchange e 30 (supplied c c.q)]

def first (e : Env Reg L) (c : FA4SplitContext.Call) (word : List L) :=
  exchange e 20 (fun _ => 1024) :: readQ e c word

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
private theorem one (H : Host c p f a) (text : OfText e combine.line 567 0)
    (next : Walk e n 38 (m+1) (unitFrame c tid x e.lane) rest) :
    Walk e (n+8) 30 m ((31,supplied c c.q e.lane)::base c tid x e.lane)
      (exchange e 30 (supplied c c.q) :: rest) := by
  have lane := e.lane.isLt
  refine shuffle (pc:=30) (j:=neighbor e.lane) (inRange:=decide (e.lane.val+1 < 32)) text
    (supplied c c.q) rfl rfl rfl (Nat.mod_eq_of_lt (Prepare.small H _).1)
    (Prepare.down _ lane).1 (Prepare.down _ lane).2 ?_
  refine Go.alu (pc:=31) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=32) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=33) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=34) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=35) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=36) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=37) text rfl rfl rfl rfl rfl (unit H lane) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

variable {S : Launches} {t : S.Thread}
  (H : History c S p f a) (ht : t.1.val = 2)
  {tail : List (Entry (Option Nat × Loc))}

def word (c : FA4SplitContext.Call) (k : KLaunch) (l : Nat) :=
  Combine.source c k .cuQ (4*l) 4

include H ht in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2200000 in
theorem input
    (next : Walk (S.prog.env t) n 38 (m+2)
      (unitFrame c t.2.2.val t.2.1.val (S.prog.env t).lane) tail) :
    Walk (S.prog.env t) (n+19) 19 m (loaded c t.2.2.val t.2.1.val)
      (first (S.prog.env t) c (word c p.ℓ (S.prog.env t).lane) ++ tail) := by
  let e := S.prog.env t
  let i := e.lane.val
  have txt := text H ht
  have lane : i < 32 := e.lane.isLt
  have k := one H.contract txt next
  refine Go.alu (pc:=19) (w:=1024) txt rfl rfl rfl rfl rfl rfl ?_
  refine Tile.gather (pc:=20) (j:=0) txt (fun _ => 1024) rfl rfl rfl rfl (by decide) (by decide) ?_
  refine Go.alu (pc:=21) txt rfl rfl rfl rfl rfl (a_mov t.2.2.val) ?_
  refine Go.alu (pc:=22) txt rfl rfl rfl rfl rfl (a_mov t.2.1.val) ?_
  refine Go.alu (pc:=23) txt rfl rfl rfl rfl rfl ((a_mov _).trans (Tile.lane t).symm) ?_
  refine Go.alu (pc:=24) txt rfl rfl rfl rfl rfl (Prepare.gt H.contract lane) ?_
  refine Go.alu (pc:=25) (w:=0) txt rfl rfl rfl rfl rfl rfl ?_
  simp only [readQ,fetch,List.append_assoc,List.singleton_append]
  by_cases active : i ≤ c.batch
  · rw [if_pos active,List.singleton_append]
    have top := fits H.contract H.first_admits (b:=i) .cuQ (by change 4*i < 4*(c.batch+1); omega)
    have bound : 4*i+4 ≤ c.bytes .cuQ := by change 4*i+4 ≤ 4*(c.batch+1); omega
    have small := (Prepare.small H.contract i).1
    rw [supplied,if_pos active] at small
    refine Go.past (pc:=26) (w:=ind (c.batch < i)) txt rfl rfl rfl (ind_zero (by omega)) ?_
    refine Go.alu (pc:=27) (w:=4*i) txt rfl rfl rfl rfl rfl
      ((mulWide32 false (by omega) (by decide)).trans (Nat.mul_comm _ _)) ?_
    refine Go.alu (pc:=28) txt rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt top)) ?_
    refine get (pc:=29) txt rfl rfl (disp rfl top) (H.combine_word ht .cuQ rfl bound) small ?_
    rw [show supplied c c.q i = c.q i from if_pos active] at k
    refine Go.sel ?_ k
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [if_neg active,List.nil_append]
    refine Go.taken (pc:=26) (w:=ind (c.batch < i)) txt rfl rfl rfl (ind_ne.mpr (by omega)) ?_
    rw [show supplied c c.q i = 0 from if_neg active] at k
    refine Go.sel ?_ (Go.mono k (by omega))
    repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.input

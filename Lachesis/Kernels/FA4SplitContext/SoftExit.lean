import Kernels.FA4SplitContext.SoftCycle
import Kernels.FA4SplitContext.SoftPacket

/-! # The two final statistics, packet reception and allocator join -/

namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open Dispatch (Location)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {B : Block c} {T : Transcript} {z : State}
  {x w b n j k : Nat} {xs : List (Entry Location)}

theorem close_guide {P : Combine.Path H t xs z k} :
    Guide P (calendar c w b n) (origin w b n+10*n+(if n=0 then 0 else 1)) j
      (closing t x) := by
  have site := last_part (w:=w) (b:=b) (n:=n) (c:=c)
  exact .step .flag (.step (.role trivial (.named (congrArg Prod.fst site)
    (congrArg Prod.snd site))) (.step .leave .nil))

theorem full_wait (pos : 0 < size B) :
    (trace p f t B T)[atBlock p f t B (size B)+3]? =
      some (Tile.observe 3308 (shared t.2.1.val 2368 8) false) := by
  have len : (priorBlock p f t B ++ blocks f t B T 0 0).length =
      atBlock p f t B (size B)+3 := by
    rw [List.length_append,blocks_size pos,atBlock,Nat.add_assoc]
  rw [trace,List.getElem?_append_right len.le,len,Nat.sub_self]
  rfl

theorem live_of_owner (H : History c S p f a)
    (owner : c.owner B.b (256*B.m) B.h B.s = t.2.1.val) :
    t.2.1.val < c.tickets c.batch := by
  rw [←owner]
  exact (H.contract.decode_owner B.hb B.hm B.hh B.hs).2.1.trans_le (c.tickets_mono B.hb)

variable {P : Combine.Path H t (trace p f t B (actual H t B)) z k}

theorem exit_guide (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (ht : t.1.val = 1) (live : t.2.1.val < c.tickets c.batch) :
    Guide P (timetable t B) (ordinal t B (size B)) (atBlock p f t B (size B))
      (report t B (actual H t B) ++ pickup t c.batch 0 (0+size B)) := by
  have pos := (extent B H.contract).1
  have gate := report_part (w:=t.2.2.val/32) (c:=c) (b:=B.b) pos
  rw [warp_sync] at gate
  refine .step (total_rule pos) (.step top_rule ?_)
  refine .step (.role trivial (.named (congrArg Prod.fst gate) (congrArg Prod.snd gate))) ?_
  refine .step .flag ?_
  refine .step (.packet F D G ht live (full_wait pos) (by omega)) (.step .signal ?_)
  have last := close_guide (P:=P) (w:=t.2.2.val/32) (b:=B.b) (n:=size B)
    (j:=atBlock p f t B (size B)+6) (x:=(0+(0+size B))%2)
  rw [if_neg pos.ne'] at last
  exact last

end Lachesis.FA4SplitContext.Soft

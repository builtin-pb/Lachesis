import Kernels.FA4SplitContext.InputHighWrites
import Kernels.FA4SplitContext.InputPrecedes
import Kernels.FA4SplitContext.InputPull
import Kernels.FA4SplitContext.InputStatsHigh

/-! # Every read above the mailbox has a source even at a cut in the execution -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Exec W15
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x i j o k pc : Nat}
  {r : Record} {q e z : H.E} {l : Location} {b : Access Location H.E .unit}
  {y : Access Location Empty .thread}
  (F : Frame H) (D : Domains H) (G : Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
local notation "byte" => Corr.Fix.Output.atByte
open Corr.Fix Loader
variable (K : Certified H) {w d h : H.E} {b' : Access Location H.E .unit}
variable (all : ∀ t, H.Present t)
include F D G R U K all

theorem high_read (lo : 2432≤j)
    (rd : H.X.Reads d) (nw : ¬H.X.Writes d) (hit : H.X.In d (byte x j)) :
    KV.Delivered H (byte x j) d := by
  cases ev : H.X.ev d with
  | init => exact (rd.not_init ⟨_,_,ev⟩).elim
  | unit => exact delivered F D G R U K ev hit nw
  | own t q k y =>
    obtain ⟨i,_,rfl,_⟩ := H.own ev
    obtain ⟨B,owner,z,P,ok,s,hs,act,m,r,mem,here,hr,shape⟩ := Stats.high F K lo ev rd hit
    obtain ⟨ht,grp,fp,v,rfl⟩ := Stats.read_info F (j:=j) ⟨by omega,.inr lo⟩ ev rd hit
    obtain ⟨a,ha,b,hb,r,hd,pc,rfl,rfl⟩ := Transpose.pickup hr shape mem ev
    obtain ⟨l,gt,_,out,m',get,sh,reply⟩ := here.prior (Block.marker_mem hs)
      (by rw [pc];exact after_marker hs hb)
    have wait : Transpose.At H t.2.1.val t s l := ⟨ht,grp,rfl,hs,
      (show Did H t l (marker t s) from ⟨m',out,get,sh,reply⟩).barrier⟩
    have live : t.2.1.val<c.tickets c.batch := by
      rw [←owner]
      exact (H.contract.decode_owner B.hb B.hm B.hh B.hs).2.1.trans_le (c.tickets_mono B.hb)
    exact Transpose.delivered F K all D G R U wait gt live ha hb hd ev hit

theorem high_order (lo : 2432≤j)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w (byte x j))
    (mem : H.X.IsMemOp d) (nd : ¬H.X.IsInit d) (there : H.X.In d (byte x j)) :
    w=d ∨ H.X.Cause w d ∨ H.X.Cause d w := by
  by_cases wd : H.X.Writes d
  · exact high_writes F D G R U K lo wr ni hit wd nd there
  exact .inr ((high_read F D G R U K all lo (mem.resolve_right wd) wd there).order wr ni hit)

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.high_order

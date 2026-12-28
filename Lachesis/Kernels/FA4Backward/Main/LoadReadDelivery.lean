import Kernels.FA4Backward.Main.LoadReadCarrier
import Kernels.FA4Backward.Main.LoadReadOddPath
import Kernels.FA4Backward.Main.LoadReadHeard

/-! # From each physical word to a paired consumer

An acquire of the even word suffices for the even rank's payload.
For the other rank recover the actual acquire at the resident CTA,
then take a path through the releasing vote for this operand. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 900000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j k n h : Nat} {z : Feed}
  {x y q f : H.E} {a : Tile.Plane} {op : AsyncOp} {v : Val} {bit : Bool}

private theorem after_operand {p : Nat}
    (wait : H.X.ev q = .own t (t,n) 1 (.acc ⟨sharedBytes (block t) p 8,
      .read (.strong .acquire .cluster) (.wait (.parity bit)) v⟩))
    (after : H.X.ev f = .own t (t,j) 0 (.fence .tcAfter))
    (here : H.X.ev x = .own t (t,k) 0 (.issue op))
    (tc : op.tcgen05 = true) (lo : n < j) (hi : j < k) :
    H.X.BasePath q x := by
  exact path_after after (H.po wait after (.inl lo)) (H.po after here (.inl hi))
    (by rw [tcgen05,here]; exact tc) (by simp [allocator,tcgen05,wait,acc?])

theorem Evidence.operand (path : Evidence D H pos)
    (who : Issuer.Selected D t) (rank : block u = block t+h) (peer : h < 2)
    (valid : (Feed.channel a).Valid false (work D t) i)
    (here : H.X.ev x = .own t (t,pos t (Issuer.site D t k)) 0 (.issue op))
    (tc : op.tcgen05 = true)
    (use : Issuer.Uses D t (Feed.channel a) i k) :
    ∃ q, (plan D H pos).wait (.mb (block u) (Feed.channel a).ready) (i+1) q ∧
      ∀ n s y, Writer D H pos u a n s y → Feed.tileNo a n < i+1 → H.X.BaseCause y x := by
  have tile : (Feed.channel a).localWord = false := by cases a <;> rfl
  by_cases left : h = 0
  · have same : block u = block t := by omega
    obtain ⟨q,_,_,_,wait,ask,ef,lo,hi⟩ := path.consume who tile valid here use
    have through := after_operand wait ef here tc lo hi
    rw [same]
    refine ⟨q,ask,?_⟩
    rw [Feed.ready_channel] at wait ask
    intro n s y w lt
    obtain ⟨_,done,toQ⟩ := w.heard path who.active same wait ask lt
    exact done.reach.path (toQ.trans through)
  obtain ⟨j,hit,early,late,kt⟩ := use
  obtain ⟨p,m,kind,turn,rel,before,forward⟩ := who.carrier tile valid early kt
  obtain ⟨q,v,ev,ask⟩ := path.ready who kind turn here (before.trans late)
  obtain ⟨f,ef⟩ := path.fence (d:=.tcAfter) who.active here hit late
  have tail := after_operand ev ef here tc ((path.emb who.active).mono before)
    ((path.emb who.active).mono late)
  obtain ⟨w,r,hw,bl,warpW,fence,along⟩ := path.odd_path who kind rel ev ask
  have odd := (peer_indices D who.even bl (by decide)).1
  have eq : work D w = work D t := by
    unfold work firstTile
    rw [(peer_indices D who.even bl (by decide)).2.2.2]
  have le := forward w hw (by omega) eq
  have earlier : (Feed.channel a).pollAt false D w i < p.pollAt false D w m+2 := by omega
  have ok : (Feed.channel a).Valid false (work D w) i := by rwa [eq]
  have role : (Feed.channel a).roleOf false w := by simpa [Feed.roleOf,tile] using warpW
  obtain ⟨b,_,recv,request⟩ := path.probe hw role ok fence earlier
  have pathTo := CausalPo.ordinary (H.po recv fence (.inl ((path.emb hw).mono earlier)))
    (by simp [tcgen05,recv]) (by simp [tcgen05,fence])
  have same : block u = block w := by omega
  rw [same]
  refine ⟨b,request,?_⟩
  rw [show (Feed.channel a).offset (!false) = a.barrier from Feed.ready_channel a] at recv request
  intro n s y writer lt
  obtain ⟨_,done,toB⟩ := writer.heard path hw same recv request lt
  have home : ∀ l, H.X.In y l → H.X.space l = .shared ∧ H.X.home l = (1,block w) := by
    rw [← same]
    exact fun l live => (writer.page path.runs live).shared l live
  exact ((done.reach.path (toB.trans pathTo.base)).trans
    (along y writer.writes home)).path tail

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Evidence.operand

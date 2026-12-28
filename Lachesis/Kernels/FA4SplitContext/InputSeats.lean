import Kernels.FA4SplitContext.CorrRecorded
import Kernels.FA4SplitContext.CorrBarrierJoin
import Kernels.FA4SplitContext.CorrOverlayOrder

/-! # A returned transpose barrier accounts for every output row -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Transpose
open Front Flow Prepare Tile Exec Exec.Ring2
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {x i j m s g d k n o a' : Nat}
  {w e z : H.E} {v : Val} {B : Block c}
  (F : Frame H) (K : Certified H) (all : ∀ t, H.Present t)

include F K all in
theorem reach (wait : At H x u s j) (row : m<128) :
    ∃ t i v e, At H x t s i ∧ m=t.2.2.val%128 ∧ H.X.ev e=.own t (t,i) 2 (inc x v) := by
  obtain ⟨v,y,hv,hy⟩ := wait.raw
  obtain ⟨a,ev⟩ := all u hv
  obtain ⟨b,en⟩ := all u hy
  have waited : (phases H).wait x (s+1) b := ⟨u,s,j,a,v,y,wait,rfl,ev,en⟩
  have seen := ((((recordings F K).rules.good H.ok) b).wait waited).reached
  obtain ⟨_,⟨t,i,w,mark,seat,own⟩,_⟩ := seen s (Nat.lt_succ_self s) m row
  exact ⟨_,_,_,_,mark,seat,own⟩

include K all in
theorem from_seat (arr : At H x t s i) (issue : H.X.ev e=.own t (t,i) 2 (inc x v))
    (hg : g<16) (hd : d<2) (hk : k<4) :
    ∃ q w y, q < i ∧ H.X.ev w=.own t (t,q) 0 (.acc ⟨atCell t s g d k,.write .weak y⟩) := by
  obtain ⟨B,active⟩ := arr.active K issue
  unfold Block.itinerary at active
  obtain ⟨_,P,ok⟩ := active
  have point : Block.Here P i (marker t s) := arr.position ok issue
  have site : B.Site p.ℓ t (Block.finals H B t) (Block.packed H B t)
      (pieceAt t s g d (Block.finals H B t s)) := .pad arr.half hg hd
  obtain ⟨q,before,_,r,_,hr,shape,_⟩ := point.prior site.mem (before_marker arr.half hg hd)
  obtain ⟨y,_,_,write⟩ := piece_word shape hg hd hk
  have raw : ownAt H.runs t q 0 k = some (.acc ⟨atCell t s g d k,.write .weak y⟩) := by
    rw [ownAt,hr,Option.bind_some]
    exact write
  obtain ⟨w,ev⟩ := all t raw
  exact ⟨q,w,y,before,ev⟩

include F K all in
theorem transfer_order {q y : Nat} (arr : At H x t s i) (wait : At H x u s j)
    (lt : q < i) (write : H.X.ev w=.own t (t,q) 0 (.acc ⟨atCell t s g d k,.write .weak y⟩))
    (gt : j < n) (read : H.X.ev e=.own u (u,n) 0
      (.acc ⟨shared u.2.1.val o 8,.read .weak .ret v⟩)) : H.X.Cause w e := by
  obtain ⟨a,b,_,_,_,ha,hb,sync⟩ := (recordings F K).sync arr wait (all t) (all u)
  unfold inc at ha
  have first := CausalPo.ordinary (H.po write ha (.inl lt))
    (by simp [tcgen05,write]) (by simp [tcgen05,ha])
  have last := CausalPo.ordinary (H.po hb read (.inl gt))
    (by simp [tcgen05,hb]) (by simp [tcgen05,read])
  have link := sync.base (not_restrictedFence_acc ha) (not_restrictedFence_acc hb)
  exact H.ok.base_cause (first.base.trans (link.trans last.base))
    (by rw [proxy,write]) (by rw [proxy,read])
    (by rw [Exec.address,write,Exec.address,read]; rfl)

end Lachesis.FA4SplitContext.Corr.Fix.Transpose
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Transpose.transfer_order

import Kernels.FA4Backward.Main.LoadReadSendVote
import Kernels.FA4Backward.Main.LoadReadHost
import Kernels.FA4Backward.Handoff

/-! # Publish exactly the writes resident at rank one

For an even acquire, slot one is the elected rank-one arrival.
Recover the releasing instruction through the indexed record,
using only the observed prefix of that warp. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {i n : Nat} {z : Feed}
  {q : H.E} {v : Val} {bit : Bool}

theorem Evidence.odd_path (path : Evidence D H pos)
    (who : Issuer.Selected D t) (group : z.localWord = false)
    (release : z.releases (work D t) i)
    (wait : H.X.ev q = .own t (t,n) 1
      (.acc ⟨sharedBytes (block t) z.ready 8,
        .read (.strong .acquire .cluster) (.wait (.parity bit)) v⟩))
    (ask : (plan D H pos).wait (.mb (block t) z.ready) (i+1) q) :
    ∃ u f, Active D u ∧ block u = block t+1 ∧ warp u = 12 ∧
      H.X.ev f = .own u (u,pos u (z.pollAt false D u i+2)) 0
        (.fence (.restricted (.sharedCta false))) ∧
      ∀ y, H.X.Writes y →
        (∀ l, H.X.In y l → H.X.space l = .shared ∧ H.X.home l = (1,block u)) →
        H.X.Along y f q := by
  have extra : z.extra (block t) 1 := by simp [Feed.extra,group,who.even]
  have bound : 1 < (Word.mode (.mb (block t) (z.offset true)) i).slots := by
    rw [z.slots true _ _ (by simp)]
    simp [Feed.count,Feed.nFull_eq,group,who.even]
    omega
  obtain ⟨a,paid,_,seen⟩ := ((path.proto.good H.ok q).wait ask).reached i i.lt_succ_self 1 bound
  obtain ⟨u,w,b,c,ticket,eq,_,eff⟩ := plan.load (z.full_or_empty true (by simp)) paid
  obtain ⟨rfl,hp⟩ := Word.mb.inj eq
  obtain ⟨rfl,rfl⟩ := Feed.index_eq (show z.offset true = w.offset b from hp)
  obtain ⟨bl,odd,_⟩ := ticket.odd extra
  have hw : warp u = 12 := by
    simpa [Feed.side,extra,Feed.roleOf,group] using ticket.role
  have width : work D u = work D t := by
    unfold work firstTile
    rw [(peer_indices D who.even bl (by decide)).2.2.2]
  rw [← width] at release
  obtain ⟨post,prior,lo⟩ := ticket.vote_sites extra release
  obtain ⟨_,_,hr,⟨w,rfl⟩,_⟩ := eff.shaped path ticket.active post
  have step : ownAt H.runs u (pos u (z.postAt true D u (block t) i 1)) 0 0 =
      some (.acc ⟨sharedBytes (block t) z.ready 8,
        .rmw (.strong (.relaxed,.relaxed) .cluster) (.mb 1 0) (some .ret) (w.own 0)⟩) := by
    rw [ownAt,hr]
    rfl
  obtain ⟨r,arr⟩ := path.runs.own_event step
  have idx : z.postAt true D u (block t) i 1 = z.voteAt D u i := by
    simp [Feed.postAt,extra]
  have credit : (plan D H pos).arr (.mb (block t) z.ready) i 1 r :=
    .inl (ticket.vote extra (congrArg (pos u) idx) hr arr)
  obtain rfl := path.proto.unique paid credit
  have pair : Pulse.base (block u) = Pulse.base (block t) := by
    have even := who.even
    unfold Pulse.base
    omega
  have obs := (seen (Compute.post_strength ticket.active who.active pair arr wait)).1
  obtain ⟨f,hf⟩ := path.prior_fixed ticket.active arr
    (z:=.fence (.restricted (.sharedCta false))) prior lo
  refine ⟨_,_,ticket.active,bl,hw,hf,?_⟩
  intro y wr home
  have same : H.X.cluOf f = H.X.cluOf q := by
    rw [Cluster.home ticket.active hf,Cluster.home who.active wait]
    exact Prod.ext (ticket.active.launch.trans who.active.launch.symm) pair
  refine local_release hf wait (H.po hf arr (.inl ((path.emb ticket.active).mono lo)))
    (by simp [strong,scope?,acc?,arr,Op.mapR,Op.scope?]) same obs (.inr wr) ?_
  obtain ⟨_,_,_,_,_,ct,_⟩ := H.graph
  rw [ctaOf_own hf,ct]
  rw [show S.prog.cta u = (1,block u) from Prod.ext ticket.active.launch rfl]
  exact home

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Evidence.odd_path

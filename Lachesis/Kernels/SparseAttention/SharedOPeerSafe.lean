import Kernels.SparseAttention.SharedOPeerPhase
import Kernels.SparseAttention.SharedOBridge

/-! # Race freedom for peer exchanges, including incomplete rows -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Exec Named

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {i j c z : Nat} {b : Bar} {x y : H.E} {A B : Access Loc Empty .thread} {done : Prop}

private theorem out (same : s.1 = t.1) (mem : Named.Member s b)
    (left : H.X.ev x = .own s (s,i) 0 (.acc A))
    (right : H.X.ev y = .own t (t,j) 0 (.acc B))
    (tx : H.X.tcgen05 x = false) (ty : H.X.tcgen05 y = false)
    (px : H.X.proxy x = .generic) (py : H.X.proxy y = .generic)
    (lt : turn (H.runs s) s.1 b i < turn (H.runs t) t.1 b j) :
    H.X.Cause x y := by
  obtain ⟨g,a,w,l,q,u,v,ig,lj,_,ha,hq,sync⟩ := bridge same mem (H.past_of right) lt
  have before := H.po left ha ((lt_or_eq_of_le ig).imp_right fun e => ⟨e,by decide⟩)
  exact LemSync.sync_cause H.ok
    (CausalPo.ordinary before tx (by rw [tcgen05,ha]; rfl)) sync
    (not_restrictedFence_acc ha) (not_restrictedFence_acc hq)
    (CausalPo.ordinary (H.po hq right (.inl lj)) (by rw [tcgen05,hq]; rfl) ty) px py

private theorem pairMem (hs : wp s < 4) : Named.Member s (Soft.sync (wp s)) := by
  unfold Soft.sync
  split <;> simp only [Named.Member] <;> unfold wp at * <;> omega

private theorem fullMem (hs : wp s < 4) : Named.Member s .all := by
  unfold wp at hs
  change s.2.val < 128
  omega

private theorem raceFree (clock : Bank.Clock H) (hp : Soft.PeerByte z) :
    ¬H.X.RaceAt (sm c z) := by
  rintro ⟨x,y,wr,mem,nx,ny,hx,hy,_,_,fwd,back,diff⟩
  obtain ⟨s,i,fp,v,hs,left⟩ := H.peers z hp c x wr hx nx
  obtain ⟨R,l,hr,lp,lf,sl⟩ := observed clock hp hs left (.inl ⟨_,rfl⟩) hx
  rcases mem with rd|write
  · obtain ⟨t,j,ys,u,ht,_,right⟩ := Bank.slotReader (.inl hp) rd hy
    obtain ⟨_,r,_,rp,rf,sr⟩ := observed clock hp ht right (.inr ⟨_,rfl⟩) hy
    obtain ⟨same,pair,different⟩ := separated hs ht sl sr
    have no : ∀ b, Named.Member s b → Named.Member t b →
        turn (H.runs s) s.1 b i = turn (H.runs t) t.1 b j := by
      intro b ms mt
      by_contra neq
      rcases lt_or_gt_of_ne neq with lt|lt
      · exact fwd (out same ms left right (by rw [tcgen05,left]) (by rw [tcgen05,right])
          (by rw [proxy,left]) (by rw [proxy,right]) lt)
      · exact back (out same.symm mt right left (by rw [tcgen05,right]) (by rw [tcgen05,left])
          (by rw [proxy,right]) (by rw [proxy,left]) lt)
    rcases different with a|a
    · rw [← pair] at rp
      exact a (lp.symm.trans ((no _ (pairMem hs) (pair ▸ pairMem ht)).trans rp))
    · exact a (lf.symm.trans ((no _ (fullMem hs) (fullMem ht)).trans rf))
  · obtain ⟨t,j,ys,u,ht,right⟩ := H.peers z hp c y write hy ny
    obtain ⟨_,_,_,_,_,sr⟩ := observed clock hp ht right (.inl ⟨_,rfl⟩) hy
    cases sl with
    | store one sl =>
      cases sr with
      | store _ sr =>
        obtain ⟨_,a,_⟩ := sl
        obtain ⟨_,b,_⟩ := sr
        obtain rfl := (a.unique hs ht b).1
        rcases lt_trichotomy i j with lt|eq|lt
        · exact fwd (H.ok.po_acc_cause (H.po left right (.inl lt)) left right
            (by rw [proxy,left]) (by rw [proxy,right]))
        · subst j
          obtain rfl := CLC.one_own left right hr ⟨_,one⟩
          exact diff ⟨⟨wr,by simp [Reads,acc?,left,Op.reads]⟩,⟨wr,by simp [Reads,acc?,left,Op.reads]⟩,
            rfl,rfl,by rw [wv,left,acc?,left]; rfl⟩
        · exact back (H.ok.po_acc_cause (H.po right left (.inl lt)) right left
            (by rw [proxy,right]) (by rw [proxy,left]))

theorem peer_secure (clock : Bank.Clock H) (hp : Soft.PeerByte z) :
    Secure H (sm c z) done :=
  sharedSecure (raceFree clock hp) (peer_payload clock hp)

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.peer_secure

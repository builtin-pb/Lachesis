import Kernels.FA4SplitContext.SoftFeedWord

/-! # A stalled score test requires the corresponding commit

A later generation would require the matrix warp to have received
the very lane's release of the lower probability half. The stalled
score test precedes that release. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Tile Exec Ring2
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a}
  {t : S.Thread} {x u j : Nat} {B : Block c}

theorem lower_received (ht : t.1.val=1) (hx : t.2.1.val=x)
    (group : stage t.2.2.val=u) (rules : (plan H x u).Rules H.X)
    (full : (plan H x u).Filled .lower j) :
    ∃ e, Post H t 112 j e := by
  have lt : t.2.2.val%128 < ((plan H x u).mode .lower j).slots := by
    rw [Port.slots]; change _ < 256; omega
  obtain ⟨e,arr⟩ := full _ lt
  change Offer _ _ _ _ _ _ .lower at arr
  cases arr with
  | @low s lane seat sent =>
    have grp := lane.group
    unfold stage at group
    obtain rfl := Combine.same_thread (t:=t) (u:=s) (ht.trans lane.launch.symm)
      (hx.trans lane.cta.symm) (by omega)
    exact ⟨e,sent⟩
  | corrected _ seat _ => omega

theorem score_absent (C : Certified σ.H) (rnd : σ.Round 1)
    (ht : t.1.val=1) (hw : t.2.2.val<256) (hx : t.2.1.val=x)
    (group : stage t.2.2.val=u) (hj : j<size B)
    (A : Producers σ.H x u) (M : Driver σ.H x u) (R : Recycled σ.H x u)
    (pending : AwaitingScore σ t (trace p f t B (actual σ.H t B)) (scoreAt p f t B j) j) :
    ¬ ∃ e, Commit σ.H x u j e := by
  have absent := absent C ht hw (k:=11) (o:=112) (.inl ⟨rfl,rfl⟩) hj pending
  have hu : u<2 := by unfold stage at group; omega
  have law := rules σ.frame C hu A M R
  obtain ⟨_,_,P,i,b,pt,wait,v,y,ev,raw⟩ := pending
  have parity : Phase.odd .parity (j%2) = ((j+1)%2 == 0) := wake_parity j
  rw [parity,event,flag,hx,group] at ev raw
  obtain ⟨s,hs⟩ := σ.before_wait wait.1 ev (.inr ⟨rfl,by decide⟩) raw
  have active : ∃ e, σ.H.X.fp e=Port.score.fp x u ∧ σ.H.X.Reads e ∧ σ.H.X.obj e := by
    let q : σ.H.E := s
    have hv : σ.H.X.ev q = .own t (t,i) 0 (.acc ⟨shared x (96+8*u) 8,
        .read (.strong .relaxed .cta) (.test (.parity ((j+1)%2 == 0))) y⟩) := hs
    refine ⟨q,W15.shared_fp hv,?_,?_⟩
    · rw [Exec.Reads,acc?,hv]; rfl
    rw [obj,acc?,hv]; rfl
  obtain ⟨z,hz,word⟩ := isolated σ.frame C hu A (w:=.score) (.inr active)
  have hit : ∀ l, σ.X.In b l ↔ σ.H.X.In z l := by
    intro l
    rw [In,In,hz,fp_own ev]
    simp only [Ev.fp,Port.fp,shared,List.map_map]
    rfl
  have blocked := rnd.blocked t ht b wait
  rcases law.parity_halt σ.H.ok word blocked hit (m:=j+1) rfl ev with
    ⟨k,eq,lack⟩|late
  · obtain rfl := Nat.succ.inj eq
    rintro ⟨e,commit⟩
    apply lack
    intro d hd
    rw [Port.slots] at hd
    exact ⟨e,Offer.commit (by change d<1 at hd; omega) commit⟩
  obtain ⟨e,arr⟩ := late 0 (by rw [Port.slots]; exact Nat.zero_lt_succ _)
  change Offer _ _ _ _ _ _ .score at arr
  cases arr with
  | commit _ commit =>
    obtain ⟨q,got,_⟩ := M.prior commit .lower (by intro h; cases h)
    have heard : Take σ.H x u (j+1) q .lower := .matrix (by intro h; cases h) rfl got
    have before := ((law.good σ.H.ok q).wait (w:=.lower) (m:=j+1) heard).reached j
      (Nat.lt_succ_self _)
    apply False.elim
    apply absent
    apply lower_received ht hx group law
    intro d hd
    obtain ⟨e,arr,_⟩ := before d hd
    exact ⟨e,arr⟩

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.score_absent

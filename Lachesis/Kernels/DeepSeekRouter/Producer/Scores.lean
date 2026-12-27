import Kernels.DeepSeekRouter.Producer.Bias
import Kernels.DeepSeekRouter.Producer.Scratch
import Kernels.DeepSeekRouter.Producer.Gate

/-! # A lane's two shared score stores

The numerical record separates the two untrusted read replies from
the arithmetic the instruction semantics actually guarantees. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}
    {T : LaneTrack (S := S) t} {i j c u : Nat} {rs : Acts}

private theorem compute (H : History g S a b) (ht : t.1.val = 0)
    {x z : Nat} (hx : Times x 0x3f000000 u) (hc : Narrow z c)
    (p : W T g i j 115 1 ((83,u)::(14,c)::routeRegs t) rs) :
    ∃ v s, Score x z v c s ∧ v < 2^32 ∧ s < 2^32 ∧
      W T g i (j+14) 129 1 ((96,s)::routeRegs t)
        (rs ++ scoreStores (S:=S) t j v s) := by
  have hi := (limits H ht).2
  obtain ⟨w,hw,p⟩ := p.approx rfl site_ok rfl rfl
  obtain ⟨v,hv,p⟩ := p.fp rfl site_ok rfl rfl (by decide)
  have hv' := AluOp.gives_f32_lt hv
  have p := p.branch rfl site_ok rfl
  producer_alu p 3
  have p := p.store rfl site_ok
    (congrArg some (shared_address (base:=0) (p:=tid t) (by omega))) rfl
    (shared_bytes H ht (p:=0+tid t) (by omega))
  rw [Nat.mod_eq_of_lt (show v < 2^(8*4) from hv'),Nat.zero_add (tid t)] at p
  obtain ⟨y,hy,p⟩ := p.fp rfl site_ok rfl rfl (by decide)
  obtain ⟨s,hs,p⟩ := p.fp rfl site_ok rfl rfl (by decide)
  have hs' := AluOp.gives_f32_lt hs
  have p := p.branch rfl site_ok rfl
  producer_alu p 3
  have p := p.store rfl site_ok
    (congrArg some (shared_address (base:=256) (p:=tid t) (by omega))) rfl
    (shared_bytes H ht (p:=256+tid t) (by omega))
  rw [Nat.mod_eq_of_lt (show s < 2^(8*4) from hs'),List.append_assoc] at p
  exact ⟨v,s,⟨u,w,y,hx,hw,hv,hc,hy,hs⟩,hv',hs',
    p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

/-- The whole trace through publication of the two score arrays. -/
theorem scores (H : History g S a b) (ht : t.1.val = 0)
    (start : T.state 0 = (S.prog.env t).start) :
    ∃ s : Scores g, (∃ o, s.groupReply.ins 0 = some o ∧ o.arg = group t) ∧ W T g 0 (tanhAt g a.ℓ t + 14) 129 1 ((96,s.score)::routeRegs t)
      (s.events (S:=S) a.ℓ t) := by
  obtain ⟨gr,cr,z,c,hgr,hz,hc,p⟩ := correction H ht start
  obtain ⟨lr,raw,x,u,hr,hx,hu,p⟩ := gate H ht (scratch H ht p)
  obtain ⟨v,s,hs,hv',hs',p⟩ := compute H ht hu hc p
  exact ⟨⟨gr,cr,lr,z,raw,x,v,c,s,hz,hr,hx,hs,hv',hs'⟩,hgr,p⟩

#print axioms scores
end Lachesis.Router.Producer

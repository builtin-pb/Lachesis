import Kernels.DeepSeekRouter.Producer.Cuts
import Proofs.Kit.Lines

/-! # Warp leaders publish the two-score sums

All lanes make two rounds. Election changes only the branch to the
group store. The two stores made by each lane and the one per group
are all before CTA barrier zero. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}
    {T : LaneTrack (S := S) t} {i j s : Nat} {rs : Acts}

private def electionRegs (t : S.Thread) (r u : Pair) : Regs :=
  (111,r.upper)::(124,u.upper)::(128,full)::(130,0)::routeRegs t

set_option maxHeartbeats 1500000 in
private theorem firstTwo (p : W T g i j 129 1 ((96,s)::routeRegs t) rs) :
    ∃ r u : Pair, W T g i (j+30) 159 5 (electionRegs t r u)
      (rs ++ pairEvents (S:=S) g t j s r u) := by
  producer_alu p 11
  have hlo : Key.index (tid t) < 2^32 := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨r,p⟩ := p.reduce rfl rfl rfl rfl site_ok site_ok site_ok site_ok (by decide)
    rfl rfl (Key.parts_pack (Key.score_lt s) hlo)
  producer_alu p 5
  have p := p.pin (eq_signed (.inr rfl))
  producer_alu p 1
  have p := p.pin (w:=secondKey t s r) rfl
  have hn : secondKey t s r < 2^64 := by
    unfold secondKey replace
    rw [AluOp.apply]
    split
    · exact Key.encode_lt _ _
    · exact Key.reset_lt _
  have p := p.unpack rfl site_ok rfl
  producer_alu p 1
  obtain ⟨u,p⟩ := p.reduce rfl rfl rfl rfl site_ok site_ok site_ok site_ok (by decide)
    rfl rfl (Key.parts_split hn)
  producer_alu p 3
  rw [List.append_assoc] at p
  exact ⟨r,u,p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

/-- The only predicated arithmetic on this path. -/
private theorem predicated {pc m y : Nat} {r : Regs}
    (p : W T g i j pc m r rs)
    (hs : Site pc fun f => (some (reg f 132,true),.alu .mov (reg f 130) [.imm 1]))
    (hg : r.lookup 132 = some y) (hv : r.lookup 130 = some 0) :
    W T g i (j+1) (pc+1) m ((130,if y = 0 then 0 else 1)::r) rs := by
  have l := p.run.here.fetch p.text (hs.bound g) (hs.real g)
  have live := p.run.live p.text (hs.bound g)
  have on_ := p.run.here.guard (e:=(S.prog.env t)) ((bank_lookup g r 132).trans hg)
  refine ⟨p.text,?_⟩
  rw [hs.next]
  by_cases hy : y = 0
  · rw [ite_eq_left hy]
    obtain ⟨can,after⟩ := Flow.skip l (by rw [on_,hy]; rfl)
    obtain ⟨eq,hz⟩ := after _ _ (T.valid ⟨_,_,can⟩)
    refine ⟨p.run.path.silent live eq,?_⟩
    rw [hz]
    have q := p.run.here.next
    refine ⟨q.pc,q.mt,?_,trivial⟩
    intro x v h
    change ((reg g 130,0)::bank g r).lookup x = some v at h
    rw [List.lookup_cons] at h
    split at h
    · rename_i he
      cases h
      rw [beq_iff_eq.mp he]
      exact q.kn ((bank_lookup ..).trans hv)
    exact q.kn h
  · rw [ite_eq_right hy]
    have guard : Guard.eval (S.prog.env t) (T.state j) (some (reg g 132,true)) = some true :=
      by rw [on_]; simp [hy]
    have can : Can (S.prog.env t) (T.state j) (.alu .mov (reg g 130) [.imm 1]) :=
      alu_can p.text p.run.here (ns:=[1]) rfl rfl (show AluOp.gives .mov [1] 1 from rfl)
    obtain ⟨eq,z,hz,ha⟩ := alu_did p.text p.run.here (ns:=[1]) rfl rfl
      (Flow.took l guard (T.valid (can.valid l guard)))
    have : z = 1 := (gives_apply (o:=.mov) (ns:=[1]) (by rfl)).mp hz
    subst z
    exact ⟨p.run.path.silent live eq,ha⟩

set_option maxHeartbeats 1200000 in
private theorem publish (H : History g S a b) (ht : t.1.val = 0)
    {r u : Pair} (p : W T g i j 159 5 (electionRegs t r u) rs) :
    ∃ e v, (isLeader t → Plus (Key.unscore r.upper) (Key.unscore u.upper) v) ∧
      W T g i (barAt t j) 177 6 (routeRegs t)
        (rs ++ sumEvents (S:=S) g t j v e) := by
  obtain ⟨e,p⟩ := p.elect H ht rfl site_ok rfl
  have p := predicated p site_ok rfl rfl
  by_cases h : isLeader t
  · rw [ite_eq_left (show (leader t).val = lane t from h),ite_eq_right (by decide : ¬(1:Nat)=0)] at p
    producer_alu p 2
    have p := p.branch rfl site_ok rfl
    producer_alu p 8
    obtain ⟨v,hv,p⟩ := p.fp rfl site_ok rfl rfl (by decide)
    producer_alu p 3
    have hi := (limits H ht).2
    have p := p.store rfl site_ok
      (congrArg some (shared_address (base:=512) (p:=group t) (by unfold group; omega)))
      rfl (shared_bytes H ht (p:=512+group t) (by unfold group; omega))
    rw [Nat.mod_eq_of_lt (show v < 2^(8*4) from AluOp.gives_f32_lt hv),List.append_assoc] at p
    refine ⟨e,v,fun _ => hv,?_⟩
    rw [barAt,ite_eq_left h,sumEvents,sumStore,ite_eq_left h]
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ite_eq_right (show ¬(leader t).val = lane t from h),ite_eq_left rfl] at p
    producer_alu p 2
    have p := p.branch rfl site_ok rfl
    refine ⟨e,0,fun he => (h he).elim,?_⟩
    rw [barAt,ite_eq_right h,sumEvents,sumStore,ite_eq_right h,List.append_nil]
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem phase (H : History g S a b) (ht : t.1.val = 0)
    (s : Scores g) (hgr : ∃ o, s.groupReply.ins 0 = some o ∧ o.arg = group t)
    (p : W T g 0 (tanhAt g a.ℓ t + 14) 129 1 ((96,s.score)::routeRegs t)
      (s.events (S:=S) a.ℓ t)) :
    ∃ d : Phase g t, W T g 0 (barrierAt g a.ℓ t + 3)
      (if group t = 0 then 180 else 705) 7 (routeRegs t) (d.events a.ℓ) := by
  obtain ⟨r,u,p⟩ := firstTwo p
  obtain ⟨e,v,hv,p⟩ := publish H ht p
  obtain ⟨y,p⟩ := p.sync (by decide) site_ok
  producer_alu p 1
  have p := p.pin (w := if group t = 0 then 0 else 1) (by
    have hi := (limits H ht).2
    change AluOp.apply (.setp .ne 32 true) [group t,0] = _
    rw [setp_s32 (by unfold group; omega) (by decide)]
    simp only [Cmp.test,bne_iff_ne]
    split_ifs <;> omega)
  refine ⟨⟨s,hgr,r,u,e,v,hv,y⟩,?_⟩
  split
  next h =>
    rw [ite_eq_left h] at p
    have p := p.branch rfl site_ok rfl
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  next h =>
    rw [ite_eq_right h] at p
    have p := p.branch rfl site_ok rfl
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

#print axioms phase
end Lachesis.Router.Producer

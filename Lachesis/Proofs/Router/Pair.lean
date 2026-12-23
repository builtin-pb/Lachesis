import Proofs.Router.Reduce
import Proofs.Router.Scores
import Proofs.Router.Ranking
import Proofs.Router.Finish

/-!
# Two expert maxima per group, PCs 128–175

The same two pairs of warp instances supply every lane in the group.
Whichever lane is elected adds their scores and publishes the sum.
The CTA then meets and all but the first warp retire.
-/

namespace Lachesis.Router

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d} {flag s : Nat}

def pairSteps (u : Nat → Offers) := [pair u 1,pair u 3]

def PairSent (y : Challenge ℓ d) (s : Nat) : Prop :=
  LaneRounds y.env.lane (Key.reset (Key.index y.t.2)) [Key.encode s y.t.2] (pairSteps y.u)

def GroupSum (u : Nat → Offers) (v : Nat) : Prop :=
  (AluOp.flt .add Float.f32 1 .rn true false).gives
    ((pairSteps u).map fun r => Key.unscore (reduxOf (.max 32 false) 0 r.1)) v

private def electionRegs (y : Challenge ℓ d) (flag : Nat) : Regs :=
  (110,reduxOf (.max 32 false) 0 (y.u 1))::(123,reduxOf (.max 32 false) 0 (y.u 3))::
    (127,full)::(129,0)::routeRegs y flag

private theorem firstTwo (h : Point y 128 1 5 12 ((96,s)::routeRegs y flag)) :
    PairSent y s ∧ Point y 157 5 5 12 (electionRegs y flag) := by
  router_alu h 10
  have hlo : Key.index y.t.2.val < 2^32 := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨o₁,_,h⟩ := h.reduce rfl rfl rfl rfl (by decide) rfl rfl
    (Key.parts_pack (Key.score_lt s) hlo) (by decide) (by decide)
    (by unfold rounds; split <;> decide) (by decide)
    (by unfold groupLow; omega) (by unfold expertLow; omega)
  router_alu h 6
  let x := Key.encode s y.t.2
  let z := Key.reset (Key.index y.t.2)
  let new := AluOp.apply .selp [z,x,AluOp.apply (.setp .eq 64 false) [Key.winner (pair y.u 1),x]]
  have hn : new < 2^64 := by
    unfold new; rw [AluOp.apply]; split
    · exact Key.encode_lt _ _
    · exact Key.reset_lt _
  have h := h.pin (w := new) rfl
  have h := h.unpack rfl rfl (by decide) (by decide)
  router_alu h 1
  obtain ⟨o₂,_,h⟩ := h.reduce rfl rfl rfl rfl (by decide) rfl rfl
    (Key.parts_split hn) (by decide) (by decide)
    (by unfold rounds; split <;> decide) (by decide)
    (by unfold groupLow; omega) (by unfold expertLow; omega)
  router_alu h 3
  refine ⟨⟨o₁,?_⟩,h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  rw [Key.shift_one]
  exact ⟨o₂,trivial⟩

def GroupWritten (y : Challenge ℓ d) : Prop :=
  leader y.u < 32 ∧ (leader y.u = y.t.2.val % 32 →
    ∃ v, GroupSum y.u v ∧ Stored y.rs y.rs.length (sharedWord y.t.1 (512+y.t.2.val/32)) v)

private theorem elected (h : Point y 157 5 5 12 (electionRegs y flag)) :
    GroupWritten y ∧ Point y 173 6 6 12 (routeRegs y flag) := by
  have ht := y.threads
  obtain ⟨hl,h⟩ := h.elect rfl (by decide)
  have h := h.predicatedOne rfl (by decide)
  by_cases hs : leader y.u = y.t.2.val%32
  · rw [ite_eq_left hs,ite_eq_right (by decide : ¬(1:Nat)=0)] at h
    router_alu h 2
    have h := h.branch (q := 162) (ε := 12) rfl rfl (by decide) (by decide) rfl (by decide)
    router_alu h 6
    obtain ⟨v,hv,h⟩ := h.alu rfl rfl rfl (AluOp.gives_total _ (by decide) _) (by decide) (by decide)
    router_alu h 3
    obtain ⟨hw,h⟩ := h.storeWith rfl (by
        exact congrArg some (shared_address (base := 512) (p := y.t.2.val/32) (by omega)))
      rfl (by decide) (by decide)
      (shared_bytes y.decoded y.hc.cluster y.t (p := 512+y.t.2.val/32) (by omega)) (.shared (.group hs))
    rw [Nat.mod_eq_of_lt (show v < 2^(8*4) from AluOp.gives_f32_lt hv)] at hw
    exact ⟨⟨hl,fun _ => ⟨v,hv,hw⟩⟩,h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  · rw [ite_eq_right hs,ite_eq_left rfl] at h
    router_alu h 2
    have h := h.branch (q := 173) (ε := 12) rfl rfl (by decide) (by decide) rfl (by decide)
    have h := h.skip (k' := 6) (by decide) (by unfold Needed; omega)
    exact ⟨⟨hl,fun he => (hs he).elim⟩,h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

theorem pair_results (h : Point y 128 1 5 12 ((96,s)::routeRegs y flag)) :
    PairSent y s ∧ GroupWritten y ∧
    (if y.t.2.val/32 = 0 then Point y 176 7 6 12 (routeRegs y flag) else y.Finished) := by
  obtain ⟨hs,h⟩ := firstTwo h
  obtain ⟨hw,h⟩ := elected h
  have h := h.bar hw.1
  router_alu h 1
  have h := h.pin (w := if y.t.2.val/32 = 0 then 0 else 1) (by
    have := y.threads
    change AluOp.apply (.setp .ne 32 false) [y.t.2.val/32,0] = _
    simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,↓reduceIte,
      Nat.mod_eq_of_lt (by omega : y.t.2.val/32 < 2^32)]
    simp only [bne_iff_ne,Nat.zero_mod]
    split_ifs <;> omega)
  refine ⟨hs,hw,?_⟩
  split
  next he =>
    rw [ite_eq_left he] at h
    have h := h.branch (q := 176) (ε := 12) rfl rfl (by decide) (by decide) rfl (by decide)
    exact h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  next he =>
    rw [ite_eq_right he] at h
    have h := h.branch (q := 688) (ε := 12) rfl rfl (by decide) (by decide) rfl (by decide)
    exact finish (flag := flag) (h.keep ⟨rfl,trivial⟩) (by simp [rounds,he]) (by decide)

#print axioms pair_results
end Lachesis.Router

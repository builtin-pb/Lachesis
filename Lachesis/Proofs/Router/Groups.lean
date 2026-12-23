import Proofs.Router.Reduce
import Proofs.Router.Gather

/-!
# Four groups, PCs 176–236

Warp zero reads the eight published sums. The other 24 lanes start
with negative infinity. Resetting a selected key never changes its
lane number. Even if a negative NaN loses to the padding, lane eight
beats every other padding lane.
-/

namespace Lachesis.Router

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d} {flag s : Nat}
  {u : Nat → Offers} {m w : Nat}

def groupSteps (u : Nat → Offers) := [pair u 7,pair u 9,pair u 11,pair u 13]

/-- Expert or group ID selected by a pair of reductions. -/
def selected (u : Nat → Offers) (m : Nat) := Key.index (Key.winner (pair u m))

private def tag (q : Fin 32) := AluOp.apply (.xor 32) [q.val,65535]

def GroupsSent (y : Challenge ℓ d) (s : Nat) : Prop :=
  LaneRounds y.env.lane (Key.reset (tag y.env.lane))
    [Key.pack (Key.score s) (tag y.env.lane)] (groupSteps y.u)

def GroupRead (y : Challenge ℓ d) (s : Nat) : Prop :=
  if y.t.2.val%32 < 8 then SharedRead y (512+y.t.2.val%32) s else s = 4286578688

private theorem groupRead (h : Point y 176 7 6 12 (routeRegs y flag)) :
    ∃ s, GroupRead y s ∧ Point y 183 7 6 12 ((145,s)::routeRegs y flag) := by
  router_alu h 1
  have h := h.pin (w := if 8 ≤ y.t.2.val%32 then 1 else 0) (by
    change AluOp.apply (.setp .ge 32 true) [y.t.2.val%32,8] = _
    rw [setp_s32 (by omega) (by decide)]
    simp only [Cmp.test,decide_eq_true_eq,Int.ofNat_le])
  router_alu h 1
  by_cases he : y.t.2.val%32 < 8
  · rw [ite_eq_right (Nat.not_le.mpr he)] at h
    have h := h.branch (q := 179) (ε := 12) rfl rfl (by decide) (by decide) rfl (by decide)
    router_alu h 3
    have hp : 512+y.t.2.val%32 < 520 := by omega
    obtain ⟨v,hv,h⟩ := h.loadWith rfl (by
        exact congrArg some (shared_address hp))
      (by decide) (by decide) (shared_bytes y.decoded y.hc.cluster y.t hp)
      (P := SharedRead y (512+y.t.2.val%32))
      (fun _ _ hw _ _ hi hl => ⟨.shared hp (hw (by decide)),_,_,hi,hl⟩)
    exact ⟨v,by simpa [GroupRead,he] using hv,
      h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  · rw [ite_eq_left (Nat.le_of_not_gt he)] at h
    have h := h.branch (q := 183) (ε := 12) rfl rfl (by decide) (by decide) rfl (by decide)
    exact ⟨4286578688,by simp [GroupRead,he],
      h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

private theorem groupId (hg : Gathered u w (m+1)) (hm : groupLow (m+1)) :
    selected u m ≤ 8 ∧
    AluOp.apply (.and 32) [reduxOf (.max 32 false) 0 (u (m+1)),65535] = 65535 - selected u m := by
  obtain ⟨hl,hr⟩ := hg.groups hm
  simp only [selected,Key.index_winner,pair,Key.not_index hr,Key.and_index hr]
  omega

private def replace (u : Nat → Offers) (m pad x : Nat) :=
  AluOp.apply .selp [pad,x,AluOp.apply (.setp .eq 64 false) [Key.winner (pair u m),x]]

private theorem replace_group {q : Fin 32} {x z : Nat} (u : Nat → Offers) (m : Nat)
    (hx : Key.Group q x) (hz : Key.Group q z) : Key.Group q (replace u m z x) :=
  hz.selp hx

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem shortlist (h : Point y 176 7 6 12 (routeRegs y flag)) (hw : y.t.2.val/32 = 0) :
    (∃ s, GroupRead y s ∧ GroupsSent y s) ∧
    selected y.u 7 ≤ 8 ∧ selected y.u 9 ≤ 8 ∧ selected y.u 11 ≤ 8 ∧ selected y.u 13 ≤ 8 ∧
    Point y 237 15 6 12 (gatheredRegs y flag (selected y.u 7) (selected y.u 9)
      (selected y.u 11) (selected y.u 13)) := by
  have hr : rounds y.t.2.val = 36 := by simp [rounds,hw]
  obtain ⟨s,hs,h⟩ := groupRead h
  let q := y.env.lane
  let z := Key.reset (tag q)
  let x := Key.pack (Key.score s) (tag q)
  have hz : Key.Group q z := Key.Group.reset q
  have hx : Key.Group q x := Key.Group.pack fun hp => by
    change 8 ≤ y.t.2.val%32 at hp
    simpa [GroupRead,Nat.not_lt.mpr hp] using hs
  have ht : tag q < 2^32 := Nat.mod_lt _ (Nat.two_pow_pos _)
  router_alu h 9
  obtain ⟨o₁,h₁,h⟩ := h.reduce rfl rfl rfl rfl (by decide) rfl rfl
    (Key.parts_pack (Key.score_lt s) ht) (by decide) (by decide) (by omega) (by decide)
    (fun _ => hx) (by unfold expertLow; omega)
  have hg₁ := groupId h₁ (by unfold groupLow; decide)
  router_alu h 6
  have h := h.pin (w := selected y.u 7) (Key.index_winner (pair y.u 7)).symm
  router_alu h 2
  have h := h.pin (w := replace y.u 7 z x) rfl
  have ha := replace_group y.u 7 hx hz
  have h := h.unpack rfl rfl (by decide) (by decide)
  router_alu h 1
  obtain ⟨o₂,h₂,h⟩ := h.reduce rfl rfl rfl rfl (by decide) rfl rfl
    (Key.parts_split ha.1) (by decide) (by decide) (by omega) (by decide)
    (fun _ => ha) (by unfold expertLow; omega)
  have hg₂ := groupId h₂ (by unfold groupLow; decide)
  router_alu h 5
  have h := h.pin hg₂.2
  router_alu h 2
  have hb := replace_group y.u 9 ha hz
  have h := h.pin (w := replace y.u 9 z (replace y.u 7 z x)) rfl
  have h := h.unpack rfl rfl (by decide) (by decide)
  router_alu h 1
  obtain ⟨o₃,h₃,h⟩ := h.reduce rfl rfl rfl rfl (by decide) rfl rfl
    (Key.parts_split hb.1) (by decide) (by decide) (by omega) (by decide)
    (fun _ => hb) (by unfold expertLow; omega)
  have hg₃ := groupId h₃ (by unfold groupLow; decide)
  router_alu h 5
  have h := h.pin hg₃.2
  router_alu h 2
  have hc := replace_group y.u 11 hb hz
  have h := h.pin (w := replace y.u 11 z (replace y.u 9 z (replace y.u 7 z x))) rfl
  have h := h.unpack rfl rfl (by decide) (by decide)
  router_alu h 1
  obtain ⟨o₄,h₄,h⟩ := h.reduce rfl rfl rfl rfl (by decide) rfl rfl
    (Key.parts_split hc.1) (by decide) (by decide) (by omega) (by decide)
    (fun _ => hc) (by unfold expertLow; omega)
  have hg₄ := groupId h₄ (by unfold groupLow; decide)
  router_alu h 1
  have h := h.pin hg₄.2
  refine ⟨⟨s,hs,o₁,?_⟩,hg₁.1,hg₂.1,hg₃.1,hg₄.1,
    h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  rw [Key.shift_one]; refine ⟨o₂,?_⟩
  rw [Key.shift_one]; refine ⟨o₃,?_⟩
  rw [Key.shift_one]; exact ⟨o₄,trivial⟩

#print axioms shortlist

end Lachesis.Router

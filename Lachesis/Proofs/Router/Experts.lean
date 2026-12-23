import Proofs.Router.Groups
import Proofs.Router.Network

/-!
# Selecting eight experts, PCs 349–429

Each pass removes four winners from the lane queues, storing the
decoded ID in every lane's private array. The last shift of the
first pass is performed at the head of the next pass. The comparison
at 348 suppresses it on the first entry.
-/

namespace Lachesis.Router

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {y : Challenge ℓ d}
  {pc m δ j a b c e z flag prev i r : Nat} {bs : Regs}

def expertSteps (u : Nat → Offers) :=
  [pair u 15,pair u 17,pair u 19,pair u 21,pair u 23,pair u 25,pair u 27,pair u 29]

/-- Consecutive private stores of the selected IDs. -/
def SavedIds (y : Challenge ℓ d) : Nat → List Nat → Prop
  | _, [] => True
  | j, x::xs => Stored y.rs y.rs.length (localWord y.t j) x ∧ SavedIds y (j+1) xs

theorem SavedIds.get {xs : List Nat} (h : SavedIds y j xs) (hi : i < xs.length) :
    Stored y.rs y.rs.length (localWord y.t (j+i)) xs[i] := by
  induction xs generalizing j i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [show j+(i+1) = (j+1)+i by omega]
      exact ih h.2 (by simpa using hi)

private theorem Point.save (h : Point y pc (m+2) (6+(j+i)) δ bs) (off : Int)
    (hc : instruction pc = (none,.st .weak (.sp .local) 4 (.disp 304 64 off) [.reg r]))
    (ha : bs.lookup 304 = some (524296+4*j))
    (hv : bs.lookup r = some (Key.index (reduxOf (.max 32 false) 0 (y.u (m+1)))))
    (hp : pc < 692) (hb : pc+δ ≤ 800) (hi : j+i < 8) (ho : off = 4*(i : Int)-8)
    (hg : Gathered y.u (y.t.2.val/32) (m+1)) (hm : expertLow (m+1)) :
    Stored y.rs y.rs.length (localWord y.t (j+i)) (selected y.u m) ∧
      Point y (pc+1) (m+2) (6+(j+i)+1) δ bs := by
  have he : selected y.u m = Key.index (reduxOf (.max 32 false) 0 (y.u (m+1))) :=
    Key.index_winner (pair y.u m)
  have hval : selected y.u m ≤ 287 := by
    obtain ⟨hl,hr⟩ := hg.experts hm
    rw [he,Key.index,Key.not_index hr]
    omega
  have had : operand y bs (.disp 304 64 off) = some (524288+4*(j+i)) := by
    simp only [operand,TState.val,ha]
    change some (ofInt 64 (↑(524296+4*j : Nat) + off)) = _
    rw [show ((524296+4*j : Nat) : Int) + off = ((524288 + 4*(j+i) : Nat) : Int) by omega,
      ofInt_natCast,Nat.mod_eq_of_lt (by omega)]
  rw [← he] at hv
  have hw : selected y.u m % 2^(8*4) = selected y.u m := Nat.mod_eq_of_lt (by omega)
  have hs : Store y.t y.u (6+(j+i)) (localWord y.t (j+i)) (selected y.u m % 2^(8*4)) := by
    rw [hw]; exact Store.local hi hval
  have hh := h.storeWith hc had (v := selected y.u m) hv hp hb (local_bytes y.decoded y.t hi) hs
  rwa [hw] at hh

private def heads (y : Challenge ℓ d) (flag a b c e z j : Nat) : Regs :=
  (310,a)::(311,b)::(312,c)::(313,e)::(299,z)::(300,0)::(303,j)::
  (304,524296+4*j)::(306,(2^32-8+j)%2^32)::(251,8)::routeRegs y flag

private def batchSteps (u : Nat → Offers) (m : Nat) :=
  [pair u m,pair u (m+2),pair u (m+4),pair u (m+6)]

private theorem beginHeads (h : Point y 349 m (6+j) δ (loopRegs y flag a b c e z prev j))
    (hj : j = 0 ∨ j = 4) (hd : δ ≤ 91) :
    ∃ a' b' c' e', (if j = 0 then [a,b,c,e] else Key.shift prev z [a,b,c,e]) = [a',b',c',e'] ∧
      Point y 356 m (6+j) δ (heads y flag a' b' c' e' z j) := by
  router_alu h 3
  have h := h.pin (w := if j = 0 then 0 else AluOp.apply (.setp .eq 64 false) [prev,a]) (by
    change AluOp.apply (.and 1) [AluOp.apply (.setp .ne 32 false) [j,0],
      AluOp.apply (.setp .eq 64 false) [prev,a]] = _
    rcases hj with rfl|rfl <;> simp only [AluOp.apply] <;> split_ifs <;> first | rfl | contradiction)
  router_alu h 4
  let p := if j = 0 then 0 else AluOp.apply (.setp .eq 64 false) [prev,a]
  refine ⟨AluOp.apply .selp [b,a,p],AluOp.apply .selp [c,b,p],AluOp.apply .selp [e,c,p],
    AluOp.apply .selp [z,e,p],?_,h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  unfold p
  split
  · rfl
  · exact Key.shift_four _ _ _ _ _ _


private theorem moved (win : Nat) (ha : Key.Good 287 a) (hb : Key.Good 287 b)
    (hc : Key.Good 287 c) (he : Key.Good 287 e) (hz : Key.Good 287 z) :
    let p := AluOp.apply (.setp .eq 64 false) [win,a]
    Key.Good 287 (AluOp.apply .selp [b,a,p]) ∧ Key.Good 287 (AluOp.apply .selp [c,b,p]) ∧
      Key.Good 287 (AluOp.apply .selp [e,c,p]) ∧ Key.Good 287 (AluOp.apply .selp [z,e,p]) :=
  ⟨hb.selp ha,hc.selp hb,he.selp hc,hz.selp he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem batch (h : Point y 356 m (6+j) δ (heads y flag a b c e z j))
    (hm : m = 15 ∨ m = 23) (hj : j ≤ 4) (hd : δ ≤ 91) (hw : y.t.2.val / 32 = 0)
    (ha : Key.Good 287 a) (hb : Key.Good 287 b) (hc : Key.Good 287 c)
    (he : Key.Good 287 e) (hz : Key.Good 287 z) :
    let last := Key.winner (pair y.u (m+6))
    ∃ a' b' c' e', Key.Good 287 a' ∧ Key.Good 287 b' ∧ Key.Good 287 c' ∧ Key.Good 287 e' ∧
      (∀ rs, LaneRounds y.env.lane z (Key.shift last z [a',b',c',e']) rs →
        LaneRounds y.env.lane z [a,b,c,e] (batchSteps y.u m ++ rs)) ∧
      Stored y.rs y.rs.length (localWord y.t j) (selected y.u m) ∧
      Stored y.rs y.rs.length (localWord y.t (j+1)) (selected y.u (m+2)) ∧
      Stored y.rs y.rs.length (localWord y.t (j+2)) (selected y.u (m+4)) ∧
      Stored y.rs y.rs.length (localWord y.t (j+3)) (selected y.u (m+6)) ∧
      Point y 426 (m+8) (6+(j+4)) δ (loopRegs y flag a' b' c' e' z last (j+4)) := by
  have hr : rounds y.t.2.val = 36 := by simp [rounds,hw]
  have h := h.unpack rfl rfl (by decide) (by omega)
  router_alu h 1
  obtain ⟨o₁,g₁,h⟩ := h.reduce rfl rfl rfl rfl (by decide) rfl rfl (Key.parts_split ha.1)
    (by rcases hm with rfl|rfl <;> decide) (by omega) (by omega) (by omega)
    (by unfold groupLow; omega) (fun _ => ha)
  router_alu h 6
  obtain ⟨s₁,h⟩ := h.save (m := m) (i := 0) (j := j) (-8) rfl rfl rfl
    (by decide) (by omega) (by omega) (by decide) g₁ (by unfold expertLow; omega)
  router_alu h 5
  obtain ⟨a₁,b₁,c₁,e₁⟩ := moved (Key.winner (pair y.u m)) ha hb hc he hz
  have h := h.unpack rfl rfl (by decide) (by omega)
  router_alu h 1
  obtain ⟨o₂,g₂,h⟩ := h.reduce rfl rfl rfl rfl (by decide) rfl rfl (Key.parts_split a₁.1)
    (by rcases hm with rfl|rfl <;> decide) (by omega) (by omega) (by omega)
    (by unfold groupLow; omega) (fun _ => a₁)
  router_alu h 6
  obtain ⟨s₂,h⟩ := h.save (m := m+2) (i := 1) (j := j) (-4) rfl rfl rfl
    (by decide) (by omega) (by omega) (by decide) g₂ (by unfold expertLow; omega)
  router_alu h 5
  obtain ⟨a₂,b₂,c₂,e₂⟩ := moved (Key.winner (pair y.u (m+2))) a₁ b₁ c₁ e₁ hz
  have h := h.unpack rfl rfl (by decide) (by omega)
  router_alu h 1
  obtain ⟨o₃,g₃,h⟩ := h.reduce rfl rfl rfl rfl (by decide) rfl rfl (Key.parts_split a₂.1)
    (by rcases hm with rfl|rfl <;> decide) (by omega) (by omega) (by omega)
    (by unfold groupLow; omega) (fun _ => a₂)
  router_alu h 6
  obtain ⟨s₃,h⟩ := h.save (m := m+4) (i := 2) (j := j) 0 rfl rfl rfl
    (by decide) (by omega) (by omega) (by decide) g₃ (by unfold expertLow; omega)
  router_alu h 5
  obtain ⟨a₃,b₃,c₃,e₃⟩ := moved (Key.winner (pair y.u (m+4))) a₂ b₂ c₂ e₂ hz
  have h := h.unpack rfl rfl (by decide) (by omega)
  router_alu h 1
  obtain ⟨o₄,g₄,h⟩ := h.reduce rfl rfl rfl rfl (by decide) rfl rfl (Key.parts_split a₃.1)
    (by rcases hm with rfl|rfl <;> decide) (by omega) (by omega) (by omega)
    (by unfold groupLow; omega) (fun _ => a₃)
  router_alu h 6
  obtain ⟨s₄,h⟩ := h.save (m := m+6) (i := 3) (j := j) 4 rfl rfl rfl
    (by decide) (by omega) (by omega) (by decide) g₄ (by unfold expertLow; omega)
  router_alu h 1
  have h := h.pin (w := j+4) (by
    change (j+4) % 2^32 = j+4
    omega)
  router_alu h 1
  have h := h.pin (w := 524296+4*(j+4)) (by
    change (524296+4*j+16) % 2^64 = _
    omega)
  router_alu h 1
  have h := h.pin (w := (2^32-8+(j+4))%2^32) (by
    change ((2^32-8+j)%2^32+4)%2^32 = _
    omega)
  refine ⟨_,_,_,_,a₃,b₃,c₃,e₃,?_,s₁,s₂,s₃,s₄,
    h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  intro rs hr
  simp only [batchSteps,List.cons_append,List.nil_append,LaneRounds,Key.shift_four]
  exact ⟨o₁,o₂,o₃,o₄,by rwa [Key.shift_four] at hr⟩

/-- All eight selections made by this lane. Every private word
contains the ID extracted from its own pair of reductions. -/
theorem experts (h : Point y 349 15 6 12 (loopRegs y flag a b c e z 0 0))
    (hw : y.t.2.val / 32 = 0) (ha : Key.Good 287 a) (hb : Key.Good 287 b)
    (hc : Key.Good 287 c) (he : Key.Good 287 e) (hz : Key.Good 287 z) :
    LaneRounds y.env.lane z [a,b,c,e] (expertSteps y.u) ∧
    SavedIds y 0 (Key.indices (expertSteps y.u)) ∧
    Point y 458 31 14 91 ((251,8)::routeRegs y flag) := by
  obtain ⟨a₀,b₀,c₀,e₀,eq,h⟩ := beginHeads (j := 0) h (.inl rfl) (by decide)
  change [a,b,c,e] = [a₀,b₀,c₀,e₀] at eq
  cases eq
  obtain ⟨a₁,b₁,c₁,e₁,ha₁,hb₁,hc₁,he₁,hr₁,s₀,s₁,s₂,s₃,h⟩ :=
    batch (j := 0) h (.inl rfl) (by decide) (by decide) hw ha hb hc he hz
  router_alu h 1
  have h := h.branch (q := 349) (ε := 91) rfl rfl (by decide) (by decide) rfl (by decide)
  let win := Key.winner (pair y.u 21)
  have h := h.keep (c := loopRegs y flag a₁ b₁ c₁ e₁ z win 4)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨a₂,b₂,c₂,e₂,eq,h⟩ := beginHeads (j := 4) h (.inr rfl) (by decide)
  change Key.shift win z [a₁,b₁,c₁,e₁] = [a₂,b₂,c₂,e₂] at eq
  have heads_eq := eq
  rw [Key.shift_four] at eq
  cases eq
  obtain ⟨ha₂,hb₂,hc₂,he₂⟩ := moved win ha₁ hb₁ hc₁ he₁ hz
  obtain ⟨_,_,_,_,_,_,_,_,hr₂,s₄,s₅,s₆,s₇,h⟩ :=
    batch (j := 4) h (.inr rfl) (by decide) (by decide) hw ha₂ hb₂ hc₂ he₂ hz
  router_alu h 1
  have h := h.branch (q := 428) (ε := 91) rfl rfl (by decide) (by decide) rfl (by decide)
  router_alu h 1
  have h := h.branch (q := 458) (ε := 91) rfl rfl (by decide) (by decide) rfl (by decide)
  refine ⟨hr₁ (batchSteps y.u 23) ?_,⟨s₀,s₁,s₂,s₃,s₄,s₅,s₆,s₇,trivial⟩,
    h.keep ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  rw [heads_eq]
  exact hr₂ [] trivial

#print axioms experts

end Lachesis.Router

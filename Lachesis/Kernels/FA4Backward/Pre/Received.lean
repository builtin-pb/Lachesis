import Kernels.FA4Backward.Pre.Loaded

/-! # Every butterfly edge carries its partner's current partial sum -/

namespace Lachesis.Backward.Pre
open Front Setup Script
open FA4Causal (G)
variable {S : Launches} {H : History S} {D : Setup S} {t v : S.Thread}
  {c d : Calculation} {j i s : Nat}

def stage (c : Calculation) (j s : Nat) :=
  if s = 0 then c.lane j 8 else (c.steps (4*j+s-1)).sum

namespace Computed

theorem sent (h : Computed D H t c) (hi : i < 32) :
    ∃ k : Nat, (H.runs t)[k]? = some (exchange t c.lane c.steps i) := by
  have mem : exchange t c.lane c.steps i ∈ exchanges t c.lane c.steps 32 :=
    List.mem_reverse.mpr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  apply h.record
  simp only [Calculation.records,List.mem_cons,List.mem_append]
  tauto

theorem fits (h : Computed D H t c) (hj : j < 8) (hs : s < 4) : stage c j s < 2^32 := by
  unfold stage
  split
  · obtain ⟨_,_,_,_,hf⟩ := (h.1.2.1 j hj).2 7 (by decide)
    exact AluOp.gives_f32_lt hf
  exact AluOp.gives_f32_lt (h.1.2.2.1 (4*j+s-1) (by omega)).2

private theorem message (c : Calculation) (j : Nat) (hs : s < 4) :
    outgoing c.lane c.steps (4*j+s) = stage c j s := by
  simp only [outgoing,stage,show (4*j+s)%4 = s by omega,show (4*j+s)/4 = j by omega]

theorem add (h : Computed D H t c) (h' : Computed D H v d)
    (ht : Active D t) (hv : Active D v) (hb : block v = block t)
    (row : tid v/16 = tid t/16) (lane : tid v%16 = tid t%16 ^^^ 2^s)
    (hj : j < 8) (hs : s < 4) :
    G .add (if j < 6 then [stage d j s,stage c j s] else [stage c j s,stage d j s])
      (stage c j (s+1)) := by
  have hi : 4*j+s < 32 := by omega
  obtain ⟨_,mine⟩ := h.sent hi
  obtain ⟨_,other⟩ := h'.sent hi
  have eq : (S.prog.env v).meet full (4*j+s) = (S.prog.env t).meet full (4*j+s) := by
    rw [shuffle_slot,shuffle_slot,hv.launch,ht.launch,hb,show warp v = warp t by unfold warp; omega]
  have src : (S.prog.env v).lane = partner t (distance (4*j+s)) := by
    rw [distance,show (4*j+s)%4 = s by omega]
    exact pre_partner hs row lane
  have got := shuffle_from H.issued.2.1 mine other eq src
  obtain ⟨heard,sumOp⟩ := h.1.2.2.1 _ hi
  rw [heard,message d j hs,Nat.mod_eq_of_lt (h'.fits hj hs)] at got
  have matchVal : (c.steps (4*j+s)).other = stage d j s := (Offer.mk.inj (Option.some.inj got)).2
  simp only [operands,message c j hs,matchVal,show (4*j+s < 24) ↔ (j < 6) by omega] at sumOp
  rw [show stage c j (s+1) = (c.steps (4*j+s)).sum by
    rw [stage,ite_eq_right (by omega),show 4*j+(s+1)-1 = 4*j+s by omega]]
  exact sumOp

end Computed
end Lachesis.Backward.Pre
#print axioms Lachesis.Backward.Pre.Computed.add

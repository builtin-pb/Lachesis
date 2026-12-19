import Proofs.FA4.Output.Invariant

/-!
# Reading the published output into the correction lane

Both the optional rescale and the final drain load sixteen consecutive
columns. Use the schedule's lane points for the location and the
register origin for the element consumed later.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Lachesis.FA4.Matrix Lachesis.Flow

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c j k row w n i base : Nat} {b : Block ℓ c}
  {u : Thread ℓ} {op : LaneOp} {x : ThreadTape d runs u}

theorem output_layout (ht : Matrix.Correction c u)
    (hy : op.output = true) (hv : Lane.valid ⟨op,b.g,j⟩ (keys ℓ) u.2 b.z) :
    transferAt ℓ u (b.lane op j) ∧
    laneCol u.2 (b.lane op j).pc = baseCol true b.g + 16*j ∧
    laneN (b.lane op j).pc = 16 ∧ laneStore (b.lane op j).pc = op.write := by
  have ix (s : Nat) : Lane.ofPC s (b.lane op j).pc = ⟨op,b.g,j⟩ := by
    have hg := b.hg
    have hj : j < 8 := by cases op <;> simp [LaneOp.output,Lane.valid] at hy hv <;> omega
    generalize hpc : (b.lane op j).pc = n
    cases op <;> simp [LaneOp.output] at hy
    all_goals
      simp only [Block.lane,Lane.site,Lane.pc] at hpc
      simp only [Lane.ofPC, ← Nat.mod_eq_sub_mul_div]
      split_ifs at * <;> first | omega | congr 1 <;> try omega
    all_goals
      simp only [← hpc,Nat.add_assoc,Nat.add_sub_cancel_left,Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt (by omega : 26*j+1 < 229),
        Nat.mod_eq_of_lt (by omega : 26*(j+1) < 229),Nat.mul_mod_right,or_true,not_true] at *
    all_goals omega
  have key : laneKey (b.lane op j) = b.z := by
    rw [laneKey,ite_eq_right]
    · cases op <;> simp [LaneOp.output,Block.lane,Lane.site] at hy ⊢
    · cases op <;> simp [LaneOp.output,Block.lane,Lane.site,Lane.pc] at hy ⊢
      all_goals omega
  refine ⟨⟨by rw [ht.cta]; exact b.ht,?_⟩,?_,?_,?_⟩
  · simp only [LaneSite,ix,key]
    exact ⟨Nat.succ_pos _,hv,by simp [Block.lane,Lane.site]⟩
  · rw [laneCol,ix]; cases op <;> first | rfl | contradiction
  · rw [laneN,ix]; cases op <;> first | rfl | contradiction
  · rw [laneStore,ix]; cases op <;> rfl

variable (H : History d f G)
include H

theorem drain (ht : Matrix.Correction c u) (hz : b.z+1 = keys ℓ)
    (hj : j < 8) : f.reached u (b.lane .drain j) := by
  have hv : Lane.valid ⟨.drain,b.g,j⟩ (keys ℓ) u.2 b.z := ⟨b.hz,b.hg,ht.group,hj,hz⟩
  apply H.reached
  apply H.matrix.matrix.required
  exact .inr ⟨(output_layout (b := b) ht rfl hv).1,
    .inr (by simp only [Block.lane,Lane.site,Lane.pc]; omega)⟩

theorem output_load (ht : Matrix.Correction c u) (hs : u.2.val%128 = row)
    (hz : op = .rescaleLd ∧ b.z+1 < keys ℓ ∨ op = .drain ∧ b.z+1 = keys ℓ)
    (hj : j < 8) (hk : k < 16) (hw : AccWord f G b true 7 row (16*j+k) w)
    (hp : f.pos u (base+i) = b.lane op j)
    (he : Origin.Gives x base (.tensor i k) n) : n = w ∧ n < 2^32 := by
  have ho : op.output = true := by rcases hz with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  have hwr : op.write = false := by rcases hz with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  have hv : Lane.valid ⟨op,b.g,j⟩ (keys ℓ) u.2 b.z := by
    rcases hz with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> exact ⟨b.hz,b.hg,ht.group,hj,h⟩
  obtain ⟨hm,hc,hn,hld⟩ := output_layout (b := b) ht ho hv
  apply he.tensor_eq
  intro r hr
  obtain ⟨i,e,v,ub,ev,te,iss⟩ :=
    H.lane_read hm (hld.trans hwr) (by rwa [hn] : k < _) hr hp
  rw [hc,ht.cta,hs,Nat.add_assoc] at ub ev
  have mv : Move f G u i e b j op row (baseCol true b.g+(16*j+k)) := by
    refine ⟨ht.cta,hs,hv,hm,te.1,⟨te.edge.2,by rw [LaneOp.issue,hwr]; exact iss⟩,?_,?_⟩
    · simp [Exec.operand?,Exec.acc?,ev,Op.operand?,hwr]
    · rcases hz with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [Lane.col,Lane.n,baseCol] <;> omega
  obtain ⟨t,q,y,ty,a,hy,hfp,hv'⟩ := hw
  have fp : (G.fp e)[0]? = some (.cell c row (baseCol true b.g+(16*j+k))) := by
    rw [Exec.fp,ev]; rfl
  have rf := (H.facts c).product_rf (b:=b) a (.inr ⟨rfl,j,op,ho,mv⟩) ty te hy
    (by simp [Exec.Reads,Exec.acc?,ev,Op.reads]) (List.mem_of_getElem? hfp)
    (List.mem_of_getElem? fp) ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (by omega : 16*j+k < 128) _⟩
  have hd : G.Delivers y e 0 32 w :=
    ⟨_,_,rf,hfp,fp,by rw [(H.matrix.handoffs c).space_cell]; rfl,hv'⟩
  exact ⟨_,_,ub,hd.operand H.matrix.admitted H.valid ev⟩

#print axioms output_layout
#print axioms drain
#print axioms output_load

end Lachesis.FA4.Out.History

import Kernels.FA4SplitContext.SoftConfined
import Kernels.FA4SplitContext.SoftRing
import Kernels.FA4SplitContext.FBarriers

/-! # The return word and the four coupled named barriers

Every ordinary update comes from the correction group and advances by
one. No bulk transfer, tensor commit or scalar store reaches the word. -/
namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Exec Ring2
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x u : Nat}

theorem returned_word (F : Frame H) (hu : u < 2)
    (active : (plan H x u).Active none ∨
      ∃ e, H.X.fp e = bell x u ∧ H.X.Reads e ∧ H.X.obj e) :
    ∃ z, H.X.fp z = bell x u ∧ (plan H x u).Word H.X none z := by
  have slot : Tile.Low.slot (208+8*u) := by unfold Tile.Low.slot; omega
  have inside : ¬ Tile.Low.apart (208+8*u) := by unfold Tile.Low.apart; omega
  refine Tile.Low.word (x:=x) F (Tile.barriers F) slot ?_ ?_ ?_ active
  · change (Mode.ring (List.replicate 128 0) []).state 0 ∅ = _
    have cap : (Tile.Low.site (208+8*u)).2.val=128 := by interval_cases u <;> rfl
    simp [Mode.state,Mode.came,Mode.debt,Mode.told,Mode.brought,MbState.fresh,cap]
  · intro e h
    rcases h with ⟨_,_,t,i,v,_,_,_,stage⟩|⟨_,t,i,v,_,_,stage⟩
    all_goals
      refine ⟨W15.shared_fp stage.event,?_,?_⟩
      · rw [Exec.Reads,acc?,stage.event]; rfl
      · rw [obj,acc?,stage.event]; rfl
  intro e sent _
  rcases sent with ⟨t,i,n,tx,v,ht,hx,where_,stage⟩|signal
  · obtain ⟨hw,rfl,rfl⟩ := where_.resolve_left inside
    exact ⟨_,_,t,i,v,⟨ht,hx,hw⟩,rfl,rfl,stage⟩
  exact (inside signal.1).elim

theorem exchange_rules (F : Frame H) (C : Certified H) (R : Corr.Fix.Certified H)
    (x : Nat) (hu : u < 2) : (plan H x u).Rules H.X :=
  rules F C R hu (fun active => by
    obtain ⟨z,_,good⟩ := returned_word F hu (.inl active)
    exact ⟨z,good⟩)

end Lachesis.FA4SplitContext.Soft.Link
#print axioms Lachesis.FA4SplitContext.Soft.Link.exchange_rules

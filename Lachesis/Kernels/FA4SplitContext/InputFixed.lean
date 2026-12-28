import Kernels.FA4SplitContext.InputControl

/-! # Steps with a known thread footprint even on refusal -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}

theorem start : Loads c p t Tile.start := by
  rintro _ _ rfl x h _; simp at h

theorem leave : Loads c p t Tile.leave := by
  rintro _ _ rfl x h _; simp at h

theorem init : Loads c p t (Tile.initFence pc) := by
  rintro _ _ rfl x h _; simp at h

theorem fence {op} : Loads c p t (fenceAt pc op) := by
  rintro _ _ rfl x h _; simp at h

theorem fresh {count} : Loads c p t (Tile.fresh pc fp count) := by
  rintro _ _ rfl x h rd
  simp at h
  subst x
  contradiction

theorem scalar {A w} : Loads c p t (Soft.scalar pc fp A w) := by
  rintro _ _ ⟨_,_,_,rfl⟩ x h rd
  simp at h
  subst x
  contradiction

theorem tc {kind ops check} : Loads c p t (tensor (S.prog.env t) pc n kind ops check) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ x h _ <;> simp [syncEvs,meetEv] at h
  rcases h with rfl|rfl <;> exact on_meet rfl

theorem tcDone {store} : Loads c p t (tensorWait (S.prog.env t) pc store) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ x h _ <;> simp [StepOut.fail,syncEvs,meetEv] at h
  rcases h with rfl|rfl <;> exact on_meet rfl

end Lachesis.FA4SplitContext.Tile.Input

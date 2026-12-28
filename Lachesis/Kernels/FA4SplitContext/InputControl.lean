import Kernels.FA4SplitContext.InputSite

/-! # Synchronization records in the forward scripts -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}

theorem on_meet {op : Op Empty .thread} (h : op.obj) :
    Source c p t ⟨[(S.prog.env t).meet full i],op⟩ :=
  .control h (by simp [History.meet])

private theorem on_bar {op : Op Empty .thread} {id : BarId} (h : op.obj) :
    Source c p t ⟨[(S.prog.env t).bar id],op⟩ :=
  .control h (by simp [History.bar])

theorem on_shared {op : Op Empty .thread} (h : op.obj) :
    Source c p t ⟨shared o i n,op⟩ :=
  .control h (by simp [shared])

theorem test {odd} : Loads c p t (observe pc (shared o i n) odd) := by
  rintro _ _ ⟨_,_,rfl⟩ a h _
  simp at h
  rcases h with rfl|rfl <;> exact on_shared rfl

theorem post {tx} : Loads c p t (release pc (shared o i n) tx) := by
  rintro _ _ ⟨_,rfl⟩ a h _
  simp at h
  subst a
  exact on_shared rfl

theorem meeting {g} : Loads c p t (exchange (S.prog.env t) pc g) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ a h _ <;>
    simp [StepOut.fail,syncEvs,meetEv] at h
  all_goals rcases h with rfl|rfl <;> exact on_meet rfl

theorem sync : Loads c p t (warpSync (S.prog.env t) pc) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ a h _ <;> simp [StepOut.fail,syncEvs,meetEv] at h
  rcases h with rfl|rfl <;> exact on_meet rfl

theorem adjust : Loads c p t (Tile.adjust (S.prog.env t) pc (some 1,.wg i j)) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ a h _ <;> simp [StepOut.fail,syncEvs,meetEv] at h
  rcases h with rfl|rfl|rfl
  · exact on_meet rfl
  · exact on_meet rfl
  exact .control rfl (by simp)

theorem block : Loads c p t (barrier (S.prog.env t) pc) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ a h _ <;> simp [StepOut.fail,syncEvs,barEvs,meetEv] at h
  rcases h with rfl|rfl|rfl|rfl <;> first | exact on_meet rfl | exact on_bar rfl

theorem named {id halt} : Loads c p t (Prepare.named (S.prog.env t) pc id n halt) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ a h _ <;> cases halt <;> simp [StepOut.fail,syncEvs,barEvs,meetEv] at h
  · rcases h with rfl|rfl|rfl <;> first | exact on_meet rfl | exact on_bar rfl
  rcases h with rfl|rfl|rfl|rfl <;> first | exact on_meet rfl | exact on_bar rfl

end Lachesis.FA4SplitContext.Tile.Input

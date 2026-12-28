import Kernels.FA4SplitContext.InputStartup
import Kernels.FA4SplitContext.MatrixLifetimeShape

/-! # The cooperative allocator touches the handle, the room and tensor cells -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x : Entry Location}
  {pc i j b n o m u : Nat} {l : Location} {v : Val} {fp : List Location}
  {xs ys : List (Entry Location)}
open Matrix
variable {k : Nat} {winner : Fin 32}

private theorem room {op : Op Empty .thread} (h : op.obj) :
    Source c p t ⟨[(some 1,.alloc i 1)],op⟩ :=
  .control h (by simp)

private theorem area {op : Op Empty .thread} (h : op.obj) :
    Source c p t ⟨Matrix.cells i 0 512,op⟩ := by
  refine .control h ?_
  intro q hq a d
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hq
  obtain ⟨_,_,_,_,rfl⟩ := mem_rectangle.mp mem
  simp

theorem request (H : History c S p f a) (ht : t.1.val=1) :
    Loads c p t (collective (S.prog.env t) 1362 (Nat.pair 512 1336)
      (grant (S.prog.env t) t.2.1.val)) := by
  intro m r shape x mem rd
  by_cases lead : (S.prog.env t).leads = true
  · obtain ⟨s,u,d,rfl,_⟩ := Tensor.Seat.grant_ok H ht lead shape mem
    simp [Tensor.Seat.gift,Room.ask,syncEvs,meetEv] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact on_meet rfl
    · exact on_meet rfl
    · exact room rfl
    · exact area rfl
    · contradiction
    · exact on_meet rfl
    exact on_meet rfl
  obtain ⟨s,u,d,rest,_,_,step,rfl|⟨rfl,_⟩⟩ := shape
  · unfold grant at step
    rw [if_neg lead] at step
    cases step
    simp [syncEvs,meetEv,lead] at mem
    rcases mem with rfl|rfl|rfl <;> exact on_meet rfl
  simp [StepOut.fail,meetEv] at mem

theorem permit :
    Loads c p t (collective (S.prog.env t) pc n (relinquish (S.prog.env t) i)) := by
  rintro _ _ ⟨s,u,d,rest,_,_,step,rfl|⟨rfl,_⟩⟩ x mem _
  · unfold relinquish at step
    split at step <;> cases step <;> simp [syncEvs,meetEv] at mem
    · rcases mem with rfl|rfl|rfl
      · exact on_meet rfl
      · exact on_meet rfl
      exact room rfl
    rcases mem with rfl|rfl <;> exact on_meet rfl
  simp [StepOut.fail,meetEv] at mem

theorem drop :
    Loads c p t (collective (S.prog.env t) pc n (free (S.prog.env t) i)) := by
  rintro _ _ ⟨s,u,d,rest,_,_,step,rfl|⟨rfl,_⟩⟩ x mem _
  · unfold free at step
    split at step <;> cases step <;> simp [syncEvs,meetEv] at mem
    · rcases mem with rfl|rfl|rfl|rfl
      · exact on_meet rfl
      · exact on_meet rfl
      · exact room rfl
      exact area rfl
    rcases mem with rfl|rfl <;> exact on_meet rfl
  simp [StepOut.fail,meetEv] at mem

theorem returned : Range c p t (Matrix.close (S.prog.env t) i) := by
  simp only [Matrix.close,cons,nil,permit,drop,named,leave,true_and]

end Lachesis.FA4SplitContext.Tile.Input

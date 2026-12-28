import Kernels.FA4SplitContext.SoftEntry
import Kernels.FA4SplitContext.SoftExit
import Kernels.FA4SplitContext.SoftAgree
import Kernels.FA4SplitContext.CorrCertified

/-! # The issued prefix of every softmax lane

All candidates agree with visible observations. In particular the last
fully visible action cannot be a rejection. This statement covers both
a run with exits and the partial graph of a possible stall.
-/

namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open Dispatch (Location)
open Corr.Fix (Block FitsRun)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {B : Block c} {n : Nat} {z : State}

structure Certified (H : History c S p f a) : Prop where
  idle : ∀ {t : S.Thread}, t.1.val = 1 → t.2.2.val < 256 →
    c.tickets c.batch ≤ t.2.1.val → FitsRun H t (standby c p f t) 290
  active : ∀ {t : S.Thread}, t.1.val = 1 → t.2.2.val < 256 →
    ∀ B : Block c, c.owner B.b (256*B.m) B.h B.s = t.2.1.val →
    FitsRun H t (trace p f t B (actual H t B)) (fuel B)

variable (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val = 1 → Corr.Receipt H t)
  (N : Numeric H) (U : H.Units)
  (ht : t.1.val = 1)
include F D ht

theorem idle_guide (P : Combine.Path H t (standby c p f t) z n) :
    Guide P (calendar c (t.2.2.val/32) 0 0) 0 0 (standby c p f t) := by
  obtain ⟨first,num⟩ := initial_guide (P:=P) (b:=0) (n:=0) F D ht rfl
  refine first.append ?_
  rw [num,Nat.zero_add]
  exact close_guide

include G R N U
theorem guide (live : t.2.1.val < c.tickets c.batch)
    (P : Combine.Path H t (trace p f t B (actual H t B)) z n) :
    Guide P (timetable t B) 0 0 (trace p f t B (actual H t B)) := by
  have pos := (extent B H.contract).1
  obtain ⟨initially,num⟩ := beginning (P:=P) F D R ht pos
  have rest := all_turns N U pos (exit_guide (P:=P) F D G ht live)
  have first : atBlock p f t B 0 = (priorBlock p f t B).length := by simp [atBlock]
  rw [first] at rest
  have both : Guide P (timetable t B) 0 0 (priorBlock p f t B ++
      (blocks f t B (actual H t B) 0 0 ++ pickup t c.batch 0 (0+size B))) := by
    refine initially.append ?_
    rw [num,Nat.zero_add,Nat.zero_add]
    exact rest
  rw [←List.append_assoc] at both
  exact both

omit ht in
theorem verified (A : Replies H) : Certified H where
  idle {t} ht hw ended := by
    have plans : Guided H t.2.1.val (t.2.2.val/32) (calendar c (t.2.2.val/32) 0 0) := by
      intro u hu same warp
      obtain ⟨z,⟨P⟩⟩ := standby_path H hu (by omega) (by omega)
      exact ⟨_,_,_,P,by rw [←warp]; exact idle_guide F D hu P⟩
    obtain ⟨z,⟨P⟩⟩ := standby_path H ht hw ended
    exact ⟨z,P,(idle_guide F D ht P).checked plans F A ht⟩
  active {t} ht hw B owner := by
    have live := live_of_owner H owner
    have plans : Guided H t.2.1.val (t.2.2.val/32) (timetable t B) := by
      intro u hu same warp
      obtain ⟨z,⟨P⟩⟩ := path H hu (by omega) B (owner.trans same.symm) (actual H u B)
      refine ⟨_,_,_,P,?_⟩
      unfold timetable
      rw [←warp]
      exact guide F D G R N U hu (same.symm ▸ live) P
    obtain ⟨z,⟨P⟩⟩ := path H ht hw B owner (actual H t B)
    exact ⟨z,P,(guide F D G R N U ht live P).checked plans F A ht⟩

end Lachesis.FA4SplitContext.Soft

#print axioms Lachesis.FA4SplitContext.Soft.verified

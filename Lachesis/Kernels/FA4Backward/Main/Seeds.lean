import Kernels.FA4Backward.Main.Shape
import Kernels.FA4Backward.Main.NamedEvents

/-! # The initialization sites

Read the offsets off the actual actions in the prefix before the
last cluster rendezvous. The list fixes the initializer's lane and
the number of arrivals. An offset occurs only once. -/

namespace Lachesis.Backward.Main.Init
open Front Setup Script Exec

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {p i j : Nat} {a : Act} {b : MbCount}

private theorem injective {q : Nat} {d : MbCount}
    (eq : fixed (seed t p b) = fixed (seed t q d)) : p = q ∧ b = d := by
  have h : seed t p b = seed t q d := by
    have same := Act.localStep.inj eq
    exact Eq.mp (congrFun same (seed t p b)) rfl
  simp only [seed,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,
    Lachesis.Access.mk.injEq,Op.fresh.injEq,and_true] at h
  obtain ⟨fp,rfl⟩ := h
  have e := congrArg (fun xs : List Place => xs[0]?) fp
  rw [sharedBytes_get (by decide : 0 < 8),sharedBytes_get (by decide : 0 < 8)] at e
  simpa [FA4Causal.sm_eq] using e

noncomputable def stamp (t : S.Thread) : Act → Option (Nat × MbCount)
  | .localStep f => by
    classical
    exact if h : ∃ z : Nat × MbCount, fixed (seed t z.1 z.2) = .localStep f then
      some h.choose else none
  | _ => none

theorem identified {z : Nat × MbCount} : stamp t a = some z ↔ a = fixed (seed t z.1 z.2) := by
  cases a with
  | localStep f =>
    rw [stamp]
    split
    · rename_i h
      constructor
      · intro eq
        rw [← Option.some.inj eq]
        exact h.choose_spec.symm
      intro eq
      exact congrArg some (Prod.ext_iff.mpr (injective (h.choose_spec.trans eq)))
    rename_i h
    exact iff_of_false (by simp) (fun eq => h ⟨z,eq.symm⟩)
  | _ => simp [stamp,fixed]

private theorem seeded : stamp t (fixed (seed t p b)) = some (p,b) :=
  identified.mpr rfl

private theorem map_gate {P : Prop} [Decidable P] {f : List Act} :
    (gate P f).filterMap (stamp t) = if P then f.filterMap (stamp t) else [] := by
  unfold gate
  split <;> rfl

theorem divided (D : Setup S) (t : S.Thread) :
    prologue D t = (headerActs t ++ loader t ++ init D t) ++ meeting t := by
  simp only [prologue,program,List.append_assoc]

theorem marks (D : Setup S) (t : S.Thread) :
    ((init D t).filterMap (stamp t)).map (fun z => (z.1,z.2.val)) =
      (if warp t = 0 ∧ lane t = leader D t then
        [(0,2-block t%2),(8,1),(16,2-block t%2),(24,1),(32,1),(40,8),(48,1),(56,8),
         (64,1),(72,16),(80,1),(88,16),(96,16),(104,2),(112,1),(120,1),(144,1),
         (152,8),(296,32),(304,2-block t%2),(312,1),(320,2-block t%2),(328,1),
         (336,1),(344,2),(352,2)] else []) := by
  simp only [init,seeds,picked,elect,together,List.filterMap_cons,List.filterMap_nil,
    map_gate,seeded,show ∀ (p q : Nat) (f : Nat → Record → Prop), stamp t (.check p q f) = none from
      fun _ _ _ => rfl]
  split_ifs <;> first | rfl | (exfalso; tauto)

end Lachesis.Backward.Main.Init
#print axioms Lachesis.Backward.Main.Init.marks

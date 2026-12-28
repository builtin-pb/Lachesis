import Kernels.FA4SplitContext.MapProtectOrigin
import Kernels.FA4SplitContext.MatrixTensorOrigin
import Kernels.FA4SplitContext.CorrQueryOrigin

/-! # Unit accesses outside the loader cannot escape the CTA
For a step preserved by deleting the nonlocal address spaces, the
generic placement theorem confines every location in its units. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Async
open Front Flow Warp
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {s z : State} {r : Record} {u : Told} {v : Pick}
  {i : Instr Reg} {e : Env Reg Location} {l : Location} {wr : Bool}

def localOnly (e : Env Reg Location) : Env Reg Location :=
  { e with locate := fun w k n => match w with
    | .sp .tmem | .sp .shared | .cluster => e.locate w k n
    | _ => none }

def Safe (S : Launches) (r : Record) :=
  ∀ us ∈ r.unit, ∀ b ∈ us, ∀ l ∈ b.fp, CScan.localLoc S l

private theorem away (H : History c S p f a) (ht : t.1.val=1)
    (pl : Placed (localOnly (S.prog.env t)) i wr l) : CScan.localLoc S l := by
  rcases pl with ⟨w,_,_,loc,_⟩|⟨_,rfl⟩|⟨m,rfl⟩|alloc|wg
  · simp only [localOnly] at loc
    split at loc
    · exact Effect.tmem loc
    · exact Effect.shared H ht (.inl rfl) loc
    · exact Effect.shared H ht (.inr rfl) loc
    contradiction
  · exact Effect.bar t _
  · change CScan.localLoc S ((S.prog.env t).round m)
    have eq : (S.prog.env t).round m =
        (some t.1.val,Loc.cround (S.launches[t.1].ℓ.clusters.clu t.2.1.val) m) := by
      rw [Launches.env_own,Launches.late]
      split <;> rfl
    rw [eq]
    intro h
    have he := (Launches.space_byte t.1 (.cround (S.launches[t.1].ℓ.clusters.clu t.2.1.val) m)).symm.trans h
    cases he
  · exact Effect.allocation alloc
  exact Effect.wg wg

theorem safe (H : History c S p f a) (ht : t.1.val=1)
    (step : Instr.step (S.prog.env t) s u v i = some (r,z))
    (same : Instr.step (localOnly (S.prog.env t)) s u v i =
      Instr.step (S.prog.env t) s u v i) : Safe S r := by
  obtain ⟨hp,hm⟩ := plain H ht
  rw [←same] at step
  exact fun us hu b hb l hl => away H ht
    ((instr_fp (env:=localOnly (S.prog.env t)) hp step hm).1 us hu b hb l hl)

set_option maxHeartbeats 2200000 in
private theorem independent (plain : Matrix.Tensor.independent i) :
    Instr.step (localOnly e) s u v i = Instr.step e s u v i ∨
      (Instr.step e s u v i = some (r,z) → r.unit=[]) := by
  unfold Matrix.Tensor.independent at plain
  split at plain <;> try contradiction
  all_goals try (left; rfl)
  all_goals
    right
    intro h
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    try contradiction
    try cases_type* Exists And
    try subst_vars
    rfl

theorem independent_step (H : History c S p f a) (ht : t.1.val=1)
    (plain : Matrix.Tensor.independent i)
    (step : Instr.step (S.prog.env t) s u v i = some (r,z)) : Safe S r := by
  rcases independent (e:=S.prog.env t) (s:=s) (u:=u) (v:=v) (r:=r) (z:=z) plain with h|h
  · exact safe H ht step h
  simp [Safe,h step]

end Lachesis.FA4SplitContext.Tile.Input.Async
#print axioms Lachesis.FA4SplitContext.Tile.Input.Async.independent_step

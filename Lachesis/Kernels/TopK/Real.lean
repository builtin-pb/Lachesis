import Kernels.TopK.Engine
import Proofs.Exist.Theorem
import Proofs.Exist.Decoded

/-! # A safe launch has a run that comes to its end -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- What a line's record copies, it copies through no map. -/
theorem unit_step {env : Env Reg Loc} {s z : TState Reg} {r : Rec} {g i told pick} (hk : kind (g, i) = true) (h : Instr.step env s told pick i = some (r, z)) :
    ∀ u ∈ r.unit, ∀ x ∈ u, ∀ b, x.op.operand? ≠ some (.map b) := by
  have nil (h : r.unit = []) : ∀ u ∈ r.unit, ∀ x ∈ u, ∀ b, x.op.operand? ≠ some (.map b) := fun u hu => by rw [h] at hu; cases hu
  cases i
  case cpBulk =>
    unfold kind at hk
    split at hk <;> rename_i heq <;> first | cases hk | skip
    all_goals cases heq
    obtain ⟨ls, ld, lm, v, w, -, -, -, rfl, -⟩ := step_cpBulk h
    simp [tileRec, Op.operand?, Access.signal]
  case bar =>
    unfold kind at hk
    split at hk <;> rename_i heq <;> first | cases hk | skip
    all_goals cases heq
    refine nil ?_
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    try cases_type* Exists And
    exact meetStep_unit ‹_›
  all_goals
    first
    | (exfalso; cases g <;> simp [kind] at hk; done)
    | (refine nil ?_
       simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
       try cases_type* Exists And
       first
       | (subst_vars; rfl)
       | exact meetStep_unit ‹_›)

theorem fit_of (h : Setup k d) (hd : decodeKernelText text = .ok d) : Exist.Fit (k.prog d) := by
  have hbar : (d.body.all fun p => match p.2 with | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive) | _ => true) = true := by
    refine List.all_eq_true.2 fun p hp => ?_
    have hk := List.all_eq_true.1 h.dec.kinds _ hp
    obtain ⟨g, i⟩ := p
    cases i <;> try rfl
    unfold kind at hk
    split at hk <;> simp_all
  refine Exist.fit_of_tiled hd ?_ (by rw [h.dec.peers]; nofun) (Exist.counts_of_immediate hbar) (Exist.syncs_of_immediate hbar) (by simp [Realizable.Elements, h.host.maps])
    fun _ _ _ _ _ _ t s _ => ⟨fun g a b hm => ?_, fun r z hv => ?_⟩
  · simp [Clusters.Tiles, h.host.grid, h.host.cluster, Nat.mod_one]
  · have := List.all_eq_true.1 h.dec.kinds _ (List.mem_of_getElem? hm)
    cases g <;> simp [kind] at this
  · unfold Valid at hv
    split at hv
    · rename_i g i hc
      have hk := List.all_eq_true.1 h.dec.kinds _ (List.mem_of_getElem? hc)
      rcases post_of_step hv with ⟨-, _, _, h'⟩ | ⟨-, rfl, -⟩
      · exact unit_step hk h'
      · simp [Exist.NamesPlaced]
    · cases hv

theorem realizable_of (h : Setup k d) (hd : decodeKernelText text = .ok d) (hs : (k.prog d).Safe) : Realizable (k.prog d) := Exist.realizable_of_safe (fit_of h hd) hs
end Lachesis.TopK
#print axioms Lachesis.TopK.realizable_of

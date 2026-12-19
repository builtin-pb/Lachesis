import Proofs.AdamW.Code
import Proofs.AdamW.Sample
import Proofs.Kit.Flow.Private

/-!
# Facts read off the decoded kernel

The check sees the actual parameter declarations, the whole body for
separation, and each mode's entry and ten loop paths for the thread proof.
-/

namespace Lachesis.Adam

open Front Flow

def layout : List (Nat × Nat × Nat) :=
  [(262144,8,8), (524288,8,8), (786432,3048,8), (1048576,1,1),
   (1310720,4,4), (1572864,4,4), (1835008,4,4), (2097152,4,4),
   (2359296,4,4), (2621440,4,4), (2883584,4,4), (3145728,4,4)]

def Parameters (d : KDecoded) : Prop :=
  d.params.map (fun v => (v.base, v.size, v.align)) = layout ∧
  (d.params.map (·.name)).Nodup ∧
  (∀ q ∈ d.params, ∀ v ∈ d.params, v ≠ q → Apart v.base v.size q.base q.size) ∧
  d.V.vars.filter (·.space != .shared) = d.params

instance (d : KDecoded) : Decidable (Parameters d) := by unfold Parameters Apart; infer_instance

def Decoded (d : KDecoded) : Prop :=
  d.peers = false ∧ d.paired = false ∧ d.sregs = [.ctaid .x, .ntid .x, .tid .x] ∧ Parameters d ∧
  (∀ gi ∈ d.body, gi.2.calm = true) ∧ (∀ gi ∈ d.body, windows gi.2 = true) ∧
  d.body[393]? = some (none, .exit) ∧
  ∀ mode < 2, entryCheck d mode = true ∧ ∀ n < 5, ∀ again, loopCheck d mode n again = true

instance (d : KDecoded) : Decidable (Decoded d) := by unfold Decoded; infer_instance

/-- One evaluation of the PTX front end, including admission of the sample in both modes. -/
theorem decoded : (decodeKernelText text).toOption.any
    (fun d => decide (Decoded d) && ((sample true).checkAdmits d && (sample false).checkAdmits d)) = true := by native_decide

theorem Decoded.of {d : KDecoded} (hd : decodeKernelText text = .ok d) : Decoded d := by
  have h := decoded
  rw [hd] at h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

end Lachesis.Adam

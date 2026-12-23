import Proofs.Snapshot.Shared.Slice.Crossing

/-! # Presence or absence of a whole guarded section -/
namespace Lachesis.Slice.Fragment
open Flow Project

def avoids (b : Fragment) (code : List Line) (ρ : Valuation) (a z : Nat) :=
  b.paths code ρ a (fun q => decide (q < a ∨ z ≤ q))

/-- A visit to a specified PC is forced on paths past it when active.
When inactive even a stop inside the skipped region is excluded. -/
def guardAt (b : Fragment) (code : List Line) (ρ : Valuation)
    (a z p : Nat) (on : Bool) (keep : Nat → Bool := fun _ => true) :=
  if on then b.required code ρ p keep else decide (a ≤ p ∧ p < z) && b.avoids code ρ a z

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
    {x : Trace e rs} {i j k p a z : Nat} {b : Fragment} {ρ : Valuation}
    (h : b.Image x i j ρ) (start : x.st 0 = e.start) {on : Bool} {keep : Nat → Bool}

namespace Image
include h start

theorem outside (test : b.avoids e.code ρ a z)
    (lo : i ≤ k) (hi : k ≤ j) (live : k ≤ rs.length) :
    (x.st k).pc < a ∨ z ≤ (x.st k).pc := by
  rcases h.traverse start test lo hi live with ok|⟨m,l,r,ok,ge⟩
  · exact of_decide_eq_true ok
  have u := of_decide_eq_true ok
  exact .inr ((u.resolve_left (not_lt.mpr ge)).trans (h.mono l r.le hi live))

theorem ran (g : b.guardAt e.code ρ a z p on keep)
    (lo : i ≤ k) (hi : k ≤ j) (live : k ≤ rs.length) (atSite : (x.st k).pc = p) : on := by
  cases on with
  | true => rfl
  | false =>
    obtain ⟨inside,out⟩ := Bool.and_eq_true_iff.mp g
    have blocked := h.outside start out lo hi live
    have within := of_decide_eq_true inside
    omega

theorem earlier (g : b.guardAt e.code ρ a z p on keep) (yes : on)
    (lo : i ≤ k) (hi : k ≤ j) (live : k ≤ rs.length) (past : p < (x.st k).pc) :
    ∃ m, i ≤ m ∧ m < k ∧ (x.st m).pc = p := by
  rw [yes] at g
  exact h.prior start g lo hi live past

end Image
end Lachesis.Slice.Fragment

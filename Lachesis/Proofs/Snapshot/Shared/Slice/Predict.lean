import Proofs.Snapshot.Shared.Slice.Fragment
import Proofs.Snapshot.Shared.Project.Series

/-!
# The concrete observations of a pass

The checker compares a proposed answer on the selected operands of
every instruction, including optional instructions and those without
an answer yet. Entry and exit expose only live registers.
-/
namespace Lachesis.Slice.Fragment
open Flow Project

def regs (b : Fragment) (p : Nat) (ρ : Valuation) : Values :=
  (b.live p).map fun d => (d,some (((b.view p).form d).eval ρ))

def predict (b : Fragment) (code : List Line) (ρ : Valuation)
    (inspect : Nat → Line → List (Src Nat)) (expected : Nat → List Nat) : Bool :=
  sectionOK code b.first b.last fun p l =>
    let args := inspect p l
    args.all ((b.view p).available p) &&
      (args.map fun a => ((b.view p).src a).eval ρ) == expected p

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
    {x : Trace e rs} {i j k p : Nat} {b : Fragment} {ρ cap : Valuation} {s : State}
    {inspect : Nat → Line → List (Src Nat)} {expected : Nat → List Nat}
    {l : Line} {vs ws : Values}

private theorem seen (ds : List Nat) (f : Nat → Nat) :
    Has s (ds.map fun d => (d,some (f d))) ↔ ∀ d ∈ ds, s.regs d = some (f d) := by
  induction ds with
  | nil => simp [Has]
  | cons d ds ih => simp [Has,ih]

theorem beginAt (entry : x.reach i b.first vs) (good : b.regs b.first ρ = vs)
    (live : i ≤ rs.length) : (x.st i).pc = b.first ∧ b.Knows (x.st i) ρ := by
  obtain ⟨pc,h⟩ := entry live
  refine ⟨pc,?_⟩
  rw [← good,regs,seen] at h
  intro d hd
  rw [pc] at hd ⊢
  exact h _ hd

namespace Image
variable (h : b.Image x i j ρ)
include h

theorem finish (good : b.regs b.last ρ = ws) : x.reach j b.last ws := by
  intro le
  have pc := h.walk.endAt le
  refine ⟨pc,?_⟩
  rw [← good,regs,seen]
  intro d hd
  rw [← pc] at hd ⊢
  exact h.holds h.walk.le le_rfl le _ hd

end Image
end Lachesis.Slice.Fragment

import Kernels.TopkMask.Contract
import Kernels.TopkMask.Text
import Proofs.Kit.Sample

/-! # The recorded launch, twice at the same virtual addresses

The two calls share their state. The other three arrays are fresh each time.
The witness depends on the text, not on the claim. -/

namespace Lachesis.TopkMask
open Front

/-- The first call of the witness. All logits tie at zero. -/
def sample : KLaunch where
  arch := Env.b300
  grid := (96, 1, 1)
  block := (1024, 1, 1)
  dyn := 204672
  args := [0x7f0002000000, 0x7f0004000000, 0x7f0001000000, 0, 151936, 32, 0x7f0000000000, 50648, 3]
  allocs := [
    ⟨0x7f0000000000, 1048576, fun _ => some 0⟩,
    ⟨0x7f0001000000, 128, fun i => some (if i % 4 = 0 then 20 else 0)⟩,
    ⟨0x7f0002000000, 19447808, fun _ => some 0⟩,
    ⟨0x7f0004000000, 19447808, fun _ => none⟩]
  leader := fun _ _ _ => 0
  policy := fun _ => false

private def start (m : Nat) : Nat → Option (Fin 256) :=
  (sample.allocs[if m = 0 then 0 else (m - 1) % 3 + 1]?).elim (fun _ => none) (·.init)

private def step (d : KDecoded) (j : Nat) : Launched where
  d := d
  ℓ := sample
  memory := memory j
  prereqs := if j = 0 then [] else [j - 1]

def real : List KDecoded → Launches
  | [d] => ⟨[step d 0, step d 1], start⟩
  | _ => ⟨[], start⟩

private theorem twenty (r : Nat) (hr : r < 32) : k sample r = 20 := by
  interval_cases r <;> decide +kernel

private theorem ordinary (d : KDecoded) (j : Nat) : Call 0x7f0000000000 j (step d j) where
  stream := ⟨rfl, rfl, rfl⟩
  ordinary := ⟨rfl, rfl⟩
  gpu := rfl
  batch := by dsimp only [step]; decide +kernel
  width := by dsimp only [step]; decide +kernel
  grid := by dsimp only [step]; decide +kernel
  block := ⟨rfl, rfl⟩
  shared := by dsimp only [step]; decide +kernel
  params := by dsimp only [step]; decide +kernel
  buffers := by dsimp only [step]; decide +kernel
  aligned := by dsimp only [step]; decide +kernel
  logits := by
    refine ⟨sample.allocs[2], List.getElem_mem .., le_refl _, ?_, fun _ _ => rfl⟩
    dsimp only [step]; decide +kernel
  gathered := by
    refine ⟨sample.allocs[1], List.getElem_mem .., le_refl _, ?_, fun _ _ => rfl⟩
    dsimp only [step]; decide +kernel
  limits r hr := by
    change 1 ≤ k sample r ∧ k sample r ≤ vocab sample
    rw [twenty r hr]
    decide +kernel

private theorem launches (d : KDecoded) (ha : sample.Admits d)
    (hv : ∀ v ∈ d.V.vars, v.space ≠ .global) : (real [d]).Admits [d] := by
  refine ⟨by simp [real], fun g hg => ?_, fun j g hj => ?_⟩
  · simp only [real, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    all_goals
      refine ⟨List.mem_singleton_self _, ha, hv, fun i a hi => ?_, by simp [step]⟩
      have lt : i < 4 := (List.getElem?_eq_some_iff.1 hi).1
      interval_cases i <;> cases hi <;> simp [step, memory, real, start, sample]
  · have lt : j < 2 := (List.getElem?_eq_some_iff.1 hj).1
    interval_cases j <;> cases hj <;> simp [step, real]

private theorem hosted (d : KDecoded) : Contract (real [d]) [d] := by
  refine ⟨fun _ _ => rfl, 0x7f0000000000, fun j g hj => ?_⟩
  have lt : j < 2 := (List.getElem?_eq_some_iff.1 hj).1
  interval_cases j <;> cases hj <;> exact ordinary _ _

/-- A host can launch this text, twice, under the contract. -/
theorem real_is : ∃ ds, [text].mapM (decodeKernelText · (dependent := true)) = .ok ds ∧
    (real ds).Admits ds ∧ Contract (real ds) ds := by
  refine ⟨[text.program], ?_, launches _ (KLaunch.admits_of_check ?_) ?_, hosted _⟩
  · simp only [List.mapM_cons, List.mapM_nil, text.decoded]
    rfl
  · decide +kernel
  · decide +kernel

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.text.decoded
#print axioms Lachesis.TopkMask.real_is

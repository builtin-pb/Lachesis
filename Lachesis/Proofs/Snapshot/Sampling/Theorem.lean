import Proofs.Snapshot.Sampling.Goal
import Proofs.Snapshot.Sampling.Law

/-!
# How far the kernel is from exact top-k and top-p sampling

**What it tells who samples with it.** Exact sampling keeps the tokens that top-k and top-p leave and draws one of them, each with its
probability's share of theirs. The kernel does this in 32-bit floats, by drawing again until a kept token comes.

`accurate` says what the floats change in one draw: the token written is the very one exact arithmetic would write, had
each random fraction and top-p been off by at most `slack V`, `(V + 65536) / 2 ^ 32`, under 0.005 % for a vocabulary of 128K. So a token
that top-k rules out is never written, and one that top-p rules out only if the tokens more probable than it weigh less than top-p and
that margin. The first round's fraction may be off by as much again as the row's sum is from 1, for the kernel takes the row to be
normalized; the later rounds use what it has added up itself.

`random_draws` says what that makes of the token's chances: it is what the kernel's algorithm (`Writes`) gives for the generator's numbers, and for truly
random ones the algorithm draws from the kept tokens in proportion to their probabilities, any set of them with the right chance to within 0.2
percentage points in a usual case, and to within a stated bound in any (`Samples`, `Law.lean`). That the generator's numbers behave like truly random
ones is not proved, and nothing is said of two outputs together: calls that reuse a seed and offset reuse the numbers.

Both ask that the vocabulary be under `2 ^ 31`, the row's numbers in `[0, 1]` and one of them normal, top-k at least 1 and top-p positive, normal and finite.
-/
namespace Lachesis.Samp
open Front Lachesis.Float
open Targets.FiTopkToppSampling hiding text

/-- **Token `s` is what exact arithmetic writes for output `b`**, with a top-p off by at most `slack` of it, and random fractions off by at
most `slack`, the first also by as much as the row's sum misses 1. -/
def Accurate (ℓ : KLaunch) (d : KDecoded) (b s : Nat) : Prop := ∃ (p' : ℝ) (r' : Nat → ℝ),
  |p' - real (topP ℓ d b)| ≤ slack (V ℓ) * real (topP ℓ d b) ∧
  (∀ t, 0 ≤ r' t ∧ r' t < 1 ∧ |r' t - fraction (random (seed ℓ d b) (offset ℓ d b) b t)| ≤
    slack (V ℓ) + if t = 0 then |1 - ∑ j ∈ Finset.range (V ℓ), real (prob ℓ d b j)| else 0) ∧
  Exact (prob ℓ d b) (V ℓ) (topK ℓ d b) p' r' 0 s

/-- **With truly random numbers the kernel samples by top-k and top-p.** Where an output's row holds floats in `[0, 1]` (words up to 1.0's), one of
them a normal float, its top-k is at least 1 and its top-p a positive normal float, every complete execution writes for it, as valid, the token
that `Writes` gives for its generator's numbers, and `Writes` of truly random numbers gives each token its top-k top-p probability, to within the
bound of `Samples`. -/
theorem random_draws : ∀ ℓ d, decodeKernelText Targets.FiTopkToppSampling.text = .ok d → Contract ℓ d → V ℓ < 2 ^ 31 →
    ∀ runs, (ℓ.prog d).Runs runs → (ℓ.prog d).Complete runs → ∀ (E : Type) (X : Exec _ E), (ℓ.prog d).Executes runs X → X.Admitted →
    ∀ b < B ℓ, (∀ j < V ℓ, prob ℓ d b j ≤ 0x3F800000) → (∃ j < V ℓ, 0x00800000 ≤ prob ℓ d b j) → 0 < topK ℓ d b →
      0x00800000 ≤ topP ℓ d b ∧ topP ℓ d b < 0x7F800000 →
      (∃ s, Written ℓ X b (Targets.FiTopkToppSampling.tokens ℓ + 4 * b) 4 s ∧ Written ℓ X b (valid ℓ + b) 1 1 ∧
        Writes (prob ℓ d b) (V ℓ) (topK ℓ d b) (topP ℓ d b) (random (seed ℓ d b) (offset ℓ d b) b) s) ∧
      Samples (prob ℓ d b) (V ℓ) (topK ℓ d b) (topP ℓ d b) := by
  intro ℓ d hd hc small runs hr complete E X hx ha b hb unit some_ hk hp
  obtain rfl := Except.ok.inj (hd.symm.trans decoded)
  obtain ⟨c, rfl, s, does, w1, w2⟩ := (output (won hc) hc hr complete hx ha).2.1 small b hb
  have same : chunks ℓ = (V ℓ + 4095) / 4096 := by unfold chunks voc; have : V ℓ = arg ℓ 8 := rfl; omega
  unfold Does at does
  rw [same] at does
  obtain ⟨y, -, -, rfl, -⟩ := exact_of_drawn small unit some_ hk hp (fun t => random_lt ..) (weights (known_of hc c).probs (by omega) (by omega)) does
  exact ⟨⟨y, w1, w2, does⟩, law small unit some_ hk hp⟩

/-- **One draw's numerics.** For the same outputs, the token written is `Accurate`. -/
theorem accurate : ∀ ℓ d, decodeKernelText Targets.FiTopkToppSampling.text = .ok d → Contract ℓ d → V ℓ < 2 ^ 31 →
    ∀ runs, (ℓ.prog d).Runs runs → (ℓ.prog d).Complete runs → ∀ (E : Type) (X : Exec _ E), (ℓ.prog d).Executes runs X → X.Admitted →
    ∀ b < B ℓ, (∀ j < V ℓ, prob ℓ d b j ≤ 0x3F800000) → (∃ j < V ℓ, 0x00800000 ≤ prob ℓ d b j) → 0 < topK ℓ d b →
      0x00800000 ≤ topP ℓ d b ∧ topP ℓ d b < 0x7F800000 →
      ∃ s, Written ℓ X b (Targets.FiTopkToppSampling.tokens ℓ + 4 * b) 4 s ∧ Written ℓ X b (valid ℓ + b) 1 1 ∧ Accurate ℓ d b s := by
  intro ℓ d hd hc small runs hr complete E X hx ha b hb unit some_ hk hp
  obtain ⟨⟨s, w1, w2, does⟩, -⟩ := random_draws ℓ d hd hc small runs hr complete E X hx ha b hb unit some_ hk hp
  obtain ⟨_, p', r', ⟨⟩, h1, h2, h3⟩ := exact_of_drawn small unit some_ hk hp (fun t => random_lt ..) (kernel_weights unit) does
  exact ⟨s, w1, w2, p', r', h1, h2, h3⟩

#print axioms kernel
#print axioms samples
#print axioms accurate
#print axioms random_draws
end Lachesis.Samp

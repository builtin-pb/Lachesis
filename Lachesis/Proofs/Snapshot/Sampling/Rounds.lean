import Proofs.Snapshot.Sampling.Prologue
import Proofs.Snapshot.Sampling.Decide
import Proofs.Snapshot.Sampling.Scan
import Proofs.Snapshot.Sampling.Count
import Proofs.Snapshot.Sampling.Drawn

/-!
# Every CTA wins

A round draws a target, scans the row for its token, weighs it, and writes it or narrows the interval (`round`). The interval's
lower end grows with each round and is at most `+∞`, so the rounds end (`rounds`).
-/
namespace Lachesis.Samp
open Front Lockstep
open Targets.FiTopkToppSampling hiding text V

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {t low high q g i n : Nat} {C0 : Cfg ℓ.nthreads} {Q : Cfg ℓ.nthreads → Prop}

/-- **The scan** of the chunks left, two at a time. -/
theorem scans (K : Known ℓ c) (I : Span low high q) (B : Chunk ℓ c t low high q g i C0)
    (rest : ∀ C' s, Picked ℓ c t low high q g s C' → Wins program c Q n C') : Wins program c Q (n + 651 * chunks ℓ) C0 := by
  suffices ∀ k {i C0}, chunks ℓ - i ≤ k → Chunk ℓ c t low high q g i C0 → Wins program c Q (n + 651 * k) C0 from this _ (Nat.sub_le ..) B
  intro k
  induction k with
  | zero => intro i C0 h B; have := B.more; omega
  | succ k ih =>
    intro i C0 h B
    refine (scan (n := n + 651 * k) K B I fun C' h' => ?_).mono (by omega)
    rcases h' with h' | ⟨s, h'⟩
    · exact ih (by omega) h'
    · exact (rest C' s h').mono (by omega)

/-- The ticks of a round. -/
def lap (ℓ : KLaunch) : Nat := 789 * chunks ℓ + 600

/-- **What output `c` does from round `t` on**, in full. -/
abbrev Does (ℓ : KLaunch) (c : Fin ℓ.nctas) (t : Nat) (r : Nat × Nat × Nat) (s : Option Nat) : Prop :=
  Drawn' (prb ℓ c) (voc ℓ) (topK ℓ program c) (fun x => weight (Samp.row (prb ℓ c) (voc ℓ)) x (chunks ℓ)) (topP ℓ program c) (rnd ℓ c) t r s

/-- **The rounds**, `k` bounding how far the interval's lower end may still grow; what a round does is part of what the first does. -/
theorem rounds (K : Known ℓ c) (O : Outlets ℓ c) (k : Nat) (hk : 0x7F800000 - low ≤ k) (I : Span low high q)
    (R : Round ℓ c t low high q C0) (all : voc ℓ < 2 ^ 31 → ∀ s, Does ℓ c t (low, high, q) s → Does ℓ c 0 (0, 0x3F800000, 0x3F800000) s) :
    Wins program c (End ℓ c (Does ℓ c 0 (0, 0x3F800000, 0x3F800000))) (lap ℓ * (k + 1)) C0 := by
  induction k generalizing t low high q C0 with
  | zero => have := I.open_; have := I.posHigh.le; omega
  | succ k ih =>
    have floats : ∀ j, Samp.row (prb ℓ c) (voc ℓ) j < 2 ^ 32 := row_lt fun j _ => K.probs j
    -- the token is weighed and judged
    have judge : ∀ g x C', Aim (rnd ℓ c t) q g → (voc ℓ < 2 ^ 31 → Passed (prb ℓ c) (voc ℓ) low g (some x)) → Pivot ℓ c t low high q g x C' →
        Wins program c (End ℓ c (Does ℓ c 0 (0, 0x3F800000, 0x3F800000))) (lap ℓ * (k + 1) + 10 + 1 + (1494 - 1478) + 354 + 138 * chunks ℓ) C' := by
      refine fun g x C' tg sc P => count K P I fun C1 m cnt mid m' cnt' W => ?_
      obtain rfl := W.weight
      obtain rfl := W.weight'
      refine verdict K O W (fun h small => all small _ ?_) fun h narrower C2 R' => ?_
      · rcases h with h | ⟨h, h'⟩
        · exact .kept tg (sc small) h
        · exact .last tg (sc small) h W.midpoint h'
      obtain ⟨px, gt⟩ := less_pos I.posLow (K.probs x) P.candidate
      obtain ⟨m, only, pm, -⟩ := midpoint px I.posHigh (by omega) (by have := I.open_; omega)
      obtain ⟨p1, p2, lt⟩ := narrowed_above (n := voc ℓ) (k := topK ℓ program c) (p := topP ℓ program c) (m := weight (Samp.row (prb ℓ c) (voc ℓ)) (prb ℓ c x) (chunks ℓ))
        (m' := weight (Samp.row (prb ℓ c) (voc ℓ)) mid (chunks ℓ)) I.posLow I.posHigh ((less_iff I.posLow I.posHigh).mpr I.open_) (K.probs x) P.candidate W.midpoint
      refine ih ?_ ⟨p1, p2, ?_, (less_iff p1 p2).mp narrower⟩ R' fun small s hs => all small s (.again tg (sc small) h W.midpoint narrower hs)
      · have := p1.le; omega
      · unfold narrowed; split
        · exact (weight_weigh floats px _).2.1
        · exact (weight_weigh floats ((only _).mp W.midpoint ▸ pm) _).2.1
    -- the token is picked
    have picked : ∀ g s C', Aim (rnd ℓ c t) q g → Picked ℓ c t low high q g s C' →
        Wins program c (End ℓ c (Does ℓ c 0 (0, 0x3F800000, 0x3F800000)))
          (lap ℓ * (k + 1) + 10 + 1 + (1494 - 1478) + 354 + 138 * chunks ℓ + 1 + (986 - 970)) C' := fun g s C' tg P =>
      pick K O P (fun e small => all small _ (.nothing tg (e ▸ P.passed small))) fun C1 x e P' => judge g x C1 tg (fun small => e ▸ P.passed small) P'
    refine (draw K R I (n := lap ℓ * (k + 1) + 10 + 1 + (1494 - 1478) + 354 + 138 * chunks ℓ + 1 + (986 - 970) + 651 * chunks ℓ) fun C1 g _ tg h => ?_).mono ?_
    · rcases h with h | h
      · exact scans K I h fun C2 s P => picked g s C2 tg P
      · exact (picked g none C1 tg h).mono (by omega)
    · rw [Nat.mul_succ (lap ℓ) (k + 1)]; unfold lap; omega

/-- **Every launch the contract admits is won**, and each output does what `Does` says. -/
theorem won {ℓ : KLaunch} (hc : Contract ℓ program) : Won ℓ fun c => Does ℓ c 0 (0, 0x3F800000, 0x3F800000) :=
  ⟨lap ℓ * (0x7F800000 + 1) + (185 - 0), fun c => by
    have K := known_of hc c
    exact prologue K fun C' R => rounds K (outlets_of hc c) _ (by omega) ⟨.zero, .inr (by omega), .inr (by omega), by omega⟩ R fun _ _ h => h⟩

/-- What each output does is the target's sampling. -/
theorem Does.sampled {ℓ : KLaunch} {c : Fin ℓ.nctas} (K : Known ℓ c) (small : voc ℓ < 2 ^ 31) {s : Option Nat} (h : Does ℓ c 0 (0, 0x3F800000, 0x3F800000) s) :
    Sampled (prb ℓ c) (voc ℓ) (topK ℓ program c) (topP ℓ program c) (rnd ℓ c) 0 (0, 0x3F800000, 0x3F800000) s :=
  Drawn'.sampled small K.probs (weights K.probs (by unfold chunks; omega) (by unfold chunks; omega)) h .zero (.inr (by dsimp only; omega)) (by dsimp only; omega)

end Lachesis.Samp

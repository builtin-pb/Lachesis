import Proofs.Snapshot.Shared.Project.Predict

/-! # After an agreed frontier, every subsequent meeting has passed its checks -/
namespace Lachesis.Project

open Warp Flow

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {a p m c i j : Nat}

theorem Frontier.following (f : Frontier x a p m c)
    (all : x.Prior m j) (active : a < rs.length)
    (after : a ≤ i) (live : i ≤ rs.length) (bound : i ≤ j) :
    (x.st i).fault = false ∧ m ≤ (x.st i).meets := by
  induction i,after using Nat.le_induction with
  | base =>
    have start := (f.active active).2
    exact ⟨start.clean,start.word.ge⟩
  | succ i ge ih =>
    obtain ⟨clean,lo⟩ := ih (by omega) (by omega)
    have post := all (show i < j from bound) lo
    have mono := Trace.counts (x := x) (Nat.le_succ i) live
    simp only [Trace.issuedCount,clean,post,Bool.toNat_false,Nat.add_zero] at mono
    exact ⟨post,lo.trans mono⟩

theorem Frontier.cleared (f : Frontier x a p m c)
    (all : x.Prior m rs.length) (live : i ≤ rs.length)
    (after : p < (x.st i).pc) :
    (x.st i).fault = false ∧ (i < rs.length → (x.st (i+1)).fault = false) := by
  have lt := f.passed live after
  have before := f.following all (lt.trans_le live) lt.le live live
  exact ⟨before.1, fun h => all h before.2⟩

end Lachesis.Project

namespace Lachesis.Project.Trace
open Front Warp Flow

variable {ℓ : KLaunch} {d : KDecoded} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {m n p c i : Nat} {word : List Nat} {A : Nat → Offer → Prop}

/-- No lane fails from a common frontier through its record `n`, when every lane of the warp follows the word. A later
offer can only have a higher ordinal, even if it is the lane's first failure. -/
theorem agreeThrough {X : ∀ t, Trace ((ℓ.prog d).env t) (runs t)} (met : (ℓ.prog d).Met runs)
    (score : ∀ y : Fin ℓ.nctas × Fin ℓ.nthreads, y.1.val = t.1.val → y.2.val/32 = t.2.val/32 →
      ∃ a b, Frontier (X y) a p m c ∧ (y = t → n ≤ b) ∧ (X y).Score a b word ∧ (X y).Timed a word A)
    (live : i ≤ (runs t).length) (past : p < ((X t).st i).pc) (pos : i ≤ n) :
    ((X t).st i).fault = false ∧ (i < n → i < (runs t).length → ((X t).st (i+1)).fault = false) := by
  obtain ⟨a,b,f,last,s,play⟩ := score t rfl rfl
  have prior : (X t).Prior m (min (runs t).length b) := by
    refine s.noFault f play ?_ (min_le_right ..) (min_le_left ..)
    intro j l low need
    refine alignedAt (required := fun n => n < word.length) (m := m) (X := X) (A := A)
      (fun le lt => le.trans_lt lt) met ?_ rfl rfl l low need
    intro y hy wy
    obtain ⟨_,_,f,_,s,play⟩ := score y hy wy
    exact s.predicts f (fun _ _ hit => hit) play
  have passed := f.passed live past
  have state := f.following prior (passed.trans_le live) passed.le live (le_min live (pos.trans (last rfl)))
  exact ⟨state.1,fun lt h => prior (lt_min h (lt.trans_le (last rfl))) state.2⟩

end Lachesis.Project.Trace

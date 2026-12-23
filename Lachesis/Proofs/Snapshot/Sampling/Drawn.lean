import Proofs.Snapshot.Sampling.Trees.Running
import Proofs.Snapshot.Sampling.Narrow

/-!
# What the kernel does, in full

`Drawn'` is the target's `Sampled` with what that leaves open: how each scan went (`Passed`), and that every weight is one function of the
threshold. `Drawn'.sampled` forgets it. It is a relation of its own so that the target's stays as short as its reader needs.
-/
namespace Lachesis.Samp
open Targets.FiTopkToppSampling Lachesis.Float

variable (P : Nat → Nat) (n k : Nat)

/-- **The weights the kernel decides by**: one function of the threshold, near the exact weight, no greater for a greater threshold. -/
structure Weights (wt : Nat → Nat) : Prop where
  near : ∀ x, Pos x → ∃ m, n ≤ 4096 * m ∧ 4096 * m < n + 4096 ∧ Weigh (row P n) x (Finset.range (4096 * m)) (wt x)
  mono : ∀ x y, Pos x → Pos y → x ≤ y → wt y ≤ wt x

/-- **What the kernel does from round `t` on** (`Sampled`, with its weights and scans in full). -/
inductive Drawn' (wt : Nat → Nat) (p : Nat) (rand : Nat → Nat) : Nat → Nat × Nat × Nat → Option Nat → Prop
  | nothing {t low high q u} : Aim (rand t) q u → Passed P n low u none → Drawn' wt p rand t (low, high, q) none
  | kept {t low high q u s} : Aim (rand t) q u → Passed P n low u (some s) → Kept P n k p (P s) (wt (P s)) →
      Drawn' wt p rand t (low, high, q) (some s)
  | last {t low high q u s mid} : Aim (rand t) q u → Passed P n low u (some s) → ¬Kept P n k p (P s) (wt (P s)) →
      Midpoint (P s) high mid →
      ¬Less (narrowed P n k p (P s) high (wt (P s)) mid (wt mid)).1 (narrowed P n k p (P s) high (wt (P s)) mid (wt mid)).2.1 →
      Drawn' wt p rand t (low, high, q) (some s)
  | again {t low high q u s mid r} : Aim (rand t) q u → Passed P n low u (some s) → ¬Kept P n k p (P s) (wt (P s)) →
      Midpoint (P s) high mid →
      Less (narrowed P n k p (P s) high (wt (P s)) mid (wt mid)).1 (narrowed P n k p (P s) high (wt (P s)) mid (wt mid)).2.1 →
      Drawn' wt p rand (t + 1) (narrowed P n k p (P s) high (wt (P s)) mid (wt mid)) r → Drawn' wt p rand t (low, high, q) r

variable {P n k}

/-- **The code's weight is such a function.** -/
theorem weights (floats : ∀ j, P j < 2 ^ 32) {m : Nat} (h : n ≤ 4096 * m) (h' : 4096 * m < n + 4096) : Weights P n fun x => weight (row P n) x m := by
  have f : ∀ j, row P n j < 2 ^ 32 := row_lt fun j _ => floats j
  exact ⟨fun x hx => ⟨m, h, h', weight_weigh f hx m⟩, fun x y hx hy le => weight_mono f hx hy le m⟩

theorem Weights.is {wt : Nat → Nat} (W : Weights P n wt) {x : Nat} (hx : Pos x) : Weight P n x (wt x) ∧ Pos (wt x) := by
  obtain ⟨m, h, -, w⟩ := W.near x hx
  exact ⟨weight_row hx h w, w.2.1⟩

/-- **It is the target's sampling.** -/
theorem Drawn'.sampled {wt rand : Nat → Nat} {p t : Nat} {r : Nat × Nat × Nat} {s : Option Nat} (small : n < 2 ^ 31) (floats : ∀ j, P j < 2 ^ 32)
    (W : Weights P n wt) (h : Drawn' P n k wt p rand t r s) (low : Pos r.1) (high : Pos r.2.1) (lt : r.1 < r.2.1) : Sampled P n k p rand t r s := by
  induction h with
  | nothing tg ps => exact .nothing tg.target (ps.scanned floats low small).1
  | kept tg ps kp =>
    obtain ⟨sc, c⟩ := ps.scanned floats low small
    exact .kept tg.target sc (W.is (less_pos low (floats _) (c _ rfl).2).1).1 kp
  | last tg ps nk mid nl =>
    obtain ⟨sc, c⟩ := ps.scanned floats low small
    obtain ⟨px, gt⟩ := less_pos low (floats _) (c _ rfl).2
    exact .last tg.target sc (W.is px).1 nk mid (W.is (midpoint_pos px high (by omega) (by omega) mid)).1 nl
  | again tg ps nk mid nl _ ih =>
    obtain ⟨sc, c⟩ := ps.scanned floats low small
    obtain ⟨px, gt⟩ := less_pos low (floats _) (c _ rfl).2
    obtain ⟨p1, p2, -⟩ := narrowed_above (n := n) (k := k) (p := p) (m := wt _) (m' := wt _) low high ((less_iff low high).mpr lt) (floats _) (c _ rfl).2 mid
    exact .again tg.target sc (W.is px).1 nk mid (W.is (midpoint_pos px high (by omega) (by omega) mid)).1 nl (ih p1 p2 ((less_iff p1 p2).mp nl))

end Lachesis.Samp

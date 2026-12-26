import Kernels.TopkMask.RadixCount

/-! # The three blocks select the same threshold

Induction on the byte index d supplies the shared prefix needed when
summing the three histograms. The scan arrays may be different objects
in each block. No agreement about digit winners is assumed. -/

namespace Lachesis.TopkMask.Radix
open Front

/-- The prefix and rank are indexed by digit and block, as is the array
of scan stages s. The load of a global bin needs to be identified only
when all blocks have started from the same valid prefix. -/
theorem search {g : Launched} {state j n : Nat} {x : Nat → Nat}
    (call : Call state j g) (hx : ∀ i < vocab g.ℓ, x i < 2^32)
    (hn : 1 ≤ n ∧ n ≤ vocab g.ℓ)
    (p m : Nat → Nat → Nat) (s : Nat → Nat → Nat → Nat → Nat)
    (initial : ∀ c < 3, p 0 c = 0 ∧ m 0 c = n)
    (bins : ∀ d < 4, ∀ v k, Prefix (vocab g.ℓ) x n d v k →
      (∀ c < 3, p d c = v ∧ m d c = k) →
      ∀ c < 3, ∀ t < 256, s d c 0 t = window (vocab g.ℓ) x d v t 1)
    (scans : ∀ d < 4, ∀ c < 3, Scan (s d c))
    (update : ∀ d < 4, ∀ c < 3, ∀ t, store (s d c) (m d c) t →
      (∀ u, store (s d c) (m d c) u → u = t) →
      p (d+1) c = AluOp.apply (.or 32)
        [AluOp.apply (.shl 32) [t, 24-8*d], p d c] ∧
      m (d+1) c = AluOp.apply (.sub 32) [m d c, right (s d c) t]) :
    (∀ d < 4, ∀ c < 3, ∃! t, store (s d c) (m d c) t) ∧
    ∃ v, Kth (vocab g.ℓ) x n v ∧ ∀ c < 3,
      AluOp.apply (.xor 32) [AluOp.apply .selp
        [2^32 - 1, 2^31, AluOp.apply (.setp .gt 32 true) [p 4 c, 2^32 - 1]], p 4 c] = v := by
  have inv (d : Nat) (hd : d ≤ 4) (c : Nat) (hc : c < 3) :
      Prefix (vocab g.ℓ) x n d (p d c) (m d c) := by
    induction d generalizing c with
    | zero =>
      rw [(initial c hc).1, (initial c hc).2]
      exact Prefix.init hn.1 hn.2
    | succ d ih =>
      have all := ih (by omega)
      have prev := all c hc
      have start := bins d hd _ _ prev (fun b hb => (all b hb).unique prev) c hc
      obtain ⟨⟨t, win, only⟩, advance⟩ := prev.pass call hd (s d c) start (scans d hd c hc)
      obtain ⟨hp, hm⟩ := update d hd c hc t win only
      rw [hp, hm]
      exact advance t win
  constructor
  · intro d hd c hc
    have all := inv d hd.le
    have prev := all c hc
    have start := bins d hd _ _ prev (fun b hb => (all b hb).unique prev) c hc
    exact (prev.pass call hd (s d c) start (scans d hd c hc)).1
  · have first := inv 4 le_rfl 0 (by decide)
    refine ⟨_, first.kth hx, fun c hc => ?_⟩
    rw [((inv 4 le_rfl c hc).unique first).1]
    have last : p 4 0 + 1 ≤ 2^32 := first.limit
    exact invert_key (by omega)

end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.search

import Kernels.GatedDelta.Links

/-! # Which write a read sees

`clock` orders the uses of a buffer: by the chunk, and within it by the turns of the two sides. `Flow` says that a read
sees the last write before it by the clock. -/

namespace Lachesis.GatedDelta
open Front Flow Exec

/-! ## Which write a read sees -/

/-- The place of a use of the buffer `z` among the uses of its stage for one chunk: of the roles that hand it over, and
of the lines `pos` of their scripts. Who fills a buffer comes before who reads it; the products, solutions, mixed and rest go to and fro. -/
def rank (z : Zone) (r : Role) (pos : Nat) : Nat := match z, r with
  | .kk, .first => if pos < 24 then pos else 200 + pos
  | .kk, _ => if pos < 1800 then 100 else 300
  | .solved, .second => if pos < 24 then pos else 200 + pos
  | .solved, _ => if pos < 3000 then 100 else 300
  | .mixed, .second => if pos < 24 then pos else 200 + pos
  | .mixed, _ => if pos < 3200 then 100 else if pos < 3400 then pos - 3128 else 300
  | .rest, .second => if pos < 40 then 100 else 300
  | .rest, _ => if pos < 3200 then pos - 3149 else pos - 3272
  | .state, .state | .rounded, .state | .decayed, .state | .output, .state => pos
  | .inverse, .inverse | .weights, .inverse => pos
  | .key, .loader | .query, .loader | .value, .loader => pos
  | .gate, .output | .prod, .output | .beta, .output => pos
  | _, _ => 5000 + pos

/-- When a use by a line of the role `r` stands, the chunks counting from `n`. -/
def clock (r : Role) (n pos : Nat) (u : Use) : Nat := 10000 * (n + u.j) + rank u.zone r pos

variable {k : KLaunch} {d : KDecoded} {H : History k d}

/-- An access that a cue names, not the allocator's, with its time. -/
structure Scene.Timed (σ : Scene H) (e : H.E) (l : Loc) (T : Nat) : Prop where
  use : ∃ t i n c u, σ.Uses e l t i n c u ∧ u.alloc = false ∧ T = clock (role (wp t)) n c.pos u

/-- **A read sees the last write before it**: the write `x` of the byte `l` before the read `e`, if no other falls between. -/
def Scene.Flow (σ : Scene H) : Prop :=
  ∀ {e x : H.E} {l : Loc} {T S : Nat}, σ.Timed e l T → H.X.Reads e → σ.Timed x l S → H.X.Writes x → S < T →
    (∀ {y : H.E} {R : Nat}, σ.Timed y l R → H.X.Writes y → R < T → R ≤ S) → H.X.rf x l e

end Lachesis.GatedDelta

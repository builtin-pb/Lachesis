import Proofs.Kit.Commit

/-!
# A read of one version of a byte

There can be any number of reads per write. Version numbers are
local to a byte. The only required comparisons are write-to-write
for earlier versions and read-to-write for later versions.
-/
namespace Lachesis.Protocol

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {l : I.Loc} {w r : E} {n : Nat}

theorem read_version (ad : G.Admitted) (version : Nat → E → Prop)
    (cover : ∀ {x}, G.Writes x → ¬G.IsInit x → G.In x l → ∃ m, version m x)
    (rd : G.Reads r) (real : ¬G.IsInit r) (nc : ¬G.IsNc r) (atR : G.In r l)
    (wr : G.Writes w) (actual : ¬G.IsInit w) (atW : G.In w l) (ne : w ≠ r)
    (ready : G.Cause w r)
    (same : ∀ {x}, version n x → x = w)
    (old : ∀ {x m}, version m x → m < n → x ≠ w → G.Cause x w)
    (later : ∀ {x m}, version m x → n < m → G.Cause r x) : G.rf w l r := by
  refine Exec.rf_between ad rd atR real nc wr atW actual ne ready ?_
  intro y hy atY init diff
  obtain ⟨m,v⟩ := cover hy init atY
  rcases Nat.lt_trichotomy m n with lt|rfl|gt
  · exact .inl (old v lt diff)
  · exact (diff (same v)).elim
  exact .inr (later v gt)

end Lachesis.Protocol

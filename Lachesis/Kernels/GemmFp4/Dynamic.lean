import Proofs.Kit.Launch

/-!
# A dynamic array occupying one CTA's shared window

The address may denote the caller's local bytes or those same bytes
as seen by a cluster peer. Keep the CTA in each byte, so overlapping
accesses identify their destination as well as the array offset.
-/
namespace Lachesis.GemmFp4
open Front

structure Dynamic (d : KDecoded) (name : String) (base align : Nat) : Prop where
  ext : d.ext = some name
  shared : d.V.vars.filter (·.space == .shared) = [⟨name,.shared,base,0,align,[]⟩]

namespace Dynamic

def bytes (name : String) (v off n : Nat) : List Loc :=
  (List.range n).map fun j => .byte name (some (v,none)) (off+j)

inductive Route (ℓ : KLaunch) (u : Nat) : Win → Nat → Nat → Prop
  | here : Route ℓ u (.sp .shared) (ℓ.clusters.rank u) u
  | there (r : Nat) (ok : r < PTX.vol ℓ.cluster) : Route ℓ u .cluster r (ℓ.clusters.cta u r)

variable {ℓ : KLaunch} {d : KDecoded} {name : String}
  {u v t r k base align off n : Nat} {sp : Win}

private theorem lookup (h : Dynamic d name base align) (route : Route ℓ u sp r v)
    (fits : base + off < PTX.ctaSharedWindow) (al : align % k = 0) (ho : off % k = 0) :
    (ℓ.env d u t).locate sp k (r*PTX.ctaSharedWindow + base + off) =
      if off < ℓ.dyn then some (.byte name (some (v,none)) off) else none := by
  have div : (r*PTX.ctaSharedWindow + base + off) / PTX.ctaSharedWindow = r := by
    unfold PTX.ctaSharedWindow at *; omega
  have rem : (r*PTX.ctaSharedWindow + base + off) % PTX.ctaSharedWindow = base + off := by
    unfold PTX.ctaSharedWindow at *; omega
  change ℓ.locate d u t sp k _ = _
  cases route <;> simp only [KLaunch.locate,Vars.locateIn, *, ite_true] <;>
    rw [Vars.locate,KDecoded.vars_shared,h.shared,h.ext] <;>
    by_cases hi : off < ℓ.dyn <;> simp [al,ho,hi]

theorem locate (h : Dynamic d name base align) (route : Route ℓ u sp r v)
    (hi : off < ℓ.dyn) (fits : base + off < PTX.ctaSharedWindow)
    (al : align % k = 0) (ho : off % k = 0) :
    (ℓ.env d u t).locate sp k (r*PTX.ctaSharedWindow + base + off) =
      some (.byte name (some (v,none)) off) := by
  rw [h.lookup route fits al ho,ite_eq_left hi]

theorem region (h : Dynamic d name base align) (route : Route ℓ u sp r v)
    (pos : 0 < n) (hi : off + n ≤ ℓ.dyn) (fits : base + off + n ≤ PTX.ctaSharedWindow)
    (al : align % k = 0) (ho : off % k = 0) :
    (ℓ.env d u t).bytes sp k n (r*PTX.ctaSharedWindow + base + off) =
      some (bytes name v off n) := by
  rw [Env.bytes,h.locate route (by omega) (by omega) al ho]
  apply mapM_some
  intro j hj
  have := List.mem_range.mp hj
  rw [Nat.add_assoc _ off j]
  exact h.locate route (by omega) (by omega) (Nat.mod_one _) (Nat.mod_one _)

#print axioms region
end Dynamic
end Lachesis.GemmFp4

import Kernels.Adam.Code

/-!
# One thread per element

Within each of the four views, divide the element number by the chunk
size to recover the chunk. The remainder modulo 512 then identifies
the thread of that CTA. The host never assigns a chunk twice.
-/

namespace Lachesis.Adam

open Front

variable {ℓ : KLaunch} {d : KDecoded} {t u : Fin ℓ.nctas × Fin ℓ.nthreads}
  {b : Fin ℓ.nctas} {l : Loc}

theorem Setup.cta (hc : Setup ℓ d) (b : Fin ℓ.nctas) : b.val < ℓ.grid.1 := by
  have h := b.isLt
  simpa [KLaunch.nctas, PTX.vol, hc.grid.1] using h

theorem Setup.tid (hc : Setup ℓ d) (x : Fin ℓ.nthreads) : x.val < 512 := by
  have h := x.isLt
  simpa [KLaunch.nthreads, hc.block] using h

theorem Setup.used (hc : Setup ℓ d) (b : Fin ℓ.nctas) : Used ℓ (slot ℓ b) :=
  ⟨b, hc.cta b, rfl⟩

theorem Setup.bounds (hc : Setup ℓ d) (b : Fin ℓ.nctas) :
    first ℓ b < numel ℓ (slot ℓ b) ∧ numel ℓ (slot ℓ b) < 2^31 - 1 ∧
    0 < count ℓ b ∧ count ℓ b ≤ ℓ.arg 0 ∧ first ℓ b + count ℓ b ≤ numel ℓ (slot ℓ b) := by
  have := (hc.work _ (hc.cta b)).2
  have := hc.small _ (hc.used b)
  have := hc.chunkSize
  unfold count
  omega

/-- The address of each byte this thread may touch in a tensor. The
gradient may also be treated as private, even though it is never stored. -/
def Own (ℓ : KLaunch) (t : Fin ℓ.nctas × Fin ℓ.nthreads) (l : Loc) : Prop :=
  ∃ j < 4, ∃ k < count ℓ t.1, k % 512 = t.2.val ∧ ∃ a < 4,
    ℓ.allocLoc 1 (ptr ℓ (slot ℓ t.1) j + 4 * (first ℓ t.1 + k) + a) = some l

theorem Own.init (hc : Setup ℓ d) (h : Own ℓ t l) : ℓ.init d l ≠ .leftover := by
  obtain ⟨j,hj,k,hk,_,a,ha,hl⟩ := h
  have := hc.bounds t.1
  exact (hc.tensors _ (hc.used t.1) _ hj).2.init hc.admits (by omega) hl

theorem Own.not_param (h : Own ℓ t l) : ¬d.ParamByte l := by
  obtain ⟨_,_,_,_,_,_,_,hl⟩ := h
  obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap hl
  rintro ⟨_,_,_,_,h⟩
  contradiction

theorem Own.unique (hc : Setup ℓ d) (h : Own ℓ t l) (h' : Own ℓ u l) : t = u := by
  obtain ⟨j,hj,k,hk,ht,a,ha,hl⟩ := h
  obtain ⟨j',hj',k',hk',hu,a',ha',hl'⟩ := h'
  have he := KLaunch.allocLoc_inj hl hl'
  have bt := hc.bounds t.1
  have bu := hc.bounds u.1
  have views : (slot ℓ t.1, j) = (slot ℓ u.1, j') := by
    by_contra diff
    rcases hc.disjoint _ (hc.used t.1) _ hj _ (hc.used u.1) _ hj' diff with h | h <;> omega
  obtain ⟨hs,rfl⟩ := Prod.mk.inj views
  rw [hs] at he
  have hi : first ℓ t.1 + k = first ℓ u.1 + k' := by omega
  obtain ⟨hchunk,hk'⟩ := divmod_eq (hk.trans_le bt.2.2.2.1) (hk'.trans_le bu.2.2.2.1) hi
  exact Prod.ext (Fin.ext (hc.unique _ (hc.cta t.1) _ (hc.cta u.1) hs hchunk))
    (Fin.ext (by rw [← ht, ← hu, hk']))

end Lachesis.Adam

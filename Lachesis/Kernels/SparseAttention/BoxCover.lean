import Kernels.SparseAttention.BoxRows

/-! # The last writer of a main key or value byte

Each warp fills a disjoint group. Skips leave every byte of that group
untouched. At each read there has been a fill at that stage, even if this
issuer skipped several times in succession.
-/

namespace Lachesis.SparseAttention.Box
open Front

variable {k : KLaunch} {r t s u g i j e y : Nat}

theorem indices_nodup (m n : Nat) : (indices m n).Nodup := by
  unfold indices
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => ?_, List.nodup_range.imp fun {a b} hab => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun e _ => List.nodup_range.map fun a b h => by simpa using h,
      List.nodup_range.imp fun {a b} hab => ?_⟩
    intro x h₁ h₂
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨_, -, h⟩ := List.mem_map.mp h₂
    exact hab (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  · intro x h₁ h₂
    obtain ⟨_, -, h₁⟩ := List.mem_flatMap.mp h₁
    obtain ⟨_, -, h₂⟩ := List.mem_flatMap.mp h₂
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨_, -, h⟩ := List.mem_map.mp h₂
    exact hab (Prod.mk.inj h).1.symm

theorem last_fill (k : KLaunch) (r t j : Nat) :
    let p := resident k r t j
    p ≤ t ∧ p%3 = t%3 ∧ skipped k r p (j/4%4) = false ∧
    ∀ q, p < q → q ≤ t → q%3 = t%3 → skipped k r q (j/4%4) = true := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    dsimp only
    cases hs : skipped k r t (j/4%4) with
    | false =>
      rw [resident_current hs]
      exact ⟨le_rfl,rfl,hs,fun q h h' _ => False.elim (by omega)⟩
    | true =>
      obtain ⟨ht,he⟩ := resident_old hs
      rw [he]
      obtain ⟨hl,hp,hf,hq⟩ := ih (t-3) (by omega)
      refine ⟨by omega,by omega,hf,fun q h₁ h₂ h₃ => ?_⟩
      by_cases h : q = t
      · exact h.symm ▸ hs
      exact hq q h₁ (by omega) (by omega)

theorem landed_eq {s' : Nat} {q : Nat × Nat × Nat}
    (hs : s < 3) (hu : u < 4) (hg : g < 4) (hi : i < 8) (hq : q ∈ indices 4 64)
    (hs' : s' < 3) (hj : j < 64) (he : e < 512) (hy : y < 2) :
    landed s u g i q = Layout.kv s' j e y ↔
      s = s' ∧ u = j/4%4 ∧ g = j/16 ∧ i = e/64 ∧ q = (j%4,e%64,y) := by
  obtain ⟨hv,hf,hz⟩ := mem_indices.mp hq
  constructor
  · intro h
    obtain ⟨hj',hu',hg',hv'⟩ := owns hu hg hv
    obtain ⟨rfl,rfl,rfl,eq⟩ := Layout.kv_inj hs hj' (by omega : 64*i+q.2.1 < 576)
      hz hs' hj (by omega) hy h
    exact ⟨eq he,hu'.symm,hg'.symm,by omega,
      Prod.ext hv'.symm (Prod.ext (by dsimp; omega) rfl)⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    dsimp only [landed]
    rw [(position hj).2.2.2, Nat.div_add_mod]

/-- A slot can be live or zero-filled. In both cases the same byte
position and issuer are responsible for it. -/
theorem gather_at (k : KLaunch) (r t s : Nat) (hj : j < 64) (he : e < 512) (hy : y < 2) :
    let u := j/4%4
    let g := j/16
    let i := e/64
    let q := (j%4,e%64,y)
    let a := slot k r (64*t+j)
    u < 4 ∧ g < 4 ∧ i < 8 ∧ q ∈ indices 4 64 ∧
    landed s u g i q = Layout.kv s j e y ∧
    live k r t u g q = decide (a < pool k) ∧
    fetched k r t u g i q = Arr.kv.addr k + 2*(576*a+e)+y := by
  obtain ⟨hu,hg,hv,hp⟩ := position hj
  refine ⟨hu,hg,by omega,mem_indices.mpr ⟨hv,Nat.mod_lt _ (by decide),hy⟩,?_⟩
  have a : 64*t + first (j/4%4) (j/16) + j%4 = 64*t+j := by omega
  refine ⟨?_,congrArg (fun x => decide (slot k r x < pool k)) a,?_⟩
  · dsimp only [landed]
    rw [hp,Nat.div_add_mod]
  · dsimp only [fetched,source]
    rw [a,Nat.div_add_mod]

theorem seat_eq {s' u' g' i' : Nat} (hg : g < 4) (hi : i < 8)
    (hg' : g' < 4) (hi' : i' < 8)
    (ht : target s i = target s' i') (hz : seat u g i = seat u' g' i') :
    s = s' ∧ u = u' ∧ g = g' ∧ i = i' := by
  unfold target at ht
  unfold seat at hz
  omega

end Lachesis.SparseAttention.Box

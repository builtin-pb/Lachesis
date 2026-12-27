import Kernels.SparseAttention.Box

/-! # The global side of an arbitrary TMA store

Clipping in the map excludes any out-of-bounds coordinate. This
argument uses neither the intended coordinates nor the shared data. -/

namespace Lachesis.SparseAttention.Outward
open Front

variable {k : KLaunch} {d : KDecoded}

private theorem bounds (axes : List Axis) (cs : List Int) (q : List Nat) :
    let xs := ((cs.zip axes).zip q).map fun ((c, a), j) => (c + (j * a.step : Nat), a)
    (xs.all fun (x, a) => 0 ≤ x ∧ x < a.size) = true →
      (xs.map fun (x, a) => x.toNat * a.stride).sum ≤
      (axes.map fun a => (a.size-1)*a.stride).sum := by
  induction axes generalizing cs q with
  | nil => simp
  | cons a axes ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      cases q with
      | nil => simp
      | cons j q =>
        simp only [List.zip_cons_cons,List.map_cons,List.all_cons,Bool.and_eq_true,
          decide_eq_true_iff,List.sum_cons]
        intro h
        exact Nat.add_le_add (Nat.mul_le_mul_right a.stride (by have := h.1; omega))
          (ih cs q h.2)

private theorem clipped {m : Tmap} {a : Axis} {sh x n : Nat} {cs : List Int}
    {ps : List (Option Nat × Nat)} (head : m.axes.head? = some a)
    (limit : (m.axes.map (fun a => (a.size-1)*a.stride)).sum + a.stride ≤ n)
    (hp : m.bytes cs sh = some ps) (hx : x ∈ ps.filterMap (·.1)) :
    m.base ≤ x ∧ x < m.base+n := by
  simp only [Tmap.bytes,head,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at hp
  obtain ⟨_,_,hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨_,_,hp⟩ := Option.bind_eq_some_iff.mp hp
  cases hp
  obtain ⟨p,hp,hx⟩ := List.mem_filterMap.mp hx
  obtain ⟨⟨q,_⟩,_,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
  rw [List.mem_range] at hb
  dsimp only at hx
  split at hx
  · rename_i ok
    have h := bounds m.axes (cs.modifyHead (· / (m.pack : Int))) q ok
    dsimp only at h
    rw [Option.map_some,Option.some.injEq] at hx
    omega
  · contradiction

theorem output_tile (H : Setup k d) {sh x : Nat} {cs : List Int} {ps : List (Option Nat × Nat)}
    (hp : (Box.entry k 2).2.bytes cs sh = some ps) (hx : x ∈ ps.filterMap (·.1)) :
    Arr.out.addr k ≤ x ∧ x < Arr.out.addr k + Arr.out.size k := by
  refine clipped (a := ⟨512,2,64,1⟩) (n := Arr.out.size k) rfl ?_ hp hx
  have := H.host.grid.1
  change 511*2 + (63*1024 + ((rows k - 1) * 65536 + 0)) + 2 ≤ rows k * 65536
  omega

end Lachesis.SparseAttention.Outward

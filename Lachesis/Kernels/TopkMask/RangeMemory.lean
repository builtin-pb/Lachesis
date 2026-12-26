import Kernels.TopkMask.RangeBase
import Mathlib.Tactic.IntervalCases

/-! # The mask's global memory accesses -/

namespace Lachesis.TopkMask
open Front

variable {S : Launches} {κ : Fin S.launches.length} {ds : List KDecoded} {state : Nat}

section
variable (ha : S.Admits ds) {i p n o : Nat}
  (hs : S.launches[κ].ℓ.allocs[i]?.map (fun a => (a.base, a.size)) = some (p, n))
include ha hs

theorem global_below : p + n < 2 ^ 64 := by
  obtain ⟨A, hA, e⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact (ha.2.1 _ (List.getElem_mem κ.isLt)).2.1.below _ (List.mem_of_getElem? hA)

theorem global_byte (t : Fin S.launches[κ].ℓ.nctas × Fin S.launches[κ].ℓ.nthreads) {al : Nat} (hp : 0 < al) (hb : o + al ≤ n)
    (hal : (p + o) % al = 0) :
    (S.prog.env ⟨κ, t⟩).locate (.sp .global) al (p + o) = some (some κ.val, .heap i o) := by
  obtain ⟨A, hA, e⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨_, hl, hv, _⟩ := ha.2.1 _ (List.getElem_mem κ.isLt)
  have no : ∀ c d al x, S.launches[κ].d.V.locate c d .global al x = none := by
    intro c d al x
    have h0 : S.launches[κ].d.V.vars.filter (·.space == .global) = [] := by
      exact List.filter_eq_nil_iff.mpr fun v hm => by simpa using hv v hm
    rw [Vars.locate, h0]
    rfl
  have loc := allocLoc_eq S.launches[κ].ℓ hA (n := A.base + o) (by omega) (by omega) hal hp
    (fun b B hB hbi => hl.apart b _ B _ hB hA hbi)
  simp only [launch_locate, KLaunch.locate, Vars.locateIn, S.launches[κ].d.vars_locate S.launches[κ].ℓ.dyn
    (sp := .global) (by decide), no, loc, Nat.add_sub_cancel_left, Option.map_some]

theorem global_elems (t : Fin S.launches[κ].ℓ.nctas × Fin S.launches[κ].ℓ.nthreads) {m : Nat} (hm : 0 < 4 * m)
    (hb : o + 4 * m ≤ n) (hal : (p + o) % (4 * m) = 0) :
    (S.prog.env ⟨κ, t⟩).elems (.sp .global) 4 m (p + o) =
      some ((List.range m).map fun e =>
        (List.range 4).map fun b => (some κ.val, .heap i (o + e * 4 + b))) := by
  simp only [Nat.add_assoc]
  refine elements (f := fun b => (some κ.val, Loc.heap i (o + b))) ?_ ?_
  · exact global_byte ha hs t hm hb hal
  · intro j hj
    rw [Nat.add_assoc]
    exact global_byte ha hs t (o := o + j) Nat.one_pos (by omega) (Nat.mod_one _)

theorem global_word (t : Fin S.launches[κ].ℓ.nctas × Fin S.launches[κ].ℓ.nthreads) (hb : o + 4 ≤ n) (hal : (p + o) % 4 = 0) :
    (S.prog.env ⟨κ, t⟩).bytes (.sp .global) 4 4 (p + o) =
      some ((List.range 4).map fun b => (some κ.val, .heap i (o + b))) := by
  have := global_elems ha hs t (m := 1) (by decide) hb hal
  rw [Env.elems_one] at this
  obtain ⟨ls, hls, e⟩ := Option.map_eq_some_iff.mp this
  rw [hls]; congr 1
  simpa using e

end

namespace Call
section
variable (h : Call state κ.val S.launches[κ]) (ha : S.Admits ds) (t : Fin S.launches[κ].ℓ.nctas × Fin S.launches[κ].ℓ.nthreads)
include h ha

/-- K113. The per-row limit has an aligned address and its four own bytes. -/
theorem limit_bytes {r : Nat} (hr : r < rows S.launches[κ].ℓ) :
    S.launches[κ].ℓ.arg 2 + 4 * r + 4 < 2 ^ 64 ∧
    (S.prog.env ⟨κ, t⟩).bytes (.sp .global) 4 4 (S.launches[κ].ℓ.arg 2 + 4 * r) =
      some ((List.range 4).map fun b => (some κ.val, .heap 1 (4 * r + b))) := by
  have := global_below ha h.slots.2.1
  have hal := h.aligned.2.2.1
  exact ⟨by omega, global_word ha h.slots.2.1 t (by omega) (by omega)⟩

/-- Every group has its own record. This covers the counters as well as the bins. -/
theorem state_bytes {a o : Nat} (ha' : a < groups S.launches[κ].ℓ) (ho : o + 4 ≤ 3104) (hal : o % 4 = 0) :
    state + 3104 * a + o + 4 < 2 ^ 64 ∧
    (S.prog.env ⟨κ, t⟩).bytes (.sp .global) 4 4 (state + 3104 * a + o) =
      some ((List.range 4).map fun b => (some κ.val, .heap 0 (3104 * a + o + b))) := by
  have hb := h.state_bounds ha' (u := o + 3) (by omega)
  have := global_below ha h.slots.1
  have h1 := h.aligned.1
  rw [Nat.add_assoc state (3104 * a) o]
  exact ⟨by omega, global_word ha h.slots.1 t (by omega) (by omega)⟩

/-- The two tensors use identical vector offsets but different allocations. -/
theorem vector_elems {r c u n : Nat} (hr : r < rows S.launches[κ].ℓ) (hc : c < 3)
    (hu : u < 1024) (hn : n < visits 4 (span S.launches[κ].ℓ c) u) :
    let o := 4 * (r * vocab S.launches[κ].ℓ + c * chunk S.launches[κ].ℓ + cursor 4 u n)
    ∀ a < 2, S.launches[κ].ℓ.arg a + o + 16 < 2 ^ 64 ∧
      (S.prog.env ⟨κ, t⟩).elems (.sp .global) 4 4 (S.launches[κ].ℓ.arg a + o) =
        some ((List.range 4).map fun e =>
          (List.range 4).map fun b => (some κ.val, .heap (2 + a) (o + e * 4 + b))) := by
  intro o a ha'
  have hs : (S.launches[κ].ℓ.allocs[2+a]?).map (fun z => (z.base, z.size)) =
      some (S.launches[κ].ℓ.arg a, 4 * rows S.launches[κ].ℓ * vocab S.launches[κ].ℓ) := by
    interval_cases a
    · exact h.slots.2.2.1
    · exact h.slots.2.2.2
  have hal : S.launches[κ].ℓ.arg a % 16 = 0 := by
    interval_cases a
    · exact h.aligned.2.2.2.1
    · exact h.aligned.2.2.2.2
  obtain ⟨_, _, h1, h2, _⟩ := h.vector_bounds hr hc hu hn
  have := global_below ha hs
  exact ⟨by omega, global_elems ha hs t (by decide) h2 (by omega)⟩

end
end Call

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Call.vector_elems

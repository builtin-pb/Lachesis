import Kernels.MegaMoeEightGpus.Tiles
import Kernels.MegaMoeEightGpus.Room

/-! # Where the maps' tiles lie -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- Address `g` is of the rank's own tokens, of the numbers in the pool or between the products, or of a matrix or its scales. -/
def InMap (k : Job) (C : Calls) (g : Nat) : Prop := (∃ z, g = C.buffer k.r k.r + z ∧ (At.token ≤ z ∧ z < At.sharedInner ∨ 325393152 ≤ z ∧ z < 1965103872)) ∨ ∃ x : Arr, x ≠ .output ∧ ∃ j < x.size k.rows, g = x.addr k.g + j
/-- **A map's tile is of the rank's own tokens, of the numbers in the pool and between the products, or of a matrix or its scales.** -/
theorem placed_where (h : Setup k C) {n : Nat} {m : Tmap} (hm : (n, m) ∈ placed (C.buffer k.r k.r) (Arr.addr k.g)) {g : Nat} (h1 : m.base ≤ g) (h2 : g < m.base + m.extent) :
    InMap k C g := by
  have line : ∀ {off w l s x : Nat}, m = lineMap (C.buffer k.r k.r + off) w l s x → 0 < w → 0 < l → (At.token ≤ off ∧ off + w * l ≤ At.sharedInner ∨ 325393152 ≤ off ∧ off + w * l ≤ 1965103872) → InMap k C g := by
    rintro off w l s x rfl h3 h4 h5
    rw [line_extent h3 h4] at h2
    change C.buffer k.r k.r + off ≤ g at h1
    change g < C.buffer k.r k.r + off + w * l at h2
    exact Or.inl ⟨g - C.buffer k.r k.r, by omega, by omega⟩
  have rs : ∀ {off l c z : Nat}, m = scaleMap (C.buffer k.r k.r + off) l c z → 0 < l → 0 < c → (At.token ≤ off ∧ off + 4 * l * c ≤ At.sharedInner ∨ 325393152 ≤ off ∧ off + 4 * l * c ≤ 1965103872) → InMap k C g := by
    rintro off l c z rfl h3 h4 h5
    rw [scale_extent h3 h4] at h2
    change C.buffer k.r k.r + off ≤ g at h1
    change g < C.buffer k.r k.r + off + 4 * l * c at h2
    exact Or.inl ⟨g - C.buffer k.r k.r, by omega, by omega⟩
  have wt : ∀ {x : Arr}, x ≠ .output → m.base = x.addr k.g → m.extent ≤ x.size k.rows → InMap k C g := fun {x} hx h3 h4 => Or.inr ⟨x, hx, g - x.addr k.g, by omega, by omega⟩
  have se : ∀ b n m, n = 6144 ∧ m = 7168 ∨ n = 7168 ∧ m = 3072 → (sharedMap b n m).extent = n * m := by
    rintro b n m (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (change (sharedMap 0 _ _).extent = _; decide +kernel)
  have ee : ∀ b n m, n = 6144 ∧ m = 7168 ∨ n = 7168 ∧ m = 3072 → (expertMap b n m).extent = 48 * n * m / 2 := by
    rintro b n m (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (change (expertMap 0 _ _).extent = _; decide +kernel)
  have sc : ∀ {x : Arr} {l c z : Nat}, x ≠ .output → m = scaleMap (x.addr k.g) l c z → 0 < l → 0 < c → 4 * l * c ≤ x.size k.rows → InMap k C g := fun {x l c z} hx e h3 h4 h5 => wt hx (by rw [e]; rfl) (by rw [e, scale_extent h3 h4]; exact h5)
  unfold placed at hm
  rcases List.mem_append.1 hm with h | h
  · obtain ⟨⟨m', i⟩, h3, h4⟩ := List.mem_map.1 h
    have h4 : m' = m := (Prod.mk.inj h4).2
    subst h4
    have h3 := List.fst_mem_of_mem_zipIdx h3
    simp only [eighteen, List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
    · exact line e (by decide) (by decide) (by decide)
    · exact rs e (by decide) (by decide) (by decide)
    · exact wt (x := .first) (by decide) (by rw [e]; rfl) (by rw [e, ee _ _ _ (.inl ⟨rfl, rfl⟩)]; exact le_rfl)
    · exact sc (x := .firstScale) (by decide) e (by decide) (by decide) (by change _ ≤ 48 * 6144 * 7168 / 32; decide)
    · exact line e (by decide) (by decide) (by decide)
    · exact line e (by decide) (by decide) (by decide)
    · exact rs e (by decide) (by decide) (by decide)
    · exact wt (x := .second) (by decide) (by rw [e]; rfl) (by rw [e, ee _ _ _ (.inr ⟨rfl, rfl⟩)]; exact le_rfl)
    · exact sc (x := .secondScale) (by decide) e (by decide) (by decide) (by change _ ≤ 48 * 7168 * 3072 / 32; decide)
    · exact line e (by decide) (by decide) (by decide)
    · exact rs e (by decide) (by decide) (by decide)
    · exact wt (x := .sharedFirst) (by decide) (by rw [e]; rfl) (by rw [e, se _ _ _ (.inl ⟨rfl, rfl⟩)]; exact le_rfl)
    · exact sc (x := .sharedFirstScale) (by decide) e (by decide) (by decide) (by change _ ≤ 6144 * 7168 / 32; decide)
    · exact line e (by decide) (by decide) (by decide)
    · exact line e (by decide) (by decide) (by decide)
    · exact rs e (by decide) (by decide) (by decide)
    · exact wt (x := .sharedSecond) (by decide) (by rw [e]; rfl) (by rw [e, se _ _ _ (.inr ⟨rfl, rfl⟩)]; exact le_rfl)
    · exact sc (x := .sharedSecondScale) (by decide) e (by decide) (by decide) (by change _ ≤ 7168 * 3072 / 32; decide)
  · obtain ⟨⟨o, m'⟩, h3, h4⟩ := List.mem_map.1 h
    have h4 : m' = m := (Prod.mk.inj h4).2
    subst h4
    unfold low at h3
    obtain ⟨⟨⟨off, w, l⟩, i⟩, h5, h6⟩ := List.mem_flatMap.1 h3
    obtain ⟨q, -, h7⟩ := List.mem_map.1 h6
    have e : m' = _ := (Prod.mk.inj h7).2.symm
    have h5 := List.fst_mem_of_mem_zipIdx h5
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h5
    rcases h5 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact line e (by decide) (by decide) (by decide)
end Lachesis.MegaMoeEightGpus

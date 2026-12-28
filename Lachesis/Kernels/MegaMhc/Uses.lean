import Kernels.MegaMhc.Touched
import Kernels.MegaMhc.Where

/-! # Every access of a run is at a place of an item

`Ways.touches` is what Shared.lean, Cells.lean, Heap.lean and Counts.lean go by: an access that is no initial value is of an item `it` of the `j`-th leg of a thread, made by the step `W.base u j + it.o` itself or by a unit to which that step gave it (`Run.From`), and it touches what the item's place says. -/

namespace Lachesis.MegaMhc
open Front Flow

variable {S : Launches} {X : Run S}


/-- An access `e` of thread `u`: that writes or not, as `wr` says, of the item `it` of its `j`-th leg, `x`, whose place is `p`. -/
structure Ways.Use (W : Ways X) (e : X.E) (u : Threads S) (j : Nat) (x : Tag × Spot) (it : Item) (p : Place) (wr : Bool) : Prop where
  tag : W.tag u j = some x
  who : (W.who u).At (j + (W.who u).skip) x
  item : it ∈ x.1.log.items
  place : it.place = some p
  step : X.From e u (W.base u j + it.o)
  writes : wr = true ↔ X.H.Writes e

theorem Ways.Use.thread {W : Ways X} {e : X.E} {u : Threads S} {j : Nat} {x : Tag × Spot} {it : Item} {p : Place} {wr : Bool} (h : W.Use e u j x it p wr) : X.H.thOf e = some u := h.step.thread

theorem spot_d {u : Who} (f : u.Fits) {j : Nat} {x : Tag × Spot} (h : u.At j x) : x.2.d < 2 ^ 20 := by
  have hb := f.b
  have hs : u.b + 148 * u.splits < 2 ^ 20 := by have := f.rows; unfold Who.splits Who.tiles; omega
  have h0 : u.start.d < 2 ^ 20 := by simp [Who.start]
  have h1 : ∀ {q b}, q ≤ u.splits → (u.split q b).d < 2 ^ 20 := by intro q b hq; simp only [Who.split]; omega
  have h2 : ∀ {i r}, (u.spell i r).d < 2 ^ 20 := by intro i r; simp only [Who.spell]; omega
  have h3 : u.done.d < 2 ^ 20 := by unfold Who.done; split; exacts [h1 (by split <;> omega), h2]
  obtain ⟨t, a⟩ := x
  cases t <;> simp only [Who.At] at h
  all_goals first
    | (obtain ⟨_, rfl⟩ := h; assumption)
    | (obtain ⟨_, _, rfl⟩ := h; assumption)
    | (obtain ⟨_, _, _, rfl⟩ := h; assumption)
    | (obtain ⟨_, _, _, _, rfl⟩ := h; assumption)
    | skip
  all_goals grind

theorem Ways.nums (W : Ways X) {u : Threads S} {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) (ha : (W.who u).At (j + (W.who u).skip) x) :
    Nums ⟨S, u.1⟩ u.2 (W.val u j) (u.2.2.val / 32) (u.2.2.val % 32) x.2.d (W.who u).base := by
  have H := X.setup u.1
  have f := W.fits u
  have v := fun {v} hv => W.val_low u h (v := v) hv
  refine ⟨⟨(v rfl).trans (W.isL u), Nat.mod_lt _ (by norm_num)⟩, ⟨(v rfl).trans (W.isW u), (W.isW u) ▸ f.w⟩, (v rfl).trans (W.isB u), ⟨v rfl, by have := W.based u; omega⟩, ⟨v rfl, spot_d f ha, v rfl, v rfl⟩, (Nat.div_add_mod _ _).symm, ?_⟩
  exact (v rfl).trans ((W.isPrm u 200).trans H.given_scales)

theorem Ways.touches (W : Ways X) {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) :
    ∃ u j x it p wr, W.Use e u j x it p wr ∧ ∀ l, X.H.In e l → ∃ l', (sid S).byte l' = l ∧ p.Hits ⟨S, u.1⟩ (W.val u j) u.2.1.val (u.2.2.val / 32) (u.2.2.val % 32) x.2.d (W.who u).base wr l' := by
  obtain ⟨u, j, x, it, r, s', wr, hx, hit, h1, h2, hA, hl⟩ := W.hits hi hm
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 (List.all_eq_true.1 item_place x.1 (Tag.mem_all _ (Who.okay (W.fits u) hx))) it hit)
  have ha := Who.at_of ((W.fits u).w) hx
  have ho : it.on = none := by
    unfold Item.place at hp; cases h : it.on with
    | none => rfl
    | some => simp [h] at hp
  refine ⟨u, j, x, it, p, wr, ⟨hx, ha, hit, hp, h1, h2⟩, fun l h => ?_⟩
  obtain ⟨l', h3, h4⟩ := hl l h
  refine ⟨l', h3, place_hits (X.setup u.1) (W.nums hx ha) (hA ho) h4 ?_⟩
  unfold Item.place at hp; simpa [ho] using hp

/-- **A byte of the shared array** is touched as such. -/
theorem sm_of (X : Run S) {κ κ' : Fin S.launches.length} {ρ : Valuation} {c c' w L d B o : Nat} {wr : Bool} {l : Loc} {p : Place} (H : p.Hits ⟨S, κ'⟩ ρ c' w L d B wr l) (h : (sid S).byte l = sm ⟨S, κ⟩ c o) : κ' = κ ∧ c' = c ∧ l = sm ⟨S, κ'⟩ c o := by
  rcases H.kind with ⟨l0, rfl, h1, -, h2⟩ | ⟨o', rfl⟩ | ⟨b, o', rfl⟩ | ⟨q, j, rfl⟩
  · rw [Launches.byte_own h1] at h
    have : κ' = κ := Fin.ext (by have := (Prod.mk.inj h).1; simpa using this)
    subst this; exact (h2 _ _ h).elim
  · rw [byte_sm (k := ⟨S, κ'⟩)] at h
    obtain ⟨h1, rfl, rfl⟩ := sm_inj.1 h
    exact ⟨Fin.ext h1, rfl, rfl⟩
  · rw [byte_gl (k := ⟨S, κ'⟩) _ _ (X.setup κ').mem] at h; exact (hp_ne_sm h).elim
  · rw [Launches.byte_own (by rintro _ _ ⟨⟩)] at h; simp [sm] at h
/-- So is a cell. -/
theorem cl_of (X : Run S) {κ κ' : Fin S.launches.length} {ρ : Valuation} {c c' w L d B r j : Nat} {wr : Bool} {l : Loc} {p : Place} (H : p.Hits ⟨S, κ'⟩ ρ c' w L d B wr l) (h : (sid S).byte l = cl ⟨S, κ⟩ c r j) : κ' = κ ∧ c' = c ∧ l = cl ⟨S, κ'⟩ c r j := by
  rcases H.kind with ⟨l0, rfl, h1, h2, -⟩ | ⟨o', rfl⟩ | ⟨b, o', rfl⟩ | ⟨q, j', rfl⟩
  · rw [Launches.byte_own h1] at h; exact (h2 _ _ _ (Prod.mk.inj h).2).elim
  · rw [byte_sm (k := ⟨S, κ'⟩)] at h; simp [sm] at h
  · rw [byte_gl (k := ⟨S, κ'⟩) _ _ (X.setup κ').mem] at h; simp [hp] at h
  · rw [Launches.byte_own (by rintro _ _ ⟨⟩)] at h
    simp only [Prod.mk.injEq, Option.some.injEq, Front.Loc.cell.injEq] at h
    obtain ⟨h1, rfl, rfl, rfl⟩ := h
    exact ⟨Fin.ext h1, rfl, rfl⟩
/-- And a byte of a buffer, whose name another launch may have for the counters alone. -/
theorem gl_of (X : Run S) {κ κ' : Fin S.launches.length} {ρ : Valuation} {c w L d B o : Nat} {b : Buf} {wr : Bool} {l : Loc} {p : Place} (H : p.Hits ⟨S, κ'⟩ ρ c w L d B wr l) (h : (sid S).byte l = hp ⟨S, κ⟩ b o) : l = gl ⟨S, κ'⟩ b o ∧ (b = .counters ∨ κ' = κ) := by
  rcases H.kind with ⟨l0, rfl, h1, h2, -⟩ | ⟨o', rfl⟩ | ⟨b', o', rfl⟩ | ⟨q, j', rfl⟩
  · rw [Launches.byte_own h1] at h; simp [hp] at h
  · rw [byte_sm (k := ⟨S, κ'⟩)] at h; exact (hp_ne_sm h.symm).elim
  · rw [byte_gl (k := ⟨S, κ'⟩) _ _ (X.setup κ').mem] at h
    obtain ⟨rfl, rfl, h1⟩ := hp_inj.1 h
    exact ⟨rfl, h1.imp_right Fin.ext⟩
  · rw [Launches.byte_own (by rintro _ _ ⟨⟩)] at h; simp [hp] at h
end Lachesis.MegaMhc

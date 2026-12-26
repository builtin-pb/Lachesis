import Kernels.FA4Causal.Handed
import Kernels.FA4Causal.Stores

/-! # A row of the output, put together -/

namespace Lachesis.FA4Causal
open Front Flow Exec V

variable {k : KLaunch} {d : KDecoded} {q : Call} {runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- **Every row of every head lies in a tile.** -/
theorem tile_over (hs : Setup k d q) {i h b : Nat} (hi : i < q.queries) (hh : h < q.heads) (hb : b < q.batches) : ∃ L < q.nblocks, q.tileH L = h ∧ q.tileB L = b ∧ q.row0 L ≤ i ∧ i < q.row0 L + 256 := by
  let f : Fin q.nblocks → Fin q.blocks × Fin q.heads × Fin q.batches := fun L => (⟨q.tileX L, tileX_lt hs L.isLt⟩, ⟨q.tileH L, tileH_lt hs⟩, ⟨q.tileB L, tileB_lt hs L.isLt⟩)
  have hinj : Function.Injective f := fun L L' e => by
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at e
    exact Fin.ext (tile_inj hs L.isLt L'.isLt e.1 e.2.1 e.2.2)
  have hbij := (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp [Call.nblocks, Nat.mul_assoc]⟩
  have hX : q.blocks - 1 - i / 256 < q.blocks := by have := hs.blocks_pos; omega
  obtain ⟨L, hL⟩ := hbij.2 (⟨q.blocks - 1 - i / 256, hX⟩, ⟨h, hh⟩, ⟨b, hb⟩)
  simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hL
  have hbk : i / 256 < q.blocks := by unfold Call.blocks; omega
  refine ⟨L, L.isLt, hL.2.1, hL.2.2, ?_⟩
  unfold Call.row0; rw [hL.1]; omega

/-- A ballot in which nobody voted yes. -/
theorem ballot_zero {ins : Offers} (h : voteOf .ballot ins = 0) {i : Fin 32} {o : Offer} (ho : ins i = some o) : o.arg = 0 := by
  by_contra hne
  have hm : i ∈ (List.finRange 32).filter fun k => (ins k).any (·.arg != 0) := List.mem_filter.2 ⟨List.mem_finRange i, by simp [ho, hne]⟩
  have key : ∀ (l : List (Fin 32)) (a : Nat), i ∈ l ∨ 0 < a → 0 < l.foldl (fun a k => a + 2 ^ k.val) a := by
    intro l
    induction l with
    | nil => rintro a (h | h) <;> [cases h; exact h]
    | cons x l ih =>
      rintro a (h | h)
      · exact ih _ (.inr (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (Nat.le_add_left _ _)))
      · exact ih _ (.inr (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))
  have := key _ 0 (.inl hm)
  exact absurd (show List.foldl _ _ _ = 0 from h) this.ne'

theorem bits_mod {x a : Nat} (ha : a < 2) : bits (x % 2 ^ 32) (16 * a) 16 = bits x (16 * a) 16 := by
  unfold bits; rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> norm_num <;> omega

theorem run_some {f : Nat → Nat → List Entry} {i : Nat} : ∀ {n j m : Nat}, j ≤ i → i < j + n → ∃ m', ∀ x ∈ f i m', x ∈ run f n j m
  | 0, j, m, h1, h2 => by omega
  | n + 1, j, m, h1, h2 => by
    unfold run
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · exact ⟨m, fun x hx => List.mem_append_left _ hx⟩
    · obtain ⟨m', h'⟩ := run_some (f := f) (n := n) (j := j + 1) (m := m + mets (f j m)) h (by omega)
      exact ⟨m', fun x hx => List.mem_append_right _ (h' x hx)⟩

section
variable {c w l : Nat} {W : World}
theorem part_there {t0 j : Nat} (hw : 8 ≤ w ∧ w < 12) (ht : t0 < W.T) (hj : j < W.n k q c t0) : ∃ m, ∀ x ∈ part8 W w t0 j m, x ∈ prog k q c W w l := by
  obtain ⟨m, hm⟩ := run_some (f := step k q c W w l) (n := W.T) (j := 0) (m := mets (before W w l)) (Nat.zero_le t0) (by omega)
  obtain ⟨m', hm'⟩ := run_some (f := fun j m => part8 W w t0 j m) (n := W.n k q c t0) (j := 0) (m := m) (Nat.zero_le j) (by omega)
  refine ⟨m', fun x hx => List.mem_append_left _ (List.mem_append_right _ (hm x ?_))⟩
  unfold step; rw [ite_eq_right (by omega), ite_eq_left hw.2]; unfold step8; dsimp only
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hm' x hx)))))

/-- **A half's scaling in a part**: the vote, and where it finds a lane the loads and stores. -/
theorem scale_there {t0 j us : Nat} (hw : 8 ≤ w ∧ w < 12) (ht : t0 < W.T) (h1 : 1 ≤ j) (hj : j < W.n k q c t0) (hu : us < 2) :
    ∃ (hot : Bool) (p : Nat), (⟨t0 + 1, j, 50 * us + 3, .vote p hot⟩ : Entry) ∈ prog k q c W w l ∧ (hot = true → ∀ i < 8, ∃ p0 p1, (⟨t0 + 1, j, 50 * us + 5 + 2 * i, .tcld p0 (256 + 128 * us + 16 * i) 16⟩ : Entry) ∈ prog k q c W w l ∧ (⟨t0 + 1, j, 50 * us + 6 + 2 * i, .tcst p1 (256 + 128 * us + 16 * i) 16⟩ : Entry) ∈ prog k q c W w l) := by
  obtain ⟨m, hm⟩ := part_there (k := k) (q := q) (c := c) (l := l) hw ht hj
  have key {m0 p0 p1 p2 p3 : Nat} {ps : List (Nat × Nat)} (hl : ps.length = 8) (h : ∀ x ∈ scale_ W w t0 j us m0 p0 p1 p2 p3 ps, x ∈ prog k q c W w l) : ∃ (hot : Bool) (p : Nat), (⟨t0 + 1, j, 50 * us + 3, .vote p hot⟩ : Entry) ∈ prog k q c W w l ∧ (hot = true → ∀ i < 8, ∃ p0 p1, (⟨t0 + 1, j, 50 * us + 5 + 2 * i, .tcld p0 (256 + 128 * us + 16 * i) 16⟩ : Entry) ∈ prog k q c W w l ∧ (⟨t0 + 1, j, 50 * us + 6 + 2 * i, .tcst p1 (256 + 128 * us + 16 * i) 16⟩ : Entry) ∈ prog k q c W w l) := by
    refine ⟨W.hot w (m0 + 1), p1, h _ (by unfold scale_; mm), fun hh i hi => ?_⟩
    have hx : ps[i]? = some ps[i] := List.getElem?_eq_getElem (by omega)
    have ha : ∀ x ∈ again t0 j (50 * us + 5) (256 + 128 * us) ps, x ∈ prog k q c W w l := fun x hx => h _ (by
      unfold scale_; dsimp only; rw [ite_eq_left hh]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (.tail _ hx))))
    have hz : (ps[i], i) ∈ ps.zipIdx := List.mem_zipIdx_iff_getElem?.2 hx
    refine ⟨ps[i].1, ps[i].2, ha _ (List.mem_flatMap.2 ⟨_, hz, .head _⟩), ha _ (List.mem_flatMap.2 ⟨_, hz, ?_⟩)⟩
    exact .tail _ (by rw [show 50 * us + 6 + 2 * i = 50 * us + 5 + 2 * i + 1 by omega]; exact .head _)
  unfold part8 at hm; rw [ite_eq_right (by omega)] at hm; dsimp only at hm
  interval_cases us
  · exact key (by rfl) fun x hx => hm x (List.mem_append_left _ hx)
  · exact key (by rfl) fun x hx => hm x (List.mem_append_right _ hx)
end

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q runs runs H P Q ts F' z) {t s g : Thread k}
include W

/-- **Where a warp's vote finds nobody**, no lane's scale is below 1. -/
theorem cold {ws : Nat → Nat → Nat → List Nat} (hN : Named k q g (P g) (ts g) ws) (hF : F' g = []) {t0 j sv p : Nat} (hx : (⟨t0 + 1, j, sv, .vote p false⟩ : Entry) ∈ prog k q g.1 (wld runs g) (wp g) (ln g)) : ws t0 j sv = [0] := by
  obtain ⟨i, m, r, hs, hf⟩ := W.fits hN hF hx rfl
  simp only [Nat.add_sub_cancel] at hf
  -- the vote went as the plan says
  have hok : Right g.1 (wp g) m (.vote p false) r := by
    have h1 : (ts g)[i]? = some (some ⟨_, m⟩) := hs.came.resolve_right (by rintro ⟨-, F, h⟩; rw [hF] at h; cases h)
    have hl : i < (P g).length := by rw [← (W.L g).path.split.2]; exact (List.getElem?_eq_some_iff.1 h1).1
    have h3 := List.getElem?_eq_getElem hl
    rcases (W.L g).path.at h3 with ⟨h2, -⟩ | ⟨x, -, h2, -, h4⟩
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
      have : (P g)[i] = r := by have := in_runs W.V W.L h3; rw [hs.rec_] at this; exact (Option.some.inj this).symm
      rw [this] at h4; exact h4.1
  generalize ws t0 j sv = l at hf
  cases hf with
  | @vote _ _ arg told =>
  have hsay := (hok _ (.head _) _ _ (.head _)).2
  have hz : voteOf .ballot told.ins = 0 := by
    by_contra h; exact Bool.false_ne_true (hsay.1 h)
  have hown : ownAt runs g i 0 0 = some (.meet (.meet g.1 (wp g) full m) ⟨p, arg⟩ told.ins) := by simp only [ownAt, hs.rec_, Option.bind_some]; rfl
  have hins := (W.V.met g i 0 0 _ _ _ hown ((k.prog d).env g).lane ⟨p, arg⟩).2 ⟨g, i, 0, 0, _, hown, rfl⟩
  have := ballot_zero hz hins
  simp only at this; rw [this]
end Play
end Lachesis.FA4Causal

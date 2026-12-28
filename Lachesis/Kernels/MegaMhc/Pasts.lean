import Kernels.MegaMhc.Banks

/-! # What is done to a written buffer past a poll, in numbers

Mix reads the scratch, and Norm the scratch and `y`, only in legs that first poll a count (`Past`); the splits that wrote such a byte are of the tile whose count it is (`Past.tile`). -/

namespace Lachesis.MegaMhc
open Front Flow

/-- **What a leg does past its poll** at byte `o` of a buffer that its launch writes. -/
inductive Past (u : Who) (x : Tag × Spot) (b : Buf) (o : Nat) : Prop
  /-- A token of Mix loads its products and its squares, over the twenty splits of its tile. -/
  | squares (v : Nat) (ha : x.1.asks = some .ofMix) (hb : b = .scratch) (hl : u.l < 20) (ht : x.2.tok / 64 < u.tiles) (hv : v < 4) (ho : o = 122880 * u.tiles + 256 * (20 * (x.2.tok / 64) + u.l) + 4 * (x.2.tok % 64) + v)
  | products (i v : Nat) (ha : x.1.asks = some .ofMix) (hb : b = .scratch) (hi : i < 20) (ht : x.2.tok / 64 < u.tiles) (hv : v < 4) (ho : o = 6144 * (20 * (x.2.tok / 64) + i) + 96 * (x.2.tok % 64) + 4 * min u.l 23 + v)
  /-- A ticket of Norm the squares of its pair, -/
  | preSquares (i v : Nat) (ha : x.1.asks = some .ofNorm) (hb : b = .scratch) (hl : u.l < 2) (hi : i < 20) (ht : pairOf u x.2 / 32 < u.tiles) (hv : v < 4) (ho : o = 128000 * u.tiles + 256 * (20 * (pairOf u x.2 / 32) + i) + 4 * (2 * (pairOf u x.2 % 32) + u.l) + v)
  /-- and its rows of `y`, which it then writes. -/
  | y (m e v z : Nat) (ha : x.1.asks = some .ofNorm) (hx : x.1.ticks = true) (hb : b = .y) (ht : pairOf u x.2 / 32 < u.tiles) (hm : m + e < partLen (u.task x.2.tk % 3)) (hz : z < 2) (hv : v < 16)
      (ho : o = 10240 * (2 * pairOf u x.2 + z) + 2 * (partAt (u.task x.2.tk % 3) + 256 * (m + e) + 8 * u.l) + v)

theorem HeapUse.past {u : Who} (f : u.Fits) {rows j : Nat} {x : Tag × Spot} (a : u.At j x) {p : Place} {b : Buf} {o : Nat} {wr : Bool} (h : HeapUse u rows x p wr b o)
    (hw : wr = false ∨ x.1.ticks = true) (hb : b = .scratch ∨ b = .newPre ∨ b = .newPost ∨ b = .newComb ∨ b = .newResidual ∨ b = .y) :
    Past u x b o ∧ ∃ n g, p = .gl wr n g.term ∧ (wr, n, g) ∈ x.1.heap ∧ g.buf u = b := by
  have hl := f.l
  obtain ⟨t, a0⟩ := x
  rcases h with @⟨n, g, v, hg, hp, hv, hb', ho⟩ | ⟨-, -, -, -, h, -, -⟩ | ⟨ht, -, -, -, -⟩ | ⟨ht, -, hw', -, -⟩
  · refine ⟨?_, n, g, hp, hg, hb'.symm⟩
    subst hb'
    have R := heap_range f a hg
    cases t <;> simp only [Tag.heap, List.not_mem_nil] at hg <;> simp only [Tag.ticks, Bool.false_eq_true, or_false, or_true] at hw
    case mix on => subst hw; cases on <;> simp at hg
    case norm on => subst hw; cases on <;> simp at hg
    case mixR => subst hw; simp at hg
    case normR => subst hw; simp at hg
    case coef => subst hw; simp at hg
    case drain => subst hw; simp only [List.mem_append] at hg; rcases hg with (hg | hg) | hg; · split at hg <;> simp at hg
                  · split at hg <;> simp at hg
                  · simp at hg
    case tok c one =>
      obtain ⟨-, -, hc, -, i, hi, -, rfl⟩ := a
      have ht := token_lt' hi
      have hT : u.token i / 64 < u.tiles := by unfold Who.tiles; omega
      simp only [List.mem_append, List.mem_cons] at hg
      rcases hg with (((⟨rfl, rfl, rfl⟩ | hg) | hg) | hg)
      · simp [Glo.buf] at hb
      · split at hg <;> simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hg
        next h0 =>
        obtain ⟨rfl, rfl, rfl⟩ := hg
        have : u.l < 20 := by rw [hc] at h0; unfold Who.lane at h0; split_ifs at h0 <;> omega
        exact .squares v rfl rfl this hT hv ho
      · split at hg <;> simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hg
        obtain ⟨rfl, rfl, rfl⟩ := hg
        simp [Glo.buf] at hb
      · obtain ⟨i', hi', e⟩ := List.mem_map.1 hg
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact .products i' v rfl rfl (List.mem_range.1 hi') hT hv ho
    case tokE h' last => subst hw; cases h' <;> simp at hg
    case tick p' c =>
      obtain ⟨-, m0, -, hgood, hp', hc, rfl⟩ := a
      have hgood : u.task (u.tk m0) < u.tasks := by simp only [Who.fine, Bool.and_eq_true] at hgood; exact of_decide_eq_true hgood.2
      have hpr : 2 * (u.task (u.tk m0) / 3) < u.rows := by unfold Who.tasks at hgood; omega
      have hT : u.task (u.tk m0) / 3 / 32 < u.tiles := by unfold Who.tiles; omega
      simp only [List.mem_append, List.mem_cons] at hg
      rcases hg with ((⟨rfl, rfl, rfl⟩ | hg) | hg)
      · simp [Glo.buf] at hb
      · split at hg <;> simp only [List.mem_map, List.not_mem_nil] at hg
        next h0 =>
        obtain ⟨i, hi, e⟩ := hg
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        have : u.l < 2 := by rw [hc] at h0; unfold Who.pair at h0; split_ifs at h0 <;> omega
        exact .preSquares i v rfl rfl this (List.mem_range.1 hi) hT hv ho
      · obtain ⟨m, hm, hg⟩ := List.mem_flatMap.1 hg
        rw [List.mem_range] at hm
        subst hp'
        rcases List.mem_append.1 hg with hg | hg
        · obtain ⟨e, he, hg⟩ := List.mem_flatMap.1 hg
          obtain ⟨he, hme⟩ := List.mem_filter.1 he
          have hme : m + e < partLen (u.task (u.tk m0) % 3) := by simpa using hme
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg
          rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact .y m e v 0 rfl rfl rfl hT hme (by omega) hv (by simp only [Glo.off, Bool.false_eq_true, false_and, ite_false] at ho; dsimp only [pairOf] at ho ⊢; omega)
          · exact .y m e v (if 2 * pairOf u { u.done with tk := u.tk m0 } + 1 < u.rows then 1 else 0) rfl rfl rfl hT hme (by split <;> omega) hv (by simp only [Glo.off, true_and] at ho; dsimp only [pairOf] at ho ⊢; omega)
          · simp [Glo.buf] at hb
        · rcases List.mem_cons.1 hg with hg | hg
          · simp only [Prod.mk.injEq] at hg
            obtain ⟨rfl, rfl, rfl⟩ := hg
            exact .y m 0 v 0 rfl rfl rfl hT hm (by omega) hv (by simpa [Glo.off] using ho)
          · split at hg <;> simp only [List.mem_singleton, List.not_mem_nil, Prod.mk.injEq] at hg
            obtain ⟨rfl, rfl, rfl⟩ := hg
            exact .y m 0 v 1 rfl rfl rfl hT hm (by omega) hv (by simpa [Glo.off] using ho)
  · simp [h] at hb
  · dsimp only at ht
    exfalso
    cases ht
    case first h | next h => rcases h with rfl | rfl | rfl <;> simp at hb
    all_goals simp at hb
  · dsimp only at ht; cases ht <;> simp_all [Tag.ticks]

/-- **The split that wrote a byte is of the tile that is polled for it**: a split of the draining warps, for Mix, or of warp 3, for Norm. -/
theorem Past.tile {u u' : Who} (f : u.Fits) (f' : u'.Fits) (ht : u.tiles = u'.tiles) {j : Nat} {x x' : Tag × Spot} {p : Place} {b : Buf} {o : Nat} (P : Past u' x' b o) (H : Writes u j x p b o) (hx : x.1.ticks = false) :
    ∃ s, j = 7 + s ∧ s < u.splits ∧ (x'.1.asks = some .ofMix ∧ 12 ≤ u.w ∧ u.w < 16 ∧ (u.b + 148 * s) / 20 = x'.2.tok / 64 ∧ (∃ n g, p = .gl true n (Glo.term g) ∧ g.buf u ≠ .counters ∧ isCount g.term = false) ∨
      x'.1.asks = some .ofNorm ∧ u.w = 3 ∧ (u.b + 148 * s) / 20 = pairOf u' x'.2 / 32 ∧ ((∃ n g, p = .gl true n (Glo.term g) ∧ g.buf u ≠ .counters ∧ isCount g.term = false) ∨ u.el = true ∧ ∃ b o y, p = .save b o y)) := by
  have hl := f.l
  have hl' := f'.l
  have hb := f.b
  have hub : ∀ {s}, u.b + 148 * s < 20 * u.tiles → s < u.splits := by intro s hs; unfold Who.splits; omega
  have hn' : ∀ {q q' : Prop} [Decidable q] [Decidable q'], (if q then Buf.newPre else if q' then Buf.newPost else Buf.newComb) ≠ .scratch ∧ (if q then Buf.newPre else if q' then Buf.newPost else Buf.newComb) ≠ .y := by
    intro q q' _ _; split <;> [simp; split <;> simp]
  have hz : ∀ z : Bool, (if z then Buf.newResidual else .y) ≠ .scratch := by simp
  cases H with
  | square s v hx hw h1 hs hj hb hv ho hp =>
    refine ⟨s, hj, hub hs, .inl ?_⟩
    cases P with
    | squares v' ha' hb' hl' ht' hv' ho' => exact ⟨ha', hw.1, hw.2, by rw [ho, ht] at ho'; omega, _, _, hp, by simp [Glo.buf], Glo.count_of (u := u) (by simp [Glo.buf])⟩
    | products i v' ha' hb' hi' ht' hv' ho' => omega
    | preSquares i v' ha' hb' hl' hi' ht' hv' ho' => omega
    | y _ _ _ _ _ _ hb' => cases hb.symm.trans hb'
  | product s i m v hx hw hi hm hs hj hb hv ho hp =>
    refine ⟨s, hj, hub hs, .inl ?_⟩
    cases P with
    | squares v' ha' hb' hl' ht' hv' ho' => omega
    | products i' v' ha' hb' hi' ht' hv' ho' => exact ⟨ha', hw.1, hw.2, by omega, _, _, hp, by simp [Glo.buf], Glo.count_of (u := u) (by simp [Glo.buf])⟩
    | preSquares i v' ha' hb' hl' hi' ht' hv' ho' => omega
    | y _ _ _ _ _ _ hb' => cases hb.symm.trans hb'
  | preSquare s i v hx hw hi hs hj hb hv ho hp =>
    refine ⟨s, hj, hub hs, .inr ?_⟩
    cases P with
    | squares v' ha' hb' hl' ht' hv' ho' => omega
    | products i' v' ha' hb' hi' ht' hv' ho' => omega
    | preSquares i' v' ha' hb' hl' hi' ht' hv' ho' => exact ⟨ha', hw, by omega, .inl ⟨_, _, hp, by simp [Glo.buf], Glo.count_of (u := u) (by simp [Glo.buf])⟩⟩
    | y _ _ _ _ _ _ hb' => cases hb.symm.trans hb'
  | new n v hx hw h1 hj hb hv ho hp =>
    exfalso
    cases P with
    | squares _ _ hb' | products _ _ _ hb' | preSquares _ _ _ hb' => exact hn'.1 (hb.symm.trans hb')
    | y _ _ _ _ _ _ hb' => exact hn'.2 (hb.symm.trans hb')
  | copy s k o0 z hx hw he hk hj hb ho hp =>
    cases P with
    | squares _ _ hb' | products _ _ _ hb' | preSquares _ _ _ hb' => exact (hz _ (hb.symm.trans hb')).elim
    | y m e v z' ha' hx' hb' ht' hm hz' hv ho' =>
      obtain rfl : z = false := by rw [hb] at hb'; cases z <;> simp at hb' ⊢
      simp only [Bool.false_eq_true, ite_false] at ho
      have h1 : ∀ r < 3, ∀ m < partLen r, partAt r + 256 * m + 256 ≤ 5120 := by decide
      have := h1 _ (Nat.mod_lt _ (by omega)) _ hm
      have e : (u.b + 148 * s) / 20 = pairOf u' x'.2 / 32 := by rw [← ho.2]; omega
      exact ⟨s, hj, hub (by omega), .inr ⟨ha', hw, e, .inr ⟨he, _, _, _, hp⟩⟩⟩
  | out _ _ _ hx' => rw [hx] at hx'; cases hx'

/-- **A byte of `y` that two tickets reach is of one task and one lane.** -/
theorem Past.task {u u' : Who} (f : u.Fits) (f' : u'.Fits) {x x' : Tag × Spot} {o : Nat} (P : Past u x .y o) (P' : Past u' x' .y o) : u.task x.2.tk = u'.task x'.2.tk ∧ u.l = u'.l := by
  have hl := f.l
  have hl' := f'.l
  cases P with
  | squares _ _ hb | products _ _ _ hb | preSquares _ _ _ hb => cases hb
  | y m e v z ha hx hb ht hm hz hv ho =>
  cases P' with
  | squares _ _ hb | products _ _ _ hb | preSquares _ _ _ hb => cases hb
  | y m' e' v' z' ha' hx' hb' ht' hm' hz' hv' ho' =>
    have h1 : ∀ r < 3, ∀ m < partLen r, partAt r + 256 * m + 256 ≤ 5120 := by decide
    have h2 : ∀ r < 3, ∀ m < partLen r, ∀ r' < 3, ∀ m' < partLen r', partAt r + 256 * m = partAt r' + 256 * m' → r = r' ∧ m = m' := by
      clear * -
      intro r hr m hm r' hr' m' hm'
      interval_cases r <;> interval_cases r' <;> simp only [partAt, partLen] at hm hm' ⊢ <;> norm_num at hm hm' ⊢ <;> omega
    have h3 := h1 _ (Nat.mod_lt _ (by omega)) _ hm
    have h3' := h1 _ (Nat.mod_lt _ (by omega)) _ hm'
    have hd : ∀ r, 256 ∣ partAt r := by intro r; unfold partAt; split_ifs <;> decide
    obtain ⟨c, hc⟩ := hd (u.task x.2.tk % 3)
    obtain ⟨c', hc'⟩ := hd (u'.task x'.2.tk % 3)
    simp only [pairOf] at ho ho'
    have h4 : 2 * (u.task x.2.tk / 3) + z = 2 * (u'.task x'.2.tk / 3) + z' := by omega
    have h5 : partAt (u.task x.2.tk % 3) + 256 * (m + e) = partAt (u'.task x'.2.tk % 3) + 256 * (m' + e') := by omega
    have h6 : u.l = u'.l := by omega
    obtain ⟨h7, -⟩ := h2 _ (Nat.mod_lt _ (by omega)) _ hm _ (Nat.mod_lt _ (by omega)) _ hm' h5
    exact ⟨by omega, h6⟩

/-- A task is one ticket's of one block. -/
theorem task_one {u u' : Who} (f : u.Fits) (f' : u'.Fits) {k k' : Nat} (h : k < 2 ^ 24) (h' : k' < 2 ^ 24) (e : u.task k = u'.task k') : u.b = u'.b ∧ k = k' := by
  have := f.b; have := f'.b
  unfold Who.task at e
  rw [Nat.mod_eq_of_lt (a := k / 4 * 592 + (k % 4 + 4 * u.b)) (by omega), Nat.mod_eq_of_lt (a := k' / 4 * 592 + (k' % 4 + 4 * u'.b)) (by omega)] at e
  omega
end Lachesis.MegaMhc

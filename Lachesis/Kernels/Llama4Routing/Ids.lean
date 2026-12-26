import Kernels.Llama4Routing.Values

/-! # The tokens' experts, and where an iteration's actions are in the trace -/

namespace Lachesis.Llama4Routing
open Front

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E}
  {A : Thread k → Nat → List Nat} {ts : Thread k → List Tag} {F' : Thread k → List Entry}

theorem range_four : List.range 4 = [0, 1, 2, 3] := rfl
theorem digits_four (a b c d : Nat) : a * 256 ^ 0 + (b * 256 ^ 1 + (c * 256 ^ 2 + (d * 256 ^ 3 + 0))) = a + 256 * (b + 256 * (c + 256 * d)) := by
  simp only [pow_succ, pow_zero]; omega
theorem digits_sum (g : Nat → Nat) : ((List.range 4).map fun j => g j * 256 ^ j).sum = g 0 + 256 * (g 1 + 256 * (g 2 + 256 * g 3)) := by
  rw [range_four, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil]
  exact digits_four _ _ _ _
theorem digits (a b c d : Nat) (h0 : a < 256) (h1 : b < 256) (h2 : c < 256) (h3 : d < 256) :
    (a + 256 * (b + 256 * (c + 256 * d))) / 256 ^ 0 % 256 = a ∧ (a + 256 * (b + 256 * (c + 256 * d))) / 256 ^ 1 % 256 = b ∧ (a + 256 * (b + 256 * (c + 256 * d))) / 256 ^ 2 % 256 = c ∧ (a + 256 * (b + 256 * (c + 256 * d))) / 256 ^ 3 % 256 = d ∧
      a + 256 * (b + 256 * (c + 256 * d)) < 2 ^ 32 := by
  have e (x y : Nat) (hx : x < 256) : (x + 256 * y) / 256 = y ∧ (x + 256 * y) % 256 = x := by omega
  obtain ⟨a1, a2⟩ := e a (b + 256 * (c + 256 * d)) h0
  obtain ⟨b1, b2⟩ := e b (c + 256 * d) h1
  obtain ⟨c1, c2⟩ := e c d h2
  refine ⟨by rw [Nat.pow_zero, Nat.div_one, a2], by rw [Nat.pow_one, a1, b2], by rw [Nat.pow_succ, Nat.pow_one, ← Nat.div_div_eq_div_mul, a1, b1, c2], ?_, by omega⟩
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, a1, b1, c1, Nat.mod_eq_of_lt h3]

/-- Four written bytes hold their word. -/
theorem word_holds (h : Setup k d) {q : Nat} (hw : k.Written q 4) : k.Holds q 4 (k.word q) ∧ k.word q < 2 ^ 32 := by
  obtain ⟨A, hA, h1, h2, hs⟩ := hw
  obtain ⟨B, hB⟩ : ∃ B, k.allocs.find? (fun A => A.base ≤ q ∧ q + 4 ≤ A.base + A.size) = some B :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨A, hA, by simp [h1, h2]⟩)
  have hBr := List.find?_some hB
  simp only [decide_eq_true_eq] at hBr
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hA
  obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hB)
  obtain rfl : b = a := by
    by_contra hne
    rcases h.admits.apart b a B A hb ha hne with h | h <;> omega
  rw [hb] at ha; cases ha
  choose! f hf using fun j hj => Option.isSome_iff_exists.1 (hs j hj)
  have e : k.word q = (f 0).val + 256 * ((f 1).val + 256 * ((f 2).val + 256 * (f 3).val)) := by
    unfold KLaunch.word
    rw [hB, Option.map_some, Option.getD_some]
    exact (congrArg List.sum (List.map_congr_left fun j hj => by rw [hf j (List.mem_range.1 hj), Option.map_some, Option.getD_some])).trans (digits_sum fun j => (f j).val)
  obtain ⟨d0, d1, d2, d3, d4⟩ := digits _ _ _ _ (f 0).isLt (f 1).isLt (f 2).isLt (f 3).isLt
  rw [← e] at d0 d1 d2 d3 d4
  refine ⟨⟨_, hA, h1, h2, fun j hj => ?_⟩, d4⟩
  rw [hf j hj, Option.map_some]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [d0]
  · rw [d1]
  · rw [d2]
  · rw [d3]

theorem ident_local (h : Contract k) {x : Nat} (hx : x < 65536) : (Local k (ident x) ↔ Local k x) ∧ (Local k x → ident x = x) := by
  have h1 := h.locals_; have h2 := h.experts_
  have : ident x = if x < 32768 then x else x + 4294901760 := by
    unfold ident ofInt toInt
    split <;> split <;> omega
  unfold Local
  rw [this]; split <;> constructor <;> omega

theorem packed_word (h : Setup k d) {i : Nat} (hi : i < tokens k) : k.Holds (Arr.packed.addr k + 4 * i) 4 (k.word (Arr.packed.addr k + 4 * i)) ∧ k.word (Arr.packed.addr k + 4 * i) < 2 ^ 32 := by
  apply word_holds h
  obtain ⟨A, hA, h1, h2, hs⟩ := h.host.packed
  refine ⟨A, hA, by omega, by omega, fun j hj => ?_⟩
  have := hs (4 * i + j) (by omega)
  rwa [show Arr.packed.addr k + 4 * i - A.base + j = Arr.packed.addr k - A.base + (4 * i + j) by omega]

theorem id_lt (h : Setup k d) {i : Nat} (hi : i < tokens k) : id_ k i < 65536 := by
  have := (packed_word h hi).2
  unfold id_; omega

section
variable {t : Thread k} {it q : Nat} (h : Setup k d) (B : Nat → List Nat) (hb : blk k t.1 it < blocks k)
include h hb

/-- An iteration's entries are the trace's. -/
theorem body_in : ∃ m, ∀ x ∈ bodyE k t.1 t.2 B it (blk k t.1 it) (Z t.1 it) m, x ∈ trace k t B :=
  trace_body (by rw [h.host.grid1]; have := h.host.blocks_pos; omega) hb

theorem clear_in (ht : t.2.val < experts k) : ∃ m, (⟨base it + 1, Z t.1 it, m, .act (.st (sh countVar t.1 t.2) 0) (B (base it + 1))⟩ : Entry) ∈ trace k t B := by
  obtain ⟨m, hm⟩ := body_in h B hb
  exact ⟨m, hm _ (by simp [bodyE, ht])⟩

theorem half_in (hq : q < 8) (hk : tk k t it q < tokens k) : ∃ m, (⟨base it + 3 + 2 * q, Z t.1 it + 1, m, .act (.ld 2 [half k (tk k t it q)]) (B (base it + 3 + 2 * q))⟩ : Entry) ∈ trace k t B := by
  obtain ⟨m, hm⟩ := body_in h B hb
  refine ⟨m + 1, hm _ ?_⟩
  simp only [bodyE, List.mem_append, List.mem_flatMap, List.mem_range]
  exact .inl (.inl (.inl (.inl (.inr ⟨q, hq, by rw [tickE, ite_eq_left hk]; exact List.mem_cons_self⟩))))

theorem tick_in (hq : q < 8) (hk : tk k t it q < tokens k) (hl : Local k (got k t.2 B it (blk k t.1 it) q).1) :
    ∃ m, (⟨base it + 4 + 2 * q, Z t.1 it + 1, m, .act (.atom (sh countVar t.1 (got k t.2 B it (blk k t.1 it) q).1) 1) (B (base it + 4 + 2 * q))⟩ : Entry) ∈ trace k t B := by
  obtain ⟨m, hm⟩ := body_in h B hb
  refine ⟨m + 1, hm _ ?_⟩
  simp only [bodyE, List.mem_append, List.mem_flatMap, List.mem_range]
  exact .inl (.inl (.inl (.inl (.inr ⟨q, hq, by rw [tickE, ite_eq_left hk, ite_eq_left hl]; simp⟩))))

theorem tally_in (ht : t.2.val < experts k) : ∃ m, (⟨base it + 20, Z t.1 it + 2, m, .act (.ld 4 [sh countVar t.1 t.2]) (B (base it + 20))⟩ : Entry) ∈ trace k t B ∧
    (⟨base it + 21, Z t.1 it + 2, m, .act (.atom (word k .counts (experts k + t.2)) (ans B (base it + 20) % 2 ^ 32)) (B (base it + 21))⟩ : Entry) ∈ trace k t B ∧
    (⟨base it + 22, Z t.1 it + 2, m, .act (.ld 4 [sh offsetVar t.1 t.2]) (B (base it + 22))⟩ : Entry) ∈ trace k t B ∧
    (⟨base it + 23, Z t.1 it + 2, m, .act (.st (sh tileVar t.1 t.2) ((ans B (base it + 22) + ans B (base it + 21)) % 2 ^ 32)) (B (base it + 23))⟩ : Entry) ∈ trace k t B := by
  obtain ⟨m, hm⟩ := body_in h B hb
  exact ⟨m + 2, hm _ (by simp [bodyE, tallyE, ht]), hm _ (by simp [bodyE, tallyE, ht]), hm _ (by simp [bodyE, tallyE, ht]), hm _ (by simp [bodyE, tallyE, ht])⟩

theorem seek_in (hq : q < 8) (hk : tk k t it q < tokens k) (hl : Local k (got k t.2 B it (blk k t.1 it) q).1) :
    ∃ m, (⟨base it + 25 + 2 * q, Z t.1 it + 3, m, .act (.ld 4 [sh tileVar t.1 (got k t.2 B it (blk k t.1 it) q).1]) (B (base it + 25 + 2 * q))⟩ : Entry) ∈ trace k t B := by
  obtain ⟨m, hm⟩ := body_in h B hb
  refine ⟨m + 3, hm _ ?_⟩
  simp only [bodyE, List.mem_append, List.mem_flatMap, List.mem_range]
  exact .inr ⟨q, hq, by rw [seekE, ite_eq_left hk, ite_eq_left hl]; exact List.mem_cons_self⟩
end

namespace World
variable (W : World k d runs G A ts F') {t t' : Thread k} {i i' it q : Nat}
include W

/-- **A thread is told its token's id.** -/
theorem half_told (hb : blk k t.1 it < blocks k) (hq : q < 8) (hk : tk k t it q < tokens k) (hg : (ts t)[i]? = some (.did (base it + 3 + 2 * q))) :
    ans (A t) (base it + 3 + 2 * q) = id_ k (tk k t it q) := by
  obtain ⟨m, hx⟩ := half_in W.set (A t) hb hq hk
  obtain ⟨e, v, he, hv, hacc⟩ := W.ran_ld hx rfl hg (j := 0) rfl
  obtain ⟨f, hf, hl⟩ := half_spec W.set hk
  obtain ⟨hw, hlt⟩ := packed_word W.set hk
  have := W.first (s := .gl .packed (tk k t it q)) (n := id_ k (tk k t it q)) he hv (fun l hl => mem_half W.set hk hl) (by rw [hf]; simp) (fun j l hj => ?_) (id_lt W.set hk) fun t2 i2 fp2 o2 hu => at_packed hu
  · rwa [ans, List.headD_eq_head?_getD, List.head?_eq_getElem?, ← List.getD_eq_getElem?_getD]
  · rw [hf, List.getElem?_map] at hj
    obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.1 hj
    obtain ⟨hj4, rfl⟩ := List.getElem?_eq_some_iff.1 hj'
    simp only [List.length_range] at hj4
    rw [List.getElem_range, KLaunch.Holds.init W.set.admits hw (j := 2 + j) (by omega) (by rw [← Nat.add_assoc]; exact hl _ hj4)]
    unfold id_
    congr 1
    rw [Nat.pow_add, Nat.div_div_eq_div_mul]

/-- The expert that a thread takes its token for. -/
theorem ex_eq (hb : blk k t.1 it < blocks k) (hq : q < 8) (hk : tk k t it q < tokens k) (hg : (ts t)[i]? = some (.did (base it + 3 + 2 * q))) :
    (Local k (ex k A t it q) ↔ Local k (id_ k (tk k t it q))) ∧ (Local k (id_ k (tk k t it q)) → ex k A t it q = id_ k (tk k t it q)) := by
  have : ex k A t it q = ident (id_ k (tk k t it q)) := by
    rw [← W.half_told hb hq hk hg]; simp only [ex, got]; rw [ite_eq_left hk]
  rw [this]; exact ident_local W.set.host (id_lt W.set hk)
end World
#print axioms World.ex_eq
end Lachesis.Llama4Routing

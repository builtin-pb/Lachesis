import Proofs.Snapshot.Sampling.Exact

/-!
# A random number draws one token

A round's number fixes its target, the target the token its scan picks (`passed_one`), and a rejected token the next interval. So whatever the
numbers, the kernel's algorithm writes one token (`Fine.once`, `Fine.one_token`).
-/
namespace Lachesis.Samp
open Targets.FiTopkToppSampling Lachesis.Float

section
variable {P : Nat → Nat} {n x u i : Nat} {S : Finset Nat} {f : Nat → Bool}

theorem last_one (small : ∀ j ∈ over P x S, j < 2 ^ 31) : ∃ v, ∀ v', Last P x S v' ↔ v' = v := by
  suffices ∃ v, Last P x S v by
    obtain ⟨v, h⟩ := this
    refine ⟨v, fun v' => ⟨fun h' => ?_, fun e => e ▸ h⟩⟩
    have a := h.2.2 small
    have a' := h'.2.2 small
    rcases h.2.1 with rfl | hv <;> rcases h'.2.1 with rfl | hv'
    · rfl
    · have := (a _ hv').1; omega
    · have := (a' _ hv).1; omega
    · exact (a _ hv').2.antisymm (a' _ hv).2
  rcases (over P x S).eq_empty_or_nonempty with e | ne
  · exact ⟨2 ^ 32 - 1, by omega, .inl rfl, fun _ j hj => by rw [e] at hj; cases hj⟩
  · have h := Finset.max'_mem _ ne
    exact ⟨_, (small _ h).trans (by omega), .inr h, fun _ j hj => ⟨small _ h, Finset.le_max' _ j hj⟩⟩

theorem first_one (top : ∀ j ∈ chunk i, f j = true → j < n) : ∃ v, ∀ v', First f i n v' ↔ v' = v := by
  suffices ∃ v, First f i n v by
    obtain ⟨v, h⟩ := this
    refine ⟨v, fun v' => ⟨fun h' => ?_, fun e => e ▸ h⟩⟩
    rcases h with ⟨rfl, no⟩ | ⟨⟨hv, fv⟩, least⟩ <;> rcases h' with ⟨rfl, no'⟩ | ⟨⟨hv', fv'⟩, least'⟩
    · rfl
    · rw [no _ hv'] at fv'; cases fv'
    · rw [no' _ hv] at fv; cases fv
    · rcases lt_trichotomy v' v with lt | rfl | lt
      · rw [least _ hv' lt] at fv'; cases fv'
      · rfl
      · rw [least' _ hv lt] at fv; cases fv
  by_cases any : ∃ j, j ∈ chunk i ∧ f j = true
  · classical
    exact ⟨Nat.find any, .inr ⟨Nat.find_spec any, fun j hj lt => by simpa [hj] using Nat.find_min any lt⟩⟩
  · exact ⟨n, .inl ⟨rfl, fun j hj => by simpa using fun h => any ⟨j, hj, h⟩⟩⟩

/-- **A scan has one outcome.** -/
theorem passed_one (small : n < 2 ^ 31) (hx : Pos x) (u : Nat) : ∃ s, ∀ s', Passed P n x u s' ↔ s' = s := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · exact ⟨none, fun s' => ⟨fun h => h.elim And.right fun ⟨j, _, _, h, _⟩ => absurd h (Nat.not_lt_zero _), fun h => .inl ⟨rfl, h⟩⟩⟩
  -- the last chunk read
  classical
  have any : ∃ j, Less u (chunkSum (row P n) x (j + 1)) = true ∨ n ≤ 4096 * (j + 1) := ⟨n, .inr (by omega)⟩
  have stop := Nat.find_spec any
  have before := fun i (h : i < Nat.find any) => Nat.find_min any h
  generalize Nat.find any = j at stop before
  have past : ∀ i < j, Less u (chunkSum (row P n) x (i + 1)) = false := fun i h => by simpa using (not_or.mp (before i h)).1
  have hj : 4096 * j < n := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · omega
    · have := (not_or.mp (before (j - 1) (by omega))).2; rw [Nat.sub_add_cancel h] at this; omega
  have ids : ∀ {i}, Less x (row P n i) = true → i < n := lt_of_less hx
  obtain ⟨b, hb⟩ := last_one (P := row P n) (x := x) (S := Finset.range (4096 * (j + 1))) fun i hi => (ids (Finset.mem_filter.mp hi).2).trans small
  obtain ⟨a₁, ha₁⟩ := first_one (f := fun i => Less u (running (row P n) x j i) && Less x (row P n i)) (i := j) (n := n) fun i _ h =>
    ids (Bool.and_eq_true_iff.mp h).2
  have word : ∃ a, ∀ a', (Less u (chunkSum (row P n) x (j + 1)) = false ∧ a' = n ∨ Less u (chunkSum (row P n) x (j + 1)) = true ∧
      First (fun i => Less u (running (row P n) x j i) && Less x (row P n i)) j n a') ↔ a' = a := by
    cases Less u (chunkSum (row P n) x (j + 1))
    · exact ⟨n, by simp⟩
    · exact ⟨a₁, by simpa using ha₁⟩
  obtain ⟨a, ha⟩ := word
  refine ⟨said n a b, fun s' => ⟨?_, fun h => .inr ⟨j, a, b, hj, past, stop, (ha a).mpr rfl, fun _ => (hb b).mpr rfl, h⟩⟩⟩
  rintro (⟨h, -⟩ | ⟨j', a', b', hj', past', stop', h, h', rfl⟩)
  · omega
  obtain rfl : j' = j := by
    rcases lt_trichotomy j' j with lt | rfl | lt
    · rcases stop' with h | h
      · rw [past _ lt] at h; cases h
      · omega
    · rfl
    · rcases stop with h | h
      · rw [past' _ lt] at h; cases h
      · omega
  obtain rfl := (ha a').mp h
  unfold said
  split
  · next e => rw [(hb b').mp (h' e)]
  · rfl

end

section
variable {P : Nat → Nat} {n k p m : Nat} {wt : Nat → Nat} {low high q r t : Nat} (unit : ∀ j < n, P j ≤ 0x3F800000)
  (W : Weights P n wt) (small : n < 2 ^ 31) (hm : n ≤ 4096 * m ∧ 4096 * m < n + 4096) (hp : 0x00800000 ≤ p ∧ p < 0x7F800000)
include unit W small hm hp

/-- **What a round does with number `r`**: it draws one candidate `y`; if `y` is kept it is written, else the next round has fewer candidates. -/
theorem Fine.once (F : Fine P n k p wt t (low, high, q)) (hk : 0 < k) (some_ : ∃ j < n, 0x00800000 ≤ P j) (hr : r < 2 ^ 32) :
    ∃ y u, y ∈ cands P n low ∧ Aim r q u ∧ Passed P n low u (some y) ∧
      (Kept P n k p (P y) (wt (P y)) ∧ (∀ rand, rand t = r → ∀ s, Drawn' P n k wt p rand t (low, high, q) s ↔ s = some y) ∨
        ¬Kept P n k p (P y) (wt (P y)) ∧ ∃ st, Fine P n k p wt (t + 1) st ∧ (cands P n st.1).card < (cands P n low).card ∧
          ∀ rand, rand t = r → ∀ s, Drawn' P n k wt p rand t (low, high, q) s ↔ Drawn' P n k wt p rand (t + 1) st s) := by
  have hl := F.low
  have hh := F.high
  have open_ := F.open_
  have one := F.one
  dsimp only at hl hh open_ one
  obtain ⟨u, ⟨-, aim⟩, -⟩ := target_of_gives r (F.size unit W small).1
  obtain ⟨s, only⟩ := passed_one (P := P) small hl u
  obtain ⟨y, -, rfl, hy, -⟩ := F.round unit W small hm hp hk some_ hr ((aim u).mpr rfl).target ((only _).mpr rfl)
  have same : ∀ {u' s'}, Aim r q u' → Passed P n low u' s' → s' = some y := fun h h' => by
    rw [(aim _).mp h] at h'; exact (only _).mp h'
  refine ⟨y, u, hy, (aim u).mpr rfl, (only _).mpr rfl, ?_⟩
  by_cases K : Kept P n k p (P y) (wt (P y))
  · refine .inl ⟨K, fun rand e s => ⟨fun h => ?_, fun h => ?_⟩⟩
    · cases h with
      | nothing T S => exact same (e ▸ T) S
      | kept T S _ => exact same (e ▸ T) S
      | last T S no _ _ => cases same (e ▸ T) S; exact absurd K no
      | again T S no _ _ _ => cases same (e ▸ T) S; exact absurd K no
    · rw [h]; exact .kept (e ▸ (aim u).mpr rfl) ((only _).mpr rfl) K
  -- the next interval
  obtain ⟨yn, gt⟩ := cands_mem.mp hy
  have word : P y < 2 ^ 32 := by have := unit y yn; omega
  obtain ⟨py, lt⟩ := less_pos hl word gt
  obtain ⟨mid, mids, pm, -⟩ := midpoint py hh (by omega) (by omega)
  have M := (mids mid).mpr rfl
  have G := F.next unit W hp word gt K M
  have closed := (less_iff G.low G.high).mpr G.open_
  refine .inr ⟨K, _, G, ?_, fun rand e s => ⟨fun h => ?_, fun h => .again (e ▸ (aim u).mpr rfl) ((only _).mpr rfl) K M closed h⟩⟩
  · refine Finset.card_lt_card ⟨?_, fun back => ?_⟩
    · exact cands_mono unit hl G.low (narrowed_above hl hh ((less_iff hl hh).mpr open_) word gt M).2.2.le
    · have low' : P y ≤ (narrowed P n k p (P y) high (wt (P y)) mid (wt mid)).1 := by
        unfold narrowed; split
        · exact le_rfl
        · next no =>
          by_contra less
          have xh : P y < high := by
            by_contra ge; exact K (Kept.mono unit W (.inr (by omega)) hh py (by omega) F.top)
          obtain ⟨m', only', -, ge, -⟩ := midpoint py hh (by omega) (by omega)
          rw [← (only' mid).mp M, min_eq_left xh.le] at ge
          exact less ge
      have := (less_iff G.low py).mp (cands_mem.mp (back hy)).2
      omega
  · cases h with
    | nothing T S => cases same (e ▸ T) S
    | kept T S yes => cases same (e ▸ T) S; exact absurd yes K
    | last T S _ M' no => cases same (e ▸ T) S; cases (mids _).mp M'; exact absurd closed no
    | again T S _ M' _ h => cases same (e ▸ T) S; cases (mids _).mp M'; exact h

/-- **Whatever the numbers, one token is written**, and it is a kept one. -/
theorem Fine.one_token {rand : Nat → Nat} (hk : 0 < k) (some_ : ∃ j < n, 0x00800000 ≤ P j) (bits : ∀ t, rand t < 2 ^ 32) {st : Nat × Nat × Nat}
    (F : Fine P n k p wt t st) : ∃ y ∈ cands P n 0, Kept P n k p (P y) (wt (P y)) ∧ ∀ s, Drawn' P n k wt p rand t st s ↔ s = some y := by
  induction h : (cands P n st.1).card using Nat.strong_induction_on generalizing t st with
  | _ c ih =>
  obtain ⟨low, high, q⟩ := st
  obtain ⟨y, -, hy, -, -, ⟨K, w⟩ | ⟨-, st, G, less, w⟩⟩ := F.once unit W small hm hp hk some_ (bits t)
  · exact ⟨y, cands_mono unit .zero F.low (Nat.zero_le _) hy, K, w rand rfl⟩
  · obtain ⟨y, hy, K, h'⟩ := ih _ (h ▸ less) G rfl
    exact ⟨y, hy, K, fun s => (w rand rfl s).trans (h' s)⟩

end

end Lachesis.Samp

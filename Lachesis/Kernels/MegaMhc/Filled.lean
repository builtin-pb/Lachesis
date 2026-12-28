import Kernels.MegaMhc.Twins

/-! # Which arrivals there are

A phase of an mbarrier is full once each thread that holds a seat there has arrived often enough (`Ways.filled`). A full phase rests on earlier ones, and so on an arrival of the elected lane of any warp that waits for it (`Ways.chase`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec Exec.Ring

set_option maxRecDepth 100000

private theorem seats_all : (words.all fun x => (List.range (count x)).all fun p => bif Nat.ble 227456 x && Nat.blt x 227488 then (List.range 24).any fun w => holds x w false && holds x w true && Nat.beq (w % 4) (p / 32) else (List.range 24).any fun w => holds x w true && Nat.beq (seat x w 0) p) = true := by decide +kernel
private theorem late_all : (words.all fun x => Nat.ble (late x) 1 && words.contains (prior x) && (List.range 24).all fun w => !waits x w || (let y := (back x w).1; let d := (back x w).2
    words.contains y && holds y w true && (Nat.beq y x && Nat.beq d 0 || Nat.beq y (prior x) && Nat.beq d (1 - late x) || Nat.beq y (prior (prior x)) && Nat.beq d (2 - late x - late (prior x))) &&
    (!Nat.beq x 227600 || Nat.beq y 227600))) = true := by decide +kernel

theorem back_ok {x w : Nat} (hx : x ∈ words) (hw : w < 24) (hww : waits x w = true) : (back x w).1 ∈ words ∧ holds (back x w).1 w true = true ∧ (x = 227600 → (back x w).1 = 227600) := by
  have h1 := List.all_eq_true.1 late_all x hx
  rw [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.2 w (List.mem_range.2 hw)
  simp only [hww, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, List.contains_iff_mem] at h2
  exact ⟨h2.1.1.1, h2.1.1.2, fun e => h2.2.resolve_left (by rw [e]; decide)⟩
theorem Cnt.step_cases (x : Nat) (s : Cnt) (m : Mark) : (s.step x m).a = s.a ∧ (s.step x m).c = s.c ∨
    m.a = x ∧ (m.k.ends = true ∧ (s.step x m).a = s.a + 1 ∧ (s.step x m).c = 0 ∨ ∃ b, m.k = .cp b ∧ (s.step x m).a = s.a ∧ (s.step x m).c = s.c + 1) := by
  unfold step
  cases e : Nat.beq m.a x with
  | false => exact .inl ⟨rfl, rfl⟩
  | true =>
    have ex := Nat.eq_of_beq_eq_true e
    cases hk : m.k with
    | init => exact .inl ⟨rfl, rfl⟩
    | arr => exact .inr ⟨ex, .inl ⟨rfl, rfl, rfl⟩⟩
    | com => exact .inr ⟨ex, .inl ⟨rfl, rfl, rfl⟩⟩
    | cp b => exact .inr ⟨ex, .inr ⟨b, rfl, rfl, rfl⟩⟩
    | hop b => left; simp only [Bool.cond_true]; cases (Nat.beq (s.h % 2) 0 == b) <;> exact ⟨rfl, rfl⟩

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X) {u v : Threads S}

/-- Each arrival that a thread has made is one mark's. -/
theorem arr_back {x n : Nat} : ∀ {i : Nat}, n < W.arrs u x i → ∃ i' < i, ∃ m, W.Marks u i' m ∧ m.a = x ∧ m.k.ends = true ∧ W.arrs u x i' = n
  | 0, h => by cases h
  | i + 1, h => by
    by_cases h1 : n < W.arrs u x i
    · obtain ⟨i', h2, h3⟩ := arr_back h1; exact ⟨i', by omega, h3⟩
    unfold arrs at h h1
    rcases W.cnt_step u x i with h2 | ⟨m, h2, h3⟩
    · rw [h2] at h; omega
    · rw [h3] at h
      rcases Cnt.step_cases x (W.cnt u x i) m with ⟨e, -⟩ | ⟨e, ⟨e1, e2, -⟩ | ⟨b, -, e2, -⟩⟩
      · omega
      · exact ⟨i, Nat.lt_succ_self i, m, h2, e, e1, by unfold arrs; omega⟩
      · omega
theorem arr_next {i : Nat} {m : Mark} (h : W.Marks u i m) (hk : m.k.ends = true) : W.arrs u m.a (i + 1) = W.arrs u m.a i + 1 := by
  unfold arrs; rw [W.cnt_at u h]; unfold Cnt.step; rw [Nat.beq_refl, Bool.cond_true]
  cases e : m.k <;> rw [e] at hk <;> first | rfl | cases hk
/-- And each copy since its last arrival. -/
theorem cp_back {x n : Nat} : ∀ {i : Nat}, n < (W.cnt u x i).c → ∃ i' < i, ∃ m b, W.Marks u i' m ∧ m.a = x ∧ m.k = .cp b ∧ (W.cnt u x i').c = n ∧ W.arrs u x i' = W.arrs u x i
  | 0, h => by cases h
  | i + 1, h => by
    rcases W.cnt_step u x i with h2 | ⟨m, h2, h3⟩
    · rw [h2] at h
      obtain ⟨i', h4, h5⟩ := cp_back h; exact ⟨i', by omega, by unfold arrs at *; rwa [h2]⟩
    · have back : (W.cnt u x (i + 1)).a = (W.cnt u x i).a → n < (W.cnt u x i).c → ∃ i' < i + 1, ∃ m b, W.Marks u i' m ∧ m.a = x ∧ m.k = .cp b ∧ (W.cnt u x i').c = n ∧ W.arrs u x i' = W.arrs u x (i + 1) := fun e h => by
        obtain ⟨i', h4, h5⟩ := cp_back h
        exact ⟨i', by omega, by unfold arrs at *; rwa [e]⟩
      rw [h3] at h back
      rcases Cnt.step_cases x (W.cnt u x i) m with ⟨e, e'⟩ | ⟨e, ⟨e1, -, e2⟩ | ⟨b, e1, e2, e3⟩⟩
      · exact back e (by omega)
      · omega
      · by_cases h4 : n < (W.cnt u x i).c
        · exact back e2 h4
        · exact ⟨i, Nat.lt_succ_self i, m, b, h2, e, e1, by omega, by unfold arrs; rw [h3]; exact e2.symm⟩

theorem seat_in {x n : Nat} (hx : x ∈ words) {i : Nat} (hi : i ≤ (X.all u).length) (hh : X.Here u i) (hn : n < W.arrs u x i) :
    (∃ a, W.ringP.arr ⟨u.1, u.2.1.val, x⟩ n (seat x (W.who u).w (W.who u).l) a) ∧ ∀ c < (parts x).length, ∃ a, W.ringP.arr ⟨u.1, u.2.1.val, x⟩ n (count x + c) a := by
  obtain ⟨i', h1, m, h2, rfl, h3, h4⟩ := W.arr_back hn
  have hb : m.k.brings = true := by cases e : m.k <;> rw [e] at h3 <;> first | rfl | cases h3
  constructor
  · obtain ⟨a, ha⟩ := W.does u h2 (by omega) (hh.mono (by omega))
    exact ⟨a, u, i', m, rfl, rfl, rfl, h2, hb, h4.symm, by unfold seatOf; cases e : m.k <;> rw [e] at h3 <;> first | rfl | (cases h3; done), ha⟩
  · intro c hc
    rw [← W.copied h2 h3] at hc
    obtain ⟨i'', g1, m', b, g2, g3, g4, g5, g6⟩ := W.cp_back hc
    obtain ⟨a, ha⟩ := W.does u g2 (by omega) (hh.mono (by omega))
    exact ⟨a, u, i'', m', rfl, rfl, g3, g2, by rw [g4]; rfl, (g6.trans h4).symm, by unfold seatOf; rw [g4, g3]; simp only; rw [g5], ha⟩

/-- **A phase is full** if all who hold a seat at the word have arrived more often. -/
theorem filled {κ : Fin S.launches.length} {b : Fin S.launches[κ].ℓ.nctas} {x n : Nat} (hx : x ∈ words)
    (h : ∀ v : Threads S, v.1 = κ → v.2.1.val = b.val → holds x (W.who v).w (W.who v).el = true → ∃ i ≤ (X.all v).length, X.Here v i ∧ n < W.arrs v x i) : W.ringP.Filled ⟨κ, b.val, x⟩ n := by
  have reach : ∀ p < count x, ∃ v : Threads S, v.1 = κ ∧ v.2.1.val = b.val ∧ holds x (W.who v).w (W.who v).el = true ∧ seat x (W.who v).w (W.who v).l = p := fun p hp => by
    have := List.all_eq_true.1 (List.all_eq_true.1 seats_all x hx) p (List.mem_range.2 hp)
    cases hA : (Nat.ble 227456 x && Nat.blt x 227488) with
    | true =>
      rw [hA, Bool.cond_true] at this
      obtain ⟨w, h1, h2⟩ := List.any_eq_true.1 this
      simp only [Bool.and_eq_true, Nat.beq_eq] at h2
      have h1 := List.mem_range.1 h1
      have hn : S.launches[κ].ℓ.nthreads = 768 := (X.setup κ).nthreads
      have hl : p % 32 < 32 := Nat.mod_lt _ (by decide)
      let v : Threads S := ⟨κ, b, ⟨32 * w + p % 32, by rw [hn]; omega⟩⟩
      have hw : (W.who v).w = w := by rw [W.isW]; change (32 * w + p % 32) / 32 = w; omega
      have hll : (W.who v).l = p % 32 := by rw [W.isL]; change (32 * w + p % 32) % 32 = _; omega
      refine ⟨v, rfl, rfl, ?_, ?_⟩
      · rw [hw]; cases (W.who v).el <;> [exact h2.1.1; exact h2.1.2]
      · rw [seat_a hA, hw, hll]; omega
    | false =>
      rw [hA, Bool.cond_false] at this
      obtain ⟨w, h1, h2⟩ := List.any_eq_true.1 this
      simp only [Bool.and_eq_true, Nat.beq_eq] at h2
      obtain ⟨v, g1, g2, g3, g4⟩ := W.maker_there b (List.mem_range.1 h1)
      exact ⟨v, g1, g2, by rw [g3, g4]; exact h2.1, by rw [seat_b hA, g3]; exact h2.2⟩
  intro p hp
  have hp : p < count x + (parts x).length := hp
  by_cases h1 : p < count x
  · obtain ⟨v, rfl, g2, g3, rfl⟩ := reach p h1
    obtain ⟨i, h2, h3, h4⟩ := h v rfl g2 g3
    rw [← g2]; exact (W.seat_in hx h2 h3 h4).1
  · obtain ⟨v, rfl, g2, g3, -⟩ := reach 0 (parts_fine hx).1
    obtain ⟨i, h2, h3, h4⟩ := h v rfl g2 g3
    obtain ⟨a, ha⟩ := (W.seat_in hx h2 h3 h4).2 (p - count x) (by omega)
    exact ⟨a, by rw [← g2, show p = count x + (p - count x) by omega]; exact ha⟩

/-- **A full phase of a word rests on an arrival of each warp that waits for it.** -/
theorem chase {κ : Fin S.launches.length} {c x n w : Nat} (hx : x ∈ words) (hw : w < 24) (hww : waits x w = true) (F : W.ringP.Filled ⟨κ, c, x⟩ n) (hd : (back x w).2 ≤ n) {p : Nat} (hp : p < count (back x w).1) :
    ∃ a, W.ringP.arr ⟨κ, c, (back x w).1⟩ (n - (back x w).2) p a := by
  have h1 := List.all_eq_true.1 late_all x hx
  simp only [Bool.and_eq_true, Nat.ble_eq, List.contains_iff_mem] at h1
  obtain ⟨⟨h0, hp1⟩, h1⟩ := h1
  have h2 := List.all_eq_true.1 h1 w (List.mem_range.2 hw)
  simp only [hww, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h2
  obtain ⟨⟨-, h3⟩, -⟩ := h2
  have h4 := List.all_eq_true.1 late_all _ hp1
  simp only [Bool.and_eq_true, Nat.ble_eq] at h4
  have h4 := h4.1.1
  have one : ∀ {x n p0 : Nat} {a : X.E}, W.ringP.arr ⟨κ, c, x⟩ n p0 a → 0 < n + late x → ∀ j < n + late x, ∀ p < count (prior x), ∃ a, W.ringP.arr ⟨κ, c, prior x⟩ j p a := fun {x n p0 a} ha h0 j hj p hp => by
    obtain ⟨q, hq, -⟩ := W.up ha h0
    obtain ⟨a, ha, -⟩ := W.begun.heard hq hj (p := p) (by change p < count (prior x) + _; omega)
    exact ⟨a, ha⟩
  obtain ⟨a0, ha0⟩ := F 0 (by change 0 < count x + _; have := (parts_fine hx).1; omega)
  rcases h3 with (⟨e, e'⟩ | ⟨e, e'⟩) | ⟨e, e'⟩
  · rw [e, e']; rw [e] at hp
    exact F p (by change p < count x + _; omega)
  · rw [e'] at hd ⊢; rw [e] at hp ⊢
    exact one ha0 (by omega) _ (by omega) p hp
  · rw [e'] at hd ⊢; rw [e] at hp ⊢
    obtain ⟨a1, ha1⟩ := one ha0 (by omega) (n + late x - 1) (by omega) 0 (parts_fine hp1).1
    exact one ha1 (by omega) _ (by omega) p hp
end Ways
end Lachesis.MegaMhc

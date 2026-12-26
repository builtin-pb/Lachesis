import Kernels.FA4Causal.CellsUse

/-! # From the products to the lanes and back -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

section
variable {c : Nat} {Wo : World} {w l t t1 j j1 u n : Nat}

/-- Blocks of keys in order: the tile and the part of the second, of one that has a commit. -/
theorem K_le2 (h : Wo.K k q c t + j ≤ Wo.K k q c t1 + j1) (hj : j1 < Wo.n k q c t1) : t < t1 ∨ t = t1 ∧ j ≤ j1 := by
  rcases Nat.lt_trichotomy t t1 with h1 | rfl | h1
  · exact .inl h1
  · exact .inr ⟨rfl, by omega⟩
  · have := K_le (k := k) (q := q) (c := c) (W := Wo) h1; omega

/-- The scores of a block of keys come before its commit; a block's sums before that of the next block's scores, and before the tile's last. -/
theorem score_due {pl : Place} (hj : j < Wo.n k q c t) (hn : n < 8) (hu : u < 2) (h : Arrives_ k q c Wo w l (.sc u) (Wo.K k q c t + j) 0 pl) : t + 1 < pl.1 ∨ t + 1 = pl.1 ∧ (j < pl.2.1 ∨ j = pl.2.1 ∧ sAt j u + n < pl.2.2) := by
  generalize hm : Wo.K k q c t + j = m at h
  cases h with
  | sc hw hl ht hj1 hu1 =>
    obtain ⟨rfl, rfl⟩ := K_eq hm hj hj1
    refine .inr ⟨rfl, .inr ⟨rfl, ?_⟩⟩
    unfold sAt; dsimp only; split_ifs <;> omega
theorem sum_due {pl : Place} {m : Nat} (h1 : 1 ≤ j) (hn : n < 16) (hu : u < 2) (hm : Wo.K k q c t + j ≤ m) (h : Arrives_ k q c Wo w l (.sc u) m 0 pl) : t + 1 < pl.1 ∨ t + 1 = pl.1 ∧ (j < pl.2.1 ∨ j = pl.2.1 ∧ mAt k q c Wo t j u + n < pl.2.2) := by
  cases h with
  | @sc t2 j2 _ hw hl ht hj1 hu1 =>
    rcases K_le2 hm hj1 with h | ⟨rfl, h⟩
    · exact .inl (by dsimp only; omega)
    · refine .inr ⟨rfl, ?_⟩
      dsimp only
      unfold mAt
      rcases Nat.lt_or_eq_of_le h with h | rfl
      · exact .inl h
      · refine .inr ⟨rfl, ?_⟩; rw [ite_eq_left hj1, ite_eq_right (by omega)]; omega
theorem sums_due {pl : Place} (hj : j ≤ Wo.n k q c t) (hn : n < 16) (hu : u < 2) (h : Arrives_ k q c Wo w l (.sd u) t 0 pl) : t + 1 < pl.1 ∨ t + 1 = pl.1 ∧ (j < pl.2.1 ∨ j = pl.2.1 ∧ mAt k q c Wo t j u + n < pl.2.2) := by
  cases h with
  | sd hw hl ht hu1 =>
    refine .inr ⟨rfl, ?_⟩
    dsimp only
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · exact .inl h
    · refine .inr ⟨rfl, ?_⟩; unfold mAt; rw [ite_eq_right (by omega)]; omega
theorem scores_due {pl : Place} (hj : j < Wo.n k q c t) (h : Arrives_ k q c Wo w l (.sd u) t 0 pl) {s : Nat} : t + 1 < pl.1 ∨ t + 1 = pl.1 ∧ (j < pl.2.1 ∨ j = pl.2.1 ∧ s < pl.2.2) := by
  cases h with
  | sd hw hl ht hu1 => exact .inr ⟨rfl, .inl hj⟩

/-- The waits before the sums' products: for the probabilities, but for the last quarter, and for that; a fence behind each. -/
theorem weigh_in (hw : w = 12) (ht : t < Wo.T) (h1 : 1 ≤ j) (hj : j ≤ Wo.n k q c t) (hu : u < 2) :
    Waits_ k q c Wo w l (.rd u) (Wo.K k q c t + j) ⟨t + 1, j, mAt k q c Wo t j u, .wait (ready u) (odd (Wo.K k q c t + j))⟩ ∧ (⟨t + 1, j, mAt k q c Wo t j u + 1, .fence .tcAfter⟩ : Entry) ∈ prog k q c Wo w l ∧
    Waits_ k q c Wo w l (.tl u) (Wo.K k q c t + j) ⟨t + 1, j, mAt k q c Wo t j u + 12, .wait (tail_ u) (odd (Wo.K k q c t + j))⟩ ∧ (⟨t + 1, j, mAt k q c Wo t j u + 13, .fence .tcAfter⟩ : Entry) ∈ prog k q c Wo w l := by
  have r1 := Waits_.rd (l := l) hw ht h1 hj hu
  have r2 := Waits_.tl (l := l) hw ht h1 hj hu
  refine ⟨r1, ?_, by rw [show mAt k q c Wo t j u + 12 = if j < Wo.n k q c t then 14 + 32 * u else 18 + 20 * u by unfold mAt; split_ifs <;> omega]; exact r2, ?_⟩
  · rcases Nat.lt_or_eq_of_le hj with h | rfl
    · refine in12 hw ht (.inl ⟨j, h, ?_⟩)
      unfold part12; dsimp only; rw [ite_eq_right (by omega)]
      unfold mAt weigh; rw [ite_eq_left h]
      interval_cases u <;> mm
    · refine in12 hw ht (.inr fun m => ?_)
      rw [show mAt k q c Wo t (Wo.n k q c t) u = 6 + 20 * u by unfold mAt; rw [ite_eq_right (Nat.lt_irrefl _)]]
      unfold step12 weigh; dsimp only
      interval_cases u <;> mm
  · rcases Nat.lt_or_eq_of_le hj with h | rfl
    · refine in12 hw ht (.inl ⟨j, h, ?_⟩)
      unfold part12; dsimp only; rw [ite_eq_right (by omega)]
      unfold mAt weigh; rw [ite_eq_left h]
      interval_cases u <;> mm
    · refine in12 hw ht (.inr fun m => ?_)
      rw [show mAt k q c Wo t (Wo.n k q c t) u = 6 + 20 * u by unfold mAt; rw [ite_eq_right (Nat.lt_irrefl _)]]
      unfold step12 weigh; dsimp only
      interval_cases u <;> mm

/-- The softmax lanes' fences and waits for their own. -/
theorem soft_in (hw : w < 8) (ht : t < Wo.T) (hj : j < Wo.n k q c t) : ∃ p1 p2 p3 p4, (⟨t + 1, j, 2, .fence .tcAfter⟩ : Entry) ∈ prog k q c Wo w l ∧ (⟨t + 1, j, 12, .tcwait p1 true⟩ : Entry) ∈ prog k q c Wo w l ∧ (⟨t + 1, j, 13, .fence .tcBefore⟩ : Entry) ∈ prog k q c Wo w l ∧
    (⟨t + 1, j, 16, .tcwait p2 true⟩ : Entry) ∈ prog k q c Wo w l ∧ (⟨t + 1, j, 17, .tcwait p3 false⟩ : Entry) ∈ prog k q c Wo w l ∧ (⟨t + 1, j, 18, .fence .tcBefore⟩ : Entry) ∈ prog k q c Wo w l ∧ (⟨t + 1, j, 19, .wbar p4⟩ : Entry) ∈ prog k q c Wo w l := by
  have key : ∀ v p, (∀ x ∈ soft Wo w l t j (Wo.K k q c t + j) v p, x ∈ prog k q c Wo w l) → ∃ p1 p2 p3 p4, (⟨t + 1, j, 2, .fence .tcAfter⟩ : Entry) ∈ prog k q c Wo w l ∧ (⟨t + 1, j, 12, .tcwait p1 true⟩ : Entry) ∈ prog k q c Wo w l ∧ (⟨t + 1, j, 13, .fence .tcBefore⟩ : Entry) ∈ prog k q c Wo w l ∧
    (⟨t + 1, j, 16, .tcwait p2 true⟩ : Entry) ∈ prog k q c Wo w l ∧ (⟨t + 1, j, 17, .tcwait p3 false⟩ : Entry) ∈ prog k q c Wo w l ∧ (⟨t + 1, j, 18, .fence .tcBefore⟩ : Entry) ∈ prog k q c Wo w l ∧ (⟨t + 1, j, 19, .wbar p4⟩ : Entry) ∈ prog k q c Wo w l := by
    intro v p h
    refine ⟨p 8, p 10, p 11, p 12, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_⟩ <;> unfold soft <;> dsimp only <;> mm
  have hin := fun (x : Entry) (h : x ∈ part0 k q c Wo w l t j) => in0 (l := l) hw ht (x := x) (.inl ⟨j, hj, h⟩)
  unfold part0 at hin; dsimp only at hin
  by_cases h0 : j = 0
  · subst h0
    simp only [↓reduceIte] at hin
    exact key _ _ fun x hx => hin x (.tail _ hx)
  · rw [ite_eq_right h0] at hin
    exact key _ _ hin

/-- What stands around the last loads of a tile's sums. -/
theorem out_in (hw : 8 ≤ w ∧ w < 12) (ht : t < Wo.T) (hu : u < 2) : ∃ p, (⟨t + 1, Wo.n k q c t, 50 * u + 5, .fence .tcAfter⟩ : Entry) ∈ prog k q c Wo w l ∧ (⟨t + 1, Wo.n k q c t, 50 * u + 41, .tcwait p false⟩ : Entry) ∈ prog k q c Wo w l ∧ (⟨t + 1, Wo.n k q c t, 50 * u + 42, .fence .tcBefore⟩ : Entry) ∈ prog k q c Wo w l := by
  interval_cases u
  · refine ⟨5386, in8 hw ht (.inr (.inl ?_)), in8 hw ht (.inr (.inl ?_)), in8 hw ht (.inr (.inl ?_))⟩ <;> unfold layOut <;> dsimp only <;> mm
  · refine ⟨5743, in8 hw ht (.inr (.inr (.inl ?_))), in8 hw ht (.inr (.inr (.inl ?_))), in8 hw ht (.inr (.inr (.inl ?_)))⟩ <;> unfold layOut <;> dsimp only <;> mm
theorem again_in (hw : 8 ≤ w ∧ w < 12) (ht : t < Wo.T) (h1 : 1 ≤ j) (hj : j < Wo.n k q c t) (hu : u < 2) : (⟨t + 1, j, 50 * u + 27, .fence .tcBefore⟩ : Entry) ∈ prog k q c Wo w l := by
  refine in8 hw ht (.inl ⟨j, hj, fun m => ?_⟩)
  unfold part8 scale_; dsimp only; rw [ite_eq_right (by omega)]
  interval_cases u <;> mm
end

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' m n p c g h t1 : Nat} {x x' : Item} {rc : Rec} {e e' i0 i1 a b : E} {y y' : Ev Loc} {en en' : Entry} {op op' : AsyncOp} {b1 b2 : Access Loc E .unit}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k q runs P ts F' H
set_option quotPrecheck false in
local notation "Pr" t => prog k q (Fin.val (Prod.fst t)) (wld runs t) (wp t) (ln t)
set_option quotPrecheck false in
local notation "K_ " t => World.K k q (Fin.val (Prod.fst t)) (wld runs t)
set_option quotPrecheck false in
local notation "n_ " t => World.n k q (Fin.val (Prod.fst t)) (wld runs t)

omit W in
theorem wld_eq (h : u.1 = t.1) : wld runs u = wld runs t := by unfold wld; rw [h]

/-- What a lane or a leading lane issues after a wait and a fence comes after each arrival that the wait asked for. -/
theorem wait_in {wd : Wd} (hk : (∃ s, wd = .rd s) ∨ (∃ s, wd = .tl s) ∨ ∃ s, wd = .bar s) (hen : Waits_ k q t.1 (wld runs t) (wp t) (ln t) wd m en) {a3 : Nat} (hf : (⟨en.t, en.j, a3, .fence .tcAfter⟩ : Entry) ∈ Pr t) (h1 : en.s < a3)
    (D' : Doo t x' i' 0 (.issue op) i1) (hc : op.tcgen05 = true) (h2 : (⟨en.t, en.j, a3, .fence .tcAfter⟩ : Entry).lt x'.toEntry) (hn : n < m) (hp : p < wd.mode.slots) :
    ∃ (v : Thread k) (xa : Item) (ia : Nat) (ya : Ev Loc) (a : E), v.1 = t.1 ∧ Arrives_ k q t.1 (wld runs t) (wp v) (ln v) wd n p xa.place ∧ Doo v xa ia wd.stA ya a ∧ tcEv ya = false ∧ H.BasePath a i1 := by
  have h3 : en.lt x'.toEntry := by unfold Entry.lt at h2 ⊢; dsimp only at h2 ⊢; omega
  obtain ⟨xw, iw, yw, b, rfl, hi, Dw, htc⟩ := W.waited D' hen h3
  obtain ⟨v, xa, ia, ya, a, hv, hs, Da, hy, hpa⟩ := W.came_by hk hen Dw hn hp
  rw [show wld runs v = wld runs t from wld_eq hv, hv] at hs
  exact ⟨v, xa, ia, ya, a, hv, hs, Da, hy, hpa.trans (W.into_work Dw (Dw.tc.symm.trans htc) D' hc hf (.inr ⟨rfl, .inr ⟨rfl, h1⟩⟩) h2)⟩

/-- The leading lane's work at a place behind the wait for a block's probabilities, or their last quarter: it comes after the lane that has the seat, at that block. -/
theorem from_lane (hu : h < 2) {b' : Bool} (hen : Waits_ k q t.1 (wld runs t) (wp t) (ln t) (if b' then .tl h else .rd h) m en) {a3 : Nat} (hf : (⟨en.t, en.j, a3, .fence .tcAfter⟩ : Entry) ∈ Pr t) (h1 : en.s < a3)
    (D' : Doo t x' i' 0 (.issue op) i1) (hc : op.tcgen05 = true) (h2 : (⟨en.t, en.j, a3, .fence .tcAfter⟩ : Entry).lt x'.toEntry) (hu1 : u.1 = t.1) (hw : wp u < 8 ∧ wp u / 4 = h) (hj : j < (n_ t) t1) (hn : (K_ t) t1 + j < m) :
    ∃ (v : Thread k) (xa : Item) (ia : Nat) (ya : Ev Loc) (a : E), v.1 = t.1 ∧ wp v = wp u ∧ (b' = false → v = u) ∧ xa.place = (t1 + 1, j, if b' then 22 else 14) ∧ Doo v xa ia 0 ya a ∧ tcEv ya = false ∧ H.BasePath a i1 := by
  have hl : ln u < 32 := Nat.mod_lt _ (by decide)
  cases b' with
  | true =>
    obtain ⟨v, xa, ia, ya, a, hv, hs, Da, hy, hp⟩ := W.wait_in (.inr (.inl ⟨h, rfl⟩)) hen hf h1 D' hc h2 hn (p := wp u % 4) (by change _ < 4; omega)
    refine ⟨v, xa, ia, ya, a, hv, ?_⟩
    generalize hP : xa.place = pl at hs
    generalize hN : (K_ t) t1 + j = N at hs
    generalize hS : wp u % 4 = S at hs
    generalize hU : h = U at hs
    cases hs with
    | tl hw1 hl1 ht1 hj1 =>
      obtain ⟨rfl, rfl⟩ := K_eq hN hj hj1
      exact ⟨by omega, nofun, rfl, Da, hy, hp⟩
  | false =>
    obtain ⟨v, xa, ia, ya, a, hv, hs, Da, hy, hp⟩ := W.wait_in (.inl ⟨h, rfl⟩) hen hf h1 D' hc h2 hn (p := 32 * (wp u % 4) + ln u) (by change _ < 256; omega)
    refine ⟨v, xa, ia, ya, a, hv, ?_⟩
    generalize hP : xa.place = pl at hs
    generalize hN : (K_ t) t1 + j = N at hs
    generalize hS : 32 * (wp u % 4) + ln u = S at hs
    generalize hU : h = U at hs
    have hl2 : ln v < 32 := Nat.mod_lt _ (by decide)
    cases hs with
    | rd hw1 ht1 hj1 =>
      obtain ⟨rfl, rfl⟩ := K_eq hN hj hj1
      exact ⟨by omega, fun _ => thr_ext (congrArg Fin.val (hv.trans hu1.symm)) (by omega) (by omega), rfl, Da, hy, hp⟩
    | rd0 hw1 hu1 => omega
    | rd' hw1 ht1 h1 hj1 hu1 => omega

/-- The same of the lanes that scale the sums and lay them out. -/
theorem from_lane8 (hu : h < 2) (hen : Waits_ k q t.1 (wld runs t) (wp t) (ln t) (.rd h) m en) {a3 : Nat} (hf : (⟨en.t, en.j, a3, .fence .tcAfter⟩ : Entry) ∈ Pr t) (h1 : en.s < a3)
    (D' : Doo t x' i' 0 (.issue op) i1) (hc : op.tcgen05 = true) (h2 : (⟨en.t, en.j, a3, .fence .tcAfter⟩ : Entry).lt x'.toEntry) (hu1 : u.1 = t.1) (hw : 8 ≤ wp u ∧ wp u < 12) (h0 : 1 ≤ j) (hj : j ≤ (n_ t) t1) (hn : (K_ t) t1 + j < m) :
    ∃ (xa : Item) (ia : Nat) (ya : Ev Loc) (a : E), xa.place = (t1 + 1, j, 50 * h + if j < (n_ t) t1 then 28 else 43) ∧ Doo u xa ia 0 ya a ∧ tcEv ya = false ∧ H.BasePath a i1 := by
  have hl : ln u < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨v, xa, ia, ya, a, hv, hs, Da, hy, hp⟩ := W.wait_in (.inl ⟨h, rfl⟩) hen hf h1 D' hc h2 hn (p := 128 + 32 * (wp u % 4) + ln u) (by change _ < 256; omega)
  refine ⟨xa, ia, ya, a, ?_⟩
  generalize hP : xa.place = pl at hs
  generalize hN : (K_ t) t1 + j = N at hs
  generalize hS : 128 + 32 * (wp u % 4) + ln u = S at hs
  generalize hU : h = U at hs
  have hl2 : ln v < 32 := Nat.mod_lt _ (by decide)
  cases hs with
  | rd hw1 ht1 hj1 => omega
  | rd0 hw1 hu1 => omega
  | rd' hw1 ht1 h1 hj1 hu2 =>
    obtain ⟨rfl, rfl⟩ := K_eq1 hN ⟨h0, hj⟩ ⟨h1, hj1⟩
    obtain rfl : v = u := thr_ext (congrArg Fin.val (hv.trans hu1.symm)) (by omega) (by omega)
    exact ⟨rfl, Da, hy, hp⟩
end Play
end Lachesis.FA4Causal

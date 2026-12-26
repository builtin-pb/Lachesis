import Kernels.MegaMoeEightGpus.Moves
import Kernels.MegaMoeEightGpus.Once

/-!
# A run goes round its loops, and nowhere else

Between two visits of the heads of loops a run's lines climb (`Way.ranked`), so a run is as long as its visits of heads allow. A head is visited no more often than the line before its loop, times the turns that a number allows (`Way.turns`); a line behind which no way leads back but past another, no more often than that one, and once (`Way.once_le`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

set_option maxRecDepth 100000

/-- The lines from which a thread may come to a line. -/
def from? (q : Nat) : List Nat := match cutOf q with | some _ => predT q | none => [q - 1]

/-- The heads of the text's loops. -/
def hds : List Nat := [298, 445, 544, 548, 595, 821, 889, 915, 1003, 1017, 1131, 1216, 1380, 1631, 1705, 2094, 2176, 2485, 2514, 2633, 2784, 3126, 3428, 5835, 6016]

/-- The lines in an order in which every way but one to a head climbs. -/
def rnk (p : Nat) : Nat := bif Nat.ble 1450 p && Nat.blt p 1631 || Nat.ble 1974 p && Nat.blt p 2094 || Nat.ble 2390 p && Nat.blt p 2485 then p + 600 else
  bif Nat.ble 6492 p && Nat.blt p 6497 then p - 1800 else bif Nat.ble 6497 p && Nat.blt p 6502 then p - 900 else p

theorem rnk_ok : ((List.range tlen).all fun q => hds.any (Nat.beq q) || (from? q).all fun p => Nat.blt (rnk p) (rnk q)) = true := by decide +kernel
theorem rnk_lt {p : Nat} (h : p < tlen) : rnk p < 8000 := by
  unfold rnk; unfold tlen at h
  cases (Nat.ble 1450 p && Nat.blt p 1631 || Nat.ble 1974 p && Nat.blt p 2094 || Nat.ble 2390 p && Nat.blt p 2485) <;> cases (Nat.ble 6492 p && Nat.blt p 6497) <;> cases (Nat.ble 6497 p && Nat.blt p 6502) <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

/-- The visits of some lines. -/
def sumC (st : Nat → State) (l : List Nat) (i : Nat) : Nat := (l.map fun h => cnt st h i).sum

variable {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation}

theorem sumC_le (l : List Nat) (i : Nat) : sumC st l i ≤ sumC st l (i + 1) := by
  induction l with
  | nil => exact le_rfl
  | cons h l ih => simp only [sumC, List.map_cons, List.sum_cons, cnt] at *; omega
theorem sumC_on {l : List Nat} {i : Nat} (h : (st i).pc ∈ l) : sumC st l i + 1 ≤ sumC st l (i + 1) := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    have := sumC_le (st := st) l i
    simp only [sumC, List.map_cons, List.sum_cons, cnt] at *
    rcases List.mem_cons.1 h with h | h
    · rw [ite_eq_left h]; omega
    · have := ih h; omega

namespace Way
variable (T : Way e rs z st ρ) {i j : Nat}
include T

theorem came' (hs : skip e ≤ i) (hi : i < rs.length) (hl : (st (i + 1)).pc < tlen) : (st i).pc ∈ from? (st (i + 1)).pc := by
  rcases T.goes hi with h2 | ⟨h2, h3⟩
  · have := T.code.cases; unfold tlen at hl; omega
  · unfold from?
    cases hc : cutOf (st (i + 1)).pc with
    | some B => exact predT_ok (T.lt_text hs hi) h2 (by rw [hc]; rfl)
    | none => simp only [List.mem_singleton]; have := h3 hc; omega

/-- **A run is as long as its visits of heads allow.** -/
theorem ranked : rs.length ≤ (sumC st hds rs.length + 1) * 8000 + 2 := by
  have h2 : skip e ≤ 2 := by unfold skip; split <;> omega
  have key : ∀ n, skip e + n < rs.length → n ≤ sumC st hds (skip e + n + 1) * 8000 + rnk (st (skip e + n)).pc := by
    intro n
    induction n with
    | zero => intro _; omega
    | succ n ih =>
      intro hi
      have hl := T.lt_text (i := skip e + n + 1) (by omega) hi
      have h1 := ih (by omega)
      have h2 := rnk_lt (T.lt_text (i := skip e + n) (by omega) (by omega))
      have h3 := List.all_eq_true.1 rnk_ok _ (List.mem_range.2 hl)
      rw [Bool.or_eq_true] at h3
      change n + 1 ≤ sumC st hds (skip e + n + 1 + 1) * 8000 + rnk (st (skip e + n + 1)).pc
      rcases h3 with h3 | h3
      · obtain ⟨a, h4, h5⟩ := List.any_eq_true.1 h3
        rw [Nat.beq_eq] at h5
        have := sumC_on (st := st) (l := hds) (i := skip e + n + 1) (h5 ▸ h4)
        omega
      · have h4 := List.all_eq_true.1 h3 _ (T.came' (by omega) (by omega) hl)
        rw [blt_dec, decide_eq_true_eq] at h4
        have := sumC_le (st := st) hds (skip e + n + 1)
        omega
  rcases Nat.lt_or_ge (skip e) rs.length with h | h
  · obtain ⟨n, hn⟩ : ∃ n, rs.length = skip e + n + 1 := ⟨rs.length - skip e - 1, by omega⟩
    have h1 := key n (by omega)
    have h3 := rnk_lt (T.lt_text (i := skip e + n) (by omega) (by omega))
    rw [← hn] at h1
    omega
  · omega

/-- **A line that comes again only by line `K` comes once more often at most.** -/
theorem once_le {K F : Nat} {S : List (Nat × Nat)} (ok : onceOk K [F] S = true) (hi : i ≤ rs.length) : cnt st F i ≤ cnt st K i + 1 := by
  have key : ∀ i < rs.length, (st i).pc = F → cnt st F i ≤ cnt st K i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    intro hi hp
    cases hn : cnt st F i with
    | zero => exact Nat.zero_le _
    | succ n =>
      obtain ⟨j, h1, h2, h3, -⟩ := T.last_visit hn
      have h4 := ih j h1 (by omega) h2
      have h5 := T.once ok h1 hi (by rw [h2]; exact .head _) (by rw [hp]; exact .head _)
      omega
  cases hn : cnt st F i with
  | zero => omega
  | succ n =>
    obtain ⟨j, h1, h2, h3, -⟩ := T.last_visit hn
    have h4 := key j (by omega) h2
    have := T.cnt_mono (K := K) h1.le
    omega

/-- **A loop that one line leads to**, and one back: it turns less than `B` times if a number below `B` grows each time. -/
theorem turns {H F G B : Nat} {D : List (Nat × Nat)} (hD : domOk H D = true) (hp : predT H = [F, G]) (h : (cutOf H).isSome ∧ within D H = false ∧ within D G = true ∧ H < tlen ∧ 0 < H) (g : Nat → Nat)
    (hg : ∀ i < rs.length, (st i).pc = H → g i < B)
    (again : ∀ {i j}, j ≤ i → i + 1 < rs.length → (st j).pc = H → (st i).pc = G → (st (i + 1)).pc = H → (∀ m, j < m → m ≤ i → within D (st m).pc = true) → g j < g (i + 1)) :
    ∀ {i}, i ≤ rs.length → cnt st H i ≤ B * cnt st F i := by
  obtain ⟨hc, h1, h2, h3, h4⟩ := h
  have key : ∀ i, (i ≤ rs.length → cnt st H i ≤ B * cnt st F i) ∧ (i < rs.length → (st i).pc = H → cnt st H i + (B - g i) ≤ B * cnt st F i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    cases i with
    | zero => exact ⟨fun _ => Nat.zero_le _, fun h0 h => absurd (T.skip_le h0.le (h ▸ h3)) fun hs => by
        have := T.at_skip (by omega); rw [Nat.le_zero.1 hs, h] at this; omega⟩
    | succ i =>
      obtain ⟨a1, a2⟩ := ih i (Nat.lt_succ_self i)
      refine ⟨fun hi => ?_, fun hi hq => ?_⟩
      · have hm : B * cnt st F i ≤ B * cnt st F (i + 1) := Nat.mul_le_mul_left _ (T.cnt_mono (Nat.le_succ i))
        by_cases hH : (st i).pc = H
        · have := a2 (by omega) hH; have := hg i (by omega) hH
          have h5 : cnt st H (i + 1) = cnt st H i + 1 := by simp only [cnt]; rw [ite_eq_left hH]
          omega
        · have := a1 (by omega)
          have h5 : cnt st H (i + 1) = cnt st H i := by simp only [cnt]; rw [ite_eq_right hH, Nat.add_zero]
          omega
      · have hs := T.skip_le hi.le (hq ▸ h3)
        have hs' : skip e ≤ i := by
          by_contra hc
          have := T.at_skip (by omega); rw [show skip e = i + 1 by omega, hq] at this; omega
        have h5 := T.came' hs' (by omega) (hq ▸ h3)
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hc
        rw [hq, from?, hb] at h5
        simp only [hp, List.mem_cons, List.not_mem_nil, or_false] at h5
        have hn : ∀ {m}, within D (st m).pc = true → (st m).pc ≠ H := fun h h' => by rw [h', h1] at h; cases h
        rcases h5 with h5 | h5
        · have hF : cnt st F (i + 1) = cnt st F i + 1 := by simp only [cnt]; rw [ite_eq_left h5]
          have hH : cnt st H (i + 1) ≤ B * cnt st F i := by
            by_cases hH : (st i).pc = H
            · have := a2 (by omega) hH; have := hg i (by omega) hH
              have h5 : cnt st H (i + 1) = cnt st H i + 1 := by simp only [cnt]; rw [ite_eq_left hH]
              omega
            · have := a1 (by omega)
              have h5 : cnt st H (i + 1) = cnt st H i := by simp only [cnt]; rw [ite_eq_right hH, Nat.add_zero]
              omega
          rw [hF, Nat.mul_succ]; omega
        · obtain ⟨j, b1, b2, b3⟩ := T.since_dom hD (i := i) (by omega) (h5 ▸ h2) (T.lt_text hs' (by omega))
          have b4 := again b1.le hi b2 h5 hq b3
          have b5 := (ih j (by omega)).2 (by omega) b2
          have b6 := hg (i + 1) hi hq
          have b7 : B * cnt st F j ≤ B * cnt st F (i + 1) := Nat.mul_le_mul_left _ (T.cnt_mono (by omega))
          have b8 : ∀ m, j + 1 ≤ m → m ≤ i + 1 → cnt st H m = cnt st H j + 1 := by
            intro m
            induction m with
            | zero => intro h; omega
            | succ m ihm =>
              intro c1 c2
              simp only [cnt]
              by_cases hm : m = j
              · rw [hm, ite_eq_left b2]
              · rw [ite_eq_right (hn (b3 m (by omega) (by omega))), ihm (by omega) (by omega)]
          rw [b8 (i + 1) (by omega) le_rfl]; omega
  exact fun {i} hi => (key i).1 hi
end Way
end Lachesis.MegaMoeEightGpus

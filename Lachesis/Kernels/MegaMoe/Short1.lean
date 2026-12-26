import Kernels.MegaMoe.Mates
import Kernels.MegaMoe.Once

/-!
# A run goes round its loops, and nowhere else

Between two visits of the heads of loops a run's lines climb (`Way.ranked`), so a run is as long as its visits of heads allow. A head is visited no more often than the line before its loop, times the turns that a number allows (`Way.turns`); a line behind which no way leads back but past another, no more often than that one, and once (`Way.once_le`). -/

namespace Lachesis.MegaMoe
open Front Flow Warp

set_option maxRecDepth 100000

/-- The lines from which a thread may come to a line. -/
def from? (q : Nat) : List Nat := match cutOf q with | some _ => predT q | none => [q - 1]

/-- The heads of the text's loops. -/
def hds : List Nat := [258, 313, 395, 399, 608, 634, 911, 1040, 1264, 1372, 1472, 1483, 1681, 1753, 2061, 2130, 2439, 2468, 2910, 3590, 4223, 4862, 5454, 5582]

/-- The lines in an order in which every way but one to a head climbs. -/
def rnk (p : Nat) : Nat := bif Nat.ble 1555 p && Nat.blt p 1681 || Nat.ble 1941 p && Nat.blt p 2061 then p + 400 else
  bif Nat.ble 2344 p && Nat.blt p 2439 || Nat.ble 4947 p && Nat.blt p 4952 then p + 300 else bif Nat.ble 2980 p && Nat.blt p 2985 then p + 1800 else p

theorem rnk_ok : ((List.range len).all fun q => hds.any (Nat.beq q) || (from? q).all fun p => Nat.blt (rnk p) (rnk q)) = true := by decide +kernel
theorem rnk_lt {p : Nat} (h : p < len) : rnk p < 8000 := by
  unfold rnk; unfold len at h
  cases (Nat.ble 1555 p && Nat.blt p 1681 || Nat.ble 1941 p && Nat.blt p 2061) <;> cases (Nat.ble 2344 p && Nat.blt p 2439 || Nat.ble 4947 p && Nat.blt p 4952) <;> cases (Nat.ble 2980 p && Nat.blt p 2985) <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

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

theorem came' (hi : i < rs.length) (hl : (st (i + 1)).pc < len) : (st i).pc ∈ from? (st (i + 1)).pc := (T.came hi hl).2

/-- **A run is as long as its visits of heads allow.** -/
theorem ranked : rs.length ≤ (sumC st hds rs.length + 1) * 8000 := by
  have key : ∀ i < rs.length, i ≤ sumC st hds (i + 1) * 8000 + rnk (st i).pc := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have hl := T.pc_lt hi
      have hl' := T.pc_lt (i := i) (by omega)
      have h1 := ih (by omega)
      have h2 := rnk_lt hl'
      have h3 := List.all_eq_true.1 rnk_ok _ (List.mem_range.2 hl)
      rw [Bool.or_eq_true] at h3
      rcases h3 with h3 | h3
      · obtain ⟨a, h4, h5⟩ := List.any_eq_true.1 h3
        rw [Nat.beq_eq] at h5
        have := sumC_on (st := st) (l := hds) (i := i + 1) (h5 ▸ h4)
        omega
      · have h4 := List.all_eq_true.1 h3 _ (T.came' (by omega) hl)
        rw [blt_dec, decide_eq_true_eq] at h4
        have := sumC_le (st := st) hds (i + 1)
        omega
  cases h : rs.length with
  | zero => omega
  | succ n =>
    have h1 := key n (by omega)
    have h2 := rnk_lt (T.pc_lt (i := n) (by omega))
    omega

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
theorem turns {H F G B : Nat} {D : List (Nat × Nat)} (hD : domOk H D = true) (hp : predT H = [F, G]) (h : (cutOf H).isSome ∧ within D H = false ∧ within D G = true ∧ H < len ∧ 0 < H) (g : Nat → Nat)
    (hg : ∀ i < rs.length, (st i).pc = H → g i < B)
    (again : ∀ {i j}, j ≤ i → i + 1 < rs.length → (st j).pc = H → (st i).pc = G → (st (i + 1)).pc = H → (∀ m, j < m → m ≤ i → within D (st m).pc = true) → g j < g (i + 1)) :
    ∀ {i}, i ≤ rs.length → cnt st H i ≤ B * cnt st F i := by
  obtain ⟨hc, h1, h2, h3, h4⟩ := h
  have key : ∀ i, (i ≤ rs.length → cnt st H i ≤ B * cnt st F i) ∧ (i < rs.length → (st i).pc = H → cnt st H i + (B - g i) ≤ B * cnt st F i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    cases i with
    | zero => exact ⟨fun _ => Nat.zero_le _, fun _ h => absurd (T.pc0.symm.trans h) (by omega)⟩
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
      · have h5 := T.came' (i := i) (by omega) (by omega)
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
        · obtain ⟨j, b1, b2, b3⟩ := T.since_dom hD (i := i) (by omega) (h5 ▸ h2) (T.pc_lt (by omega))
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
end Lachesis.MegaMoe

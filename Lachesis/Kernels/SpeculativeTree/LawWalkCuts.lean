import Kernels.SpeculativeTree.WalkProbability
import Kernels.SpeculativeTree.FP

/-! Compare the sibling intervals with their unnormalized masses. The
running maximum P is the lower cut of the yet undecided coins. At a
positive child a proposal below P costs width zero. The shortfall in
the proposed cut is carried into the discrepancy at the next step. -/

namespace Lachesis.SpeculativeTree.Cuts
open MeasureTheory
open Lachesis.Float
noncomputable section

variable {n p i a : Nat} {t : Tree} {cs : List Nat}
  {u : Fin (n+1) → ℝ} {P : ℝ}

private def advance (P q s : ℝ) :=
  if q = 0 then P else if 1 ≤ q then P + q else max P s

private theorem advance_le {q s : ℝ} : P ≤ advance P q s := by
  unfold advance
  split_ifs <;> first | exact le_max_left _ _ | linarith

/-- The width error plus the new discrepancy is paid for by the old
discrepancy and a single rounded addition, even at a vanishing cut. -/
private theorem advance_cost {x q s : ℝ} (hq : 0 ≤ q) (hs : |s - (x+q)| ≤ 1/2^24) :
    |advance P q s - P - q| + |advance P q s - s| ≤ |P - x| + 1/2^24 := by
  calc
    _ = |P + q - s| := by
      unfold advance
      split
      · rename_i h
        simp [h]
      split
      · simp
      rcases le_total P s with h|h
      · rw [max_eq_right h, sub_self, abs_zero, add_zero,
          show s - P - q = -(P+q-s) by ring, abs_neg]
      · rw [max_eq_left h, sub_self, zero_sub, abs_neg, abs_of_nonneg hq,
          abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by linarith)]
        ring
    _ ≤ |P-x| + 1/2^24 := by
      rw [show P + q - s = (P - x) + (x + q - s) by ring]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (by rwa [abs_sub_comm]))

private def active (hp : p < n) (t : Tree) (P : ℝ) (a : Nat) (cs : List Nat)
    (c : Option Nat) : Set (Fin (n+1) → ℝ) :=
  {u | u ⟨p,Nat.lt_succ_of_lt hp⟩ ∈ Set.Ico P 1 ∧
    (tryChildren t 0x3f800000 0x3f800000 (ideal u) p a cs).2 = c}

private theorem choice (hp : p < n) (hP : 0 ≤ P)
    (hq : (f32.ex false (t.prob p (t.token i))).fin ∧ 0 ≤ value (t.prob p (t.token i)))
    (hs : (f32.ex false (fp .add a (t.prob p (t.token i)))).fin)
    (hu : u ⟨p,Nat.lt_succ_of_lt hp⟩ ∈ Set.Ico P 1) :
    let q := t.prob p (t.token i)
    let s := fp .add a q
    let P' := advance P (value q) (value s)
    (tryChildren t 0x3f800000 0x3f800000 (ideal u) p a (i :: cs)).2 =
      if u ⟨p,Nat.lt_succ_of_lt hp⟩ < P' then some i
      else (tryChildren t 0x3f800000 0x3f800000 (ideal u) p s cs).2 := by
  let q := t.prob p (t.token i)
  let s := fp .add a q
  let y := u ⟨p,Nat.lt_succ_of_lt hp⟩
  change (f32.ex false q).fin ∧ 0 ≤ value q at hq
  change (f32.ex false s).fin at hs
  have he : (below 0 q && ((ideal u).test p (fp .div s 0x3f800000) ||
      !below q 0x3f800000)) = true ↔ y < advance P (value q) (value s) := by
    simp only [Bool.and_eq_true_iff, Bool.or_eq_true_iff, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, below_zero_iff hq.1, below_iff hq.1 (show (f32.ex false 0x3f800000).fin from rfl),
      show value 0x3f800000 = 1 from f32_one, ideal, dite_eq_left hp, decide_eq_true_eq,
      div_one_value hs, not_lt]
    change 0 < value q ∧ (y < value s ∨ 1 ≤ value q) ↔ _
    have h₀ : P ≤ y := hu.1
    have h₁ : y < 1 := hu.2
    unfold advance
    split
    · rename_i e
      simp [e,h₀.not_gt]
    · rename_i e
      have hqpos : 0 < value q := lt_of_le_of_ne hq.2 (Ne.symm e)
      split
      · rename_i h
        have h' : y < P + value q := by linarith
        simp [h',h,hqpos]
      · rename_i h
        simp [hqpos,h,lt_max_iff,h₀.not_gt]
  rw [tryChildren]
  dsimp only
  rw [if_congr he rfl rfl]
  split <;> rfl

private theorem active_step (hp : p < n) (hP : 0 ≤ P) (hi : i ∉ cs)
    (hq : (f32.ex false (t.prob p (t.token i))).fin ∧ 0 ≤ value (t.prob p (t.token i)))
    (hs : (f32.ex false (fp .add a (t.prob p (t.token i)))).fin) :
    let q := t.prob p (t.token i)
    let s := fp .add a q
    let P' := advance P (value q) (value s)
    active hp t P a (i::cs) (some i) =
      {u | u ⟨p,Nat.lt_succ_of_lt hp⟩ ∈ Set.Ico P (min P' 1)} ∧
    ∀ c, c ≠ some i → active hp t P a (i::cs) c = active hp t P' s cs c := by
  let q := t.prob p (t.token i)
  let s := fp .add a q
  let P' := advance P (value q) (value s)
  have hle : P ≤ P' := advance_le
  dsimp only
  constructor
  · ext u
    simp only [active, Set.mem_ofPred, Set.mem_Ico, lt_min_iff]
    by_cases h : P ≤ u ⟨p,Nat.lt_succ_of_lt hp⟩ ∧ u ⟨p,Nat.lt_succ_of_lt hp⟩ < 1
    · rw [choice hp hP hq hs h]
      have hn : (tryChildren t 0x3f800000 0x3f800000 (ideal u) p s cs).2 ≠ some i :=
        fun e => hi (tryChildren_accept e).1
      split
      · exact iff_of_true ⟨h,rfl⟩ ⟨h.1,by assumption,h.2⟩
      · exact iff_of_false (fun h => hn h.2) (fun h => by exact absurd h.2.1 (by assumption))
    · exact iff_of_false (fun hh => h hh.1) (fun hh => h ⟨hh.1, hh.2.2⟩)
  · intro c hc
    ext u
    simp only [active, Set.mem_ofPred, Set.mem_Ico]
    by_cases h : P ≤ u ⟨p,Nat.lt_succ_of_lt hp⟩ ∧ u ⟨p,Nat.lt_succ_of_lt hp⟩ < 1
    · rw [choice hp hP hq hs h]
      split
      · rename_i h'
        exact iff_of_false (fun he => hc he.2.symm) (fun he => h'.not_ge he.1.1)
      · rename_i h'
        exact ⟨fun he => ⟨⟨not_lt.mp h',h.2⟩,he.2⟩, fun he => ⟨h,he.2⟩⟩
    · exact iff_of_false (fun he => h he.1) (fun he => h ⟨hle.trans he.1.1,he.1.2⟩)

private theorem active_zero (hp : p < n) (hP : 1 ≤ P) (c : Option Nat) :
    (uniforms n).real (active hp t P a cs c) = 0 := by
  rw [show active hp t P a cs c = ∅ from Set.eq_empty_of_forall_notMem
    (fun _ h => h.1.2.not_ge (hP.trans h.1.1)), measureReal_empty]

private theorem width (hp : p < n) {U : ℝ} (hP : 0 ≤ P) (hU : P ≤ U) :
    let w := (uniforms n).real {u | u ⟨p,Nat.lt_succ_of_lt hp⟩ ∈ Set.Ico P (min U 1)}
    w ≤ U - P ∧ (U < 1 → w = U - P) := by
  dsimp only
  rw [coin_real _ measurableSet_Ico]
  have h : Set.Ico P (min U 1) ⊆ Set.Ico 0 1 :=
    fun _ hx => ⟨hP.trans hx.1,hx.2.trans_le (min_le_right _ _)⟩
  rw [Set.inter_eq_left.mpr h, Real.volume_real_Ico]
  exact ⟨max_le (sub_le_sub_right (min_le_left _ _) _) (sub_nonneg.mpr hU),
    fun h' => by rw [min_eq_left h'.le, max_eq_left (sub_nonneg.mpr hU)]⟩

private theorem active_error (hp : p < n) (hP : 0 ≤ P)
    (ha : (f32.ex false a).fin ∧ 0 ≤ value a)
    (hq : ∀ i ∈ cs, (f32.ex false (t.prob p (t.token i))).fin ∧
      0 ≤ value (t.prob p (t.token i)))
    (hn : cs.Nodup)
    (hm : value a + (cs.map (fun j => value (t.prob p (t.token j)))).sum +
      (cs.length : ℝ)/2^24 ≤ 2)
    (f : Nat → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    let err := ∑ i ∈ cs.toFinset,
      ((uniforms n).real (active hp t P a cs (some i)) - value (t.prob p (t.token i))) * f i
    let charge := |P - value a| + (cs.length : ℝ) / 2^24
    err ≤ charge ∧ (0 < (uniforms n).real (active hp t P a cs none) → -charge ≤ err) := by
  induction cs generalizing P a with
  | nil => simp
  | cons i cs ih =>
    let q := t.prob p (t.token i)
    let s := fp .add a q
    let P' := advance P (value q) (value s)
    have hi := hq i List.mem_cons_self
    have hr := fun j hj => hq j (List.mem_cons_of_mem _ hj)
    have hpos : 0 ≤ (cs.map (fun j => value (t.prob p (t.token j)))).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact (hr i hi).2
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at hm
    obtain ⟨hs,hv,he,_⟩ := fp_add_abs ha hi
      (by linarith [show (0 : ℝ) ≤ cs.length by positivity])
    have ht : value s + (cs.map (fun j => value (t.prob p (t.token j)))).sum +
        (cs.length : ℝ)/2^24 ≤ 2 := by
      change value (fp .add a (t.prob p (t.token i))) + _ + _ ≤ _
      linarith [(abs_le.mp he).2]
    have hle : P ≤ P' := advance_le
    obtain ⟨hni,hnd⟩ := List.nodup_cons.mp hn
    obtain ⟨hu,hl⟩ := ih (hP.trans hle) ⟨hs,hv⟩ hr hnd ht
    obtain ⟨hchoice,htail⟩ := active_step hp hP hni hi hs
    have hsum : ∑ j ∈ cs.toFinset,
        ((uniforms n).real (active hp t P a (i::cs) (some j)) - value (t.prob p (t.token j))) * f j =
        ∑ j ∈ cs.toFinset,
        ((uniforms n).real (active hp t P' s cs (some j)) - value (t.prob p (t.token j))) * f j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [htail (some j) (fun h => hni (Option.some.inj h ▸ List.mem_toFinset.mp hj))]
    have hcost : |P' - P - value q| + |P' - value s| ≤ |P-value a| + 1/2^24 :=
      advance_cost hi.2 he
    have hpiece : |(P' - P - value q) * f i| ≤ |P' - P - value q| := by
      rw [abs_mul, abs_of_nonneg (hf i).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf i).2
    obtain ⟨hlo,hhi⟩ := abs_le.mp hpiece
    obtain ⟨hw,hw'⟩ := width hp hP hle
    dsimp only
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hni), hsum, hchoice,
      htail none (by simp), List.length_cons, Nat.cast_add, Nat.cast_one]
    constructor
    · have hhead := mul_le_mul_of_nonneg_right (sub_le_sub_right hw (value q)) (hf i).1
      dsimp [P',s,q] at hcost hhead hhi hu
      linarith
    · intro h
      have hlt : P' < 1 := lt_of_not_ge fun h' => h.ne'
        (active_zero (t := t) (a := s) (cs := cs) hp h' none)
      have hlow := hl h
      rw [hw' hlt]
      dsimp [P',s,q] at hcost hlo hlow
      linarith

private theorem initial (hp : p < n) (c : Option Nat) :
    (uniforms n).real (active hp t 0 0 (t.children p) c) =
      (uniforms n).real (branch t 0x3f800000 0x3f800000 p c) := by
  let U := {u : Fin (n+1) → ℝ | u ⟨p,Nat.lt_succ_of_lt hp⟩ ∈ Set.Ico (0:ℝ) 1}
  let B := branch (n := n) t 0x3f800000 0x3f800000 p c
  have hU : (uniforms n).real U = 1 := by
    unfold U
    rw [coin_real _ measurableSet_Ico, Set.inter_self, Real.volume_real_Ico]
    norm_num
  have hm : MeasurableSet U := seen.le _ (seen.one measurableSet_Ico)
  have hUB : (uniforms n).real (U ∪ B) = 1 :=
    le_antisymm measureReal_le_one (hU.symm.trans_le (measureReal_mono Set.subset_union_left))
  have h := measureReal_union_add_inter' (μ := uniforms n) (t := B) hm
  change (uniforms n).real (U ∩ B) = (uniforms n).real B
  linarith

/-- Sibling discrepancies tested against arbitrary continuation
probabilities. Only the upper inequality is needed when no miss is
possible. The lower inequality then follows by complementation. -/
theorem branch_error (hp : p < n)
    (hq : ∀ i ∈ t.children p, (f32.ex false (t.prob p (t.token i))).fin ∧
      0 ≤ value (t.prob p (t.token i)))
    (hn : (t.children p).Nodup)
    (hlen : (t.children p).length ≤ 1024)
    (hm : ((t.children p).map (fun j => value (t.prob p (t.token j)))).sum ≤ 3/2)
    (f : Nat → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    let pr := fun c => (uniforms n).real (branch t 0x3f800000 0x3f800000 p c)
    let err := ∑ i ∈ (t.children p).toFinset, (pr (some i) - value (t.prob p (t.token i))) * f i
    let charge := ((t.children p).length : ℝ) / 2^24
    err ≤ charge ∧ (0 < pr none → -charge ≤ err) := by
  have hz : value 0 = 0 := f32_zero
  have hl : ((t.children p).length : ℝ) ≤ 1024 := by exact_mod_cast hlen
  have h := active_error hp (P := 0) (a := 0) le_rfl ⟨rfl,hz.ge⟩ hq hn
    (by linarith) f hf
  simpa only [initial, hz, sub_self, abs_zero, zero_add] using h

end
end Lachesis.SpeculativeTree.Cuts

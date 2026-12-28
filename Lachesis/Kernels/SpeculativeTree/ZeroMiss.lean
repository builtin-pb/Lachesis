import Kernels.SpeculativeTree.WalkProbability
import Kernels.SpeculativeTree.WalkBudget
import Kernels.SpeculativeTree.FP

/-! At an empty stop, every positive word is proposed. If the walk
rejected them all, the coin lay above the rounded cumulative cut at
the last positive child. Trailing zero weights need no coin test. -/

namespace Lachesis.SpeculativeTree.Zero
open Lachesis.Float MeasureTheory

variable {n v p a single : Nat} {t : Tree} {u : Fin (n+1) → ℝ}

theorem covered_mass (ht : t.Valid n v) (hp : p < n)
    (hd : ((t.children p).map t.token).Nodup)
    (hq : ∀ z < v, (f32.ex false (t.prob p z)).fin ∧ 0 ≤ value (t.prob p z))
    (hz : ∀ z, residual t (miss t p) v z = 0) :
    (((t.children p).map t.token).map (fun z => value (t.prob p z))).sum = mass t v p := by
  rw [← List.sum_toFinset _ hd]
  apply Finset.sum_subset
  · obtain ⟨rank, hr⟩ := ht.acyclic
    intro z h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact Finset.mem_range.mpr (hr p hp i hi).2.2.2
  · intro z h he
    have hn : z ∉ (t.children p).map t.token := fun hm => he (List.mem_toFinset.mpr hm)
    have hn' : (p,z) ∉ (miss t p).rejected := by
      intro hh
      obtain ⟨y,hy,e⟩ := List.mem_map.mp hh
      have h : y = z := congrArg Prod.snd e
      exact hn (h ▸ hy)
    have hv := Finset.mem_range.mp h
    apply (pick_sub_zero (hq z hv)).2.2.mp
    simpa only [residual, ite_eq_left hv, show (miss t p).stop = p from rfl, ite_eq_right hn']
      using hz z

private theorem rejected {cs : List Nat} (hp : p < n)
    (hq : ∀ j ∈ cs, (f32.ex false (t.prob p (t.token j))).fin ∧
      0 ≤ value (t.prob p (t.token j)))
    (ha : (f32.ex false a).fin ∧ 0 ≤ value a)
    (hmiss : (tryChildren t single 0x3f800000 (ideal u) p a cs).2 = none)
    (massBound : value a + (cs.map (fun j => value (t.prob p (t.token j)))).sum +
      (cs.length : ℝ) / 2^24 ≤ 2)
    (pos : 0 < (cs.map (fun j => value (t.prob p (t.token j)))).sum) :
    value a + (cs.map (fun j => value (t.prob p (t.token j)))).sum -
      (cs.length : ℝ) / 2^24 ≤ u ⟨p, Nat.lt_succ_of_lt hp⟩ := by
  induction cs generalizing a with
  | nil => simp at pos
  | cons j js ih =>
    let q := t.prob p (t.token j)
    let s := fp .add a q
    let S := (js.map (fun j => value (t.prob p (t.token j)))).sum
    have hr : ∀ i ∈ js, (f32.ex false (t.prob p (t.token i))).fin ∧
        0 ≤ value (t.prob p (t.token i)) := fun i hi => hq i (List.mem_cons_of_mem _ hi)
    have hj := hq j List.mem_cons_self
    have hpos : 0 ≤ S := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact (hr i hi).2
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      at pos massBound ⊢
    change 0 < value q + S at pos
    change value a + (value q + S) + (js.length + 1 : ℝ) / 2^24 ≤ 2 at massBound
    change value a + (value q + S) - (js.length + 1 : ℝ) / 2^24 ≤ _
    obtain ⟨hf, hs, he, hc⟩ := fp_add_abs ha hj (by
      change value a + value q ≤ 2
      linarith [show (0 : ℝ) ≤ js.length by positivity])
    change |value s - (value a + value q)| ≤ 1/2^24 at he
    obtain ⟨hl,hu⟩ := abs_le.mp he
    rw [tryChildren] at hmiss
    dsimp only at hmiss
    split at hmiss
    · contradiction
    · rename_i hfalse
      rcases hpos.eq_or_lt with hzero | hpositive
      · have hqpos : below 0 q := (below_zero_iff hj.1).mpr (by linarith)
        have hc' : value s ≤ u ⟨p, Nat.lt_succ_of_lt hp⟩ := by
          by_contra! h
          apply hfalse
          refine Bool.and_eq_true_iff.mpr ⟨hqpos, Bool.or_eq_true_iff.mpr (.inl ?_)⟩
          simp only [ideal, dite_eq_left hp, decide_eq_true_eq, hc]
          exact h
        linarith [show (0 : ℝ) ≤ js.length by positivity]
      · have h := ih hr ⟨hf,hs⟩ hmiss (by
          change value s + S + (js.length : ℝ) / 2^24 ≤ 2
          linarith) hpositive
        change value s + S - (js.length : ℝ) / 2^24 ≤ _ at h
        linarith

theorem upper_tail (i : Fin (n+1)) {q : ℝ} (hq : 0 ≤ q) :
    (uniforms n).real {u | 1 - q ≤ u i} ≤ q := by
  change (uniforms n).real {u | u i ∈ Set.Ici (1-q)} ≤ q
  rw [coin_real i measurableSet_Ici]
  calc
    _ ≤ volume.real (Set.Ico (1-q) 1) :=
      measureReal_mono (s₁ := Set.Ici (1-q) ∩ Set.Ico 0 1) fun x h => ⟨h.1, h.2.2⟩
    _ = q := by rw [Real.volume_real_Ico_of_le (by linarith)]; ring

theorem empty_miss {x : Batch} {b K : Nat} {δ : ℝ} (ht : (x.tree b).Valid x.nodes x.vocab)
    (hn : x.nodes ≤ 1024) (hp : p < x.nodes) (hs : Sampling x b K δ)
    (he : ∀ z, residual (x.tree b) (miss (x.tree b) p) x.vocab z = 0) :
    0 < ((x.tree b).children p).length ∧
    (uniforms x.nodes).real (branch (x.tree b) x.single x.acc p none) ≤
      δ + (((x.tree b).children p).length : ℝ) / 2^24 := by
  let t := x.tree b
  let cs := t.children p
  let q := fun j => value (t.prob p (t.token j))
  have hmass : (cs.map q).sum = mass t x.vocab p := by
    simpa only [List.map_map, Function.comp_def] using
      covered_mass ht hp (hs.distinct p hp) (hs.probabilities p hp) he
  obtain ⟨hlo,hhi⟩ := abs_le.mp (hs.normalized p hp)
  change -δ ≤ mass t x.vocab p - 1 at hlo
  change mass t x.vocab p - 1 ≤ δ at hhi
  have hm : 0 < (cs.map q).sum := by linarith [hs.small]
  have hn' : (cs.length : ℝ) ≤ 1024 := by
    have h := (remaining_here (t := t) (rank := id) hp).trans (remaining_le ht)
    exact_mod_cast (show cs.length ≤ 1024 from h.trans (by omega))
  refine ⟨?_, ?_⟩
  · change 0 < cs.length
    exact List.length_pos_iff.mpr (by intro h; simp [h] at hm)
  · rw [hs.unit.2]
    have hd : 0 ≤ δ := (abs_nonneg _).trans (hs.normalized p hp)
    refine le_trans (measureReal_mono ?_) (upper_tail ⟨p, Nat.lt_succ_of_lt hp⟩
      (q := δ + (cs.length : ℝ) / 2^24) (by positivity))
    intro u hu
    obtain ⟨rank,hr⟩ := ht.acyclic
    have hj : ∀ j ∈ cs, (f32.ex false (t.prob p (t.token j))).fin ∧
        0 ≤ value (t.prob p (t.token j)) :=
      fun j h => hs.probabilities p hp _ (hr p hp j h).2.2.2
    have hz : value 0 = 0 := f32_zero
    have h := rejected (u := u) (t := t) (single := x.single) (a := 0) hp hj
      ⟨rfl,hz.ge⟩ hu (by
        change value 0 + (cs.map q).sum + (cs.length : ℝ) / 2^24 ≤ 2
        linarith [hs.small]) hm
    change value 0 + (cs.map q).sum - (cs.length : ℝ) / 2^24 ≤ _ at h
    change 1 - (δ + (cs.length : ℝ) / 2^24) ≤ u ⟨p, Nat.lt_succ_of_lt hp⟩
    linarith

end Lachesis.SpeculativeTree.Zero

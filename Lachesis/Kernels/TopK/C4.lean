import Kernels.TopK.C3

/-! # The second phase whole -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

theorem lw_mem {c u j : Nat} {l : Loc} : l ∈ lw c u j ↔ ∃ i < 4, l = .byte depot.name (some (c, some u)) (16 + 4 * j + i) := by
  unfold lw; simp only [List.mem_map, List.mem_range, eq_comm]
theorem hw_nodup {c o : Nat} : (hw c o).Nodup := List.Nodup.map (fun a b h => by have := sr_inj h; omega) List.nodup_range
theorem lw_nodup {c u j : Nat} : (lw c u j).Nodup := List.Nodup.map (fun a b h => by simp only [Loc.byte.injEq] at h; omega) List.nodup_range

/-- The log of thread `q`. -/
noncomputable def lg2 (k : KLaunch) (d : KDecoded) (ρ c L r q : Nat) : List Eff :=
  ((List.range 4).map fun j => .put (lw c q j) 0) ++ (.put (wd c (528 + 4 * q)) 0 :: if q = 0 then .put (wd c 128) 0 :: .put (wd c 256) 0 :: (List.range (sg L r)).flatMap (lgS k d ρ c L r) else [])

/-- Every effect of it. -/
theorem lg2_mem {ρ c L r q : Nat} {e : Eff} : e ∈ lg2 k d ρ c L r q ↔ (∃ j < 4, e = .put (lw c q j) 0) ∨ e = .put (wd c (528 + 4 * q)) 0 ∨ q = 0 ∧ (e = .put (wd c 128) 0 ∨ e = .put (wd c 256) 0 ∨ ∃ i < sg L r, e ∈ lgS k d ρ c L r i) := by
  unfold lg2
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons]
  refine or_congr ⟨fun ⟨j, h1, h2⟩ => ⟨j, h1, h2.symm⟩, fun ⟨j, h1, h2⟩ => ⟨j, h1, h2.symm⟩⟩ (or_congr Iff.rfl ?_)
  split
  · simp [*]
  · simp [*]
theorem lgS_mem {ρ c L r i : Nat} {e : Eff} : e ∈ lgS k d ρ c L r i ↔ (lm L r i % 8 ≠ 0 ∧ ∃ j < 8, e = .put (hw c (17024 + 32768 * i + 16 * (lm L r i / 8) + 2 * j)) (val k d ρ L (st L r + 16384 * i + 8 * (lm L r i / 8) + j))) ∨
    (lm L r i / 8 = 0 ∧ e = .exp (mbp c i) 0) ∨ (lm L r i / 8 ≠ 0 ∧ (e = .cpy (srcs k ρ L r i) (dsts c L r i) (mbp c i) ∨ e = .exp (mbp c i) (16 * (lm L r i / 8)))) := by
  unfold lgS
  rw [List.mem_append]
  refine or_congr ?_ ?_
  · split
    · simp [*]
    · simp only [List.mem_map, List.mem_range, ne_eq, *, not_false_eq_true, true_and]
      exact ⟨fun ⟨j, h1, h2⟩ => ⟨j, h1, h2.symm⟩, fun ⟨j, h1, h2⟩ => ⟨j, h1, h2.symm⟩⟩
  · split <;> simp [*]

theorem lgS_own {ρ c L r i : Nat} {e : Eff} (he : e ∈ lgS k d ρ c L r i) : ∀ l ∈ e.locs, ∃ o, l = sr c o := fun l hl' => by
  rcases lgS_mem.1 he with ⟨_, j, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩
  · obtain ⟨_, _, rfl⟩ := hw_mem.1 hl'; exact ⟨_, rfl⟩
  · obtain ⟨_, _, rfl⟩ := mbp_mem.1 hl'; exact ⟨_, rfl⟩
  · rcases List.mem_append.1 hl' with hl' | hl'
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl'; exact ⟨_, rfl⟩
    · obtain ⟨_, _, rfl⟩ := mbp_mem.1 hl'; exact ⟨_, rfl⟩
  · obtain ⟨_, _, rfl⟩ := mbp_mem.1 hl'; exact ⟨_, rfl⟩
theorem lg2_own {ρ c L r q : Nat} {e : Eff} (he : e ∈ lg2 k d ρ c L r q) : ∀ l ∈ e.locs, Shr c l := fun l hl => by
  rcases lg2_mem.1 he with ⟨j, _, rfl⟩ | rfl | ⟨_, rfl | rfl | ⟨i, _, he⟩⟩
  · obtain ⟨_, _, rfl⟩ := lw_mem.1 hl; exact ⟨_, _, _, rfl⟩
  iterate 3 (obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact ⟨_, _, _, rfl⟩)
  · obtain ⟨_, rfl⟩ := lgS_own he l hl; exact ⟨_, _, _, rfl⟩

/-- The stages' places. -/
theorem lgS_place {ρ c L r i : Nat} {e : Eff} (he : e ∈ lgS k d ρ c L r i) : ∀ l ∈ e.locs, ∃ o, l = sr c o ∧ (17024 + 32768 * i ≤ o ∧ o < 17024 + 32768 * (i + 1) ∨ 8 * i ≤ o ∧ o < 8 * i + 8) := fun l hl' => by
  have hlm : lm L r i = min (ln L r - 16384 * i) 16384 := rfl
  rcases lgS_mem.1 he with ⟨_, j, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩
  · obtain ⟨_, _, rfl⟩ := hw_mem.1 hl'; exact ⟨_, rfl, by omega⟩
  · obtain ⟨_, _, rfl⟩ := mbp_mem.1 hl'; exact ⟨_, rfl, by omega⟩
  · rcases List.mem_append.1 hl' with hl' | hl'
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl'
      have := List.mem_range.1 hj; exact ⟨_, rfl, by omega⟩
    · obtain ⟨_, _, rfl⟩ := mbp_mem.1 hl'; exact ⟨_, rfl, by omega⟩
  · obtain ⟨_, _, rfl⟩ := mbp_mem.1 hl'; exact ⟨_, rfl, by omega⟩

theorem disj_together {x y : Eff} (h : Disj x.locs y.locs) : Together x y ∧ Together y x := by
  have h' : Disj y.locs x.locs := fun l h1 h2 => h l h2 h1
  constructor
  · cases x <;> cases y <;> first | exact h | exact .inl h | exact .inr h
  · cases x <;> cases y <;> first | exact h' | exact .inl h' | exact .inr h'
theorem disj_follow {x y : Eff} (h : Disj x.locs y.locs) : Follow x y := by
  cases x <;> cases y <;> first
    | exact h
    | exact .inr h
    | trivial
    | exact ⟨fun l h1 h2 => h l h1 (List.mem_append_left _ h2), .inr fun l h1 h2 => h l h1 (List.mem_append_right _ h2)⟩
    | exact ⟨fun l h1 h2 => h l (List.mem_append_left _ h2) h1, .inr fun l h1 h2 => h l (List.mem_append_right _ h2) h1⟩

/-- The places of thread `q`. -/
theorem lg2_place {ρ c L r q : Nat} (h4 : sg L r ≤ 4) {e : Eff} (he : e ∈ lg2 k d ρ c L r q) : ∀ l ∈ e.locs, (∃ o, l = .byte depot.name (some (c, some q)) o) ∨ ∃ o, l = sr c o ∧ (528 + 4 * q ≤ o ∧ o < 532 + 4 * q ∨ q = 0 ∧ (128 ≤ o ∧ o < 132 ∨ 256 ≤ o ∧ o < 260 ∨ o < 32 ∨ 17024 ≤ o)) := fun l hl => by
  rcases lg2_mem.1 he with ⟨j, _, rfl⟩ | rfl | ⟨h0, rfl | rfl | ⟨i, hi, he⟩⟩
  · obtain ⟨_, _, rfl⟩ := lw_mem.1 hl; exact .inl ⟨_, rfl⟩
  · obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact .inr ⟨_, rfl, by omega⟩
  · obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact .inr ⟨_, rfl, by omega⟩
  · obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact .inr ⟨_, rfl, by omega⟩
  · obtain ⟨o, rfl, ho⟩ := lgS_place he l hl; exact .inr ⟨_, rfl, by omega⟩
theorem lg2_apart {ρ c L r q q' : Nat} (h4 : sg L r ≤ 4) (hq1 : q < 1024) (hq2 : q' < 1024) (hq : q ≠ q') {x y : Eff} (hx : x ∈ lg2 k d ρ c L r q) (hy : y ∈ lg2 k d ρ c L r q') : Disj x.locs y.locs := fun l h1 h2 => by
  rcases lg2_place h4 hx l h1 with ⟨o, rfl⟩ | ⟨o, rfl, ho⟩ <;> rcases lg2_place h4 hy _ h2 with ⟨o', e⟩ | ⟨o', e, ho'⟩
  · simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact hq e.2.1.2
  · simp [sr] at e
  · simp [sr] at e
  · have := sr_inj e; omega
/-- A store by hand is no place of a copy or an arrival. -/
theorem half_place {c L r i i' j : Nat} (hi : i < 4) (hi' : i' < 4) (hj : j < 8) (hm : lm L r i % 8 ≠ 0) : ∀ l ∈ hw c (17024 + 32768 * i + 16 * (lm L r i / 8) + 2 * j), l ∉ mbp c i' ∧ l ∉ dsts c L r i' := fun l hl => by
  have h1 : lm L r i = min (ln L r - 16384 * i) 16384 := rfl
  have h2 : lm L r i' = min (ln L r - 16384 * i') 16384 := rfl
  obtain ⟨_, _, rfl⟩ := hw_mem.1 hl
  constructor <;> intro hl'
  · obtain ⟨_, _, e⟩ := mbp_mem.1 hl'; have := sr_inj e; omega
  · obtain ⟨j', hj', e⟩ := List.mem_map.1 hl'
    have hj' := List.mem_range.1 hj'
    have := sr_inj e
    by_cases he : i = i'
    · subst he; omega
    · omega
theorem lgS_follow {ρ c L r i : Nat} (hi : i < 4) : (lgS k d ρ c L r i).Pairwise Follow := by
  have hEC : Disj (mbp c i) (dsts c L r i) := fun l h1 h2 => by
    obtain ⟨_, _, rfl⟩ := mbp_mem.1 h1; obtain ⟨_, _, e⟩ := List.mem_map.1 h2
    have := sr_inj e; omega
  unfold lgS
  rw [List.pairwise_append]
  refine ⟨?_, ?_, fun x hx y hy => ?_⟩
  · split
    · exact .nil
    · exact List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => trivial)
  · split
    · exact List.pairwise_singleton _ _
    · exact List.pairwise_cons.2 ⟨fun y hy => by rw [List.mem_singleton.1 hy]; exact ⟨hEC, .inl ⟨rfl, by simp [dsts]⟩⟩, List.pairwise_singleton _ _⟩
  · split at hx
    · cases hx
    rename_i hm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have hp := half_place (c := c) (L := L) (r := r) (i' := i) hi hi (List.mem_range.1 hj) hm
    refine disj_follow fun l h1 h2 => ?_
    split at hy
    · rw [List.mem_singleton.1 hy] at h2; exact (hp l h1).1 h2
    · rcases List.mem_cons.1 hy with rfl | hy
      · rcases List.mem_append.1 h2 with h2 | h2
        · exact (hp l h1).2 h2
        · exact (hp l h1).1 h2
      · rw [List.mem_singleton.1 hy] at h2; exact (hp l h1).1 h2
/-- A store of the phase is of a word or a half, and no place of a copy or an arrival. -/
theorem lg2_put {ρ c L r q : Nat} (h4 : sg L r ≤ 4) (hq : q < 1024) {fp : Fp} {v : Nat} (he : .put fp v ∈ lg2 k d ρ c L r q) : fp.Nodup ∧ ∀ l ∈ fp, ∀ i < 4, l ∉ mbp c i ∧ l ∉ dsts c L r i := by
  have hw {o : Nat} (ho : 32 ≤ o ∧ o + 4 ≤ 17024) : ∀ l ∈ wd c o, ∀ i < 4, l ∉ mbp c i ∧ l ∉ dsts c L r i := fun l hl i hi => by
    obtain ⟨_, _, rfl⟩ := wd_mem.1 hl
    constructor <;> intro hl'
    · obtain ⟨_, _, e⟩ := mbp_mem.1 hl'; have := sr_inj e; omega
    · obtain ⟨j', hj', e⟩ := List.mem_map.1 hl'; have := sr_inj e; omega
  rcases lg2_mem.1 he with ⟨j, _, e⟩ | e | ⟨h0, e | e | ⟨i, hi, he⟩⟩
  · cases e
    refine ⟨lw_nodup, fun l hl i _ => ?_⟩
    obtain ⟨_, _, rfl⟩ := lw_mem.1 hl
    constructor <;> intro hl'
    · obtain ⟨_, _, e⟩ := mbp_mem.1 hl'; simp [sr] at e
    · obtain ⟨_, _, e⟩ := List.mem_map.1 hl'; simp [sr] at e
  iterate 3 (cases e; exact ⟨wd_nodup, hw (by omega)⟩)
  · rcases lgS_mem.1 he with ⟨hm, j, hj, e⟩ | ⟨_, e⟩ | ⟨_, e | e⟩ <;> cases e
    exact ⟨hw_nodup, fun l hl i' hi' => half_place (by omega) hi' hj hm l hl⟩
theorem lg2_follow {ρ c L r q : Nat} (h4 : sg L r ≤ 4) : (lg2 k d ρ c L r q).Pairwise Follow := by
  have pp {fp v fp' v'} : Follow (.put fp v) (.put fp' v') := trivial
  unfold lg2
  rw [List.pairwise_append]
  refine ⟨List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => pp), ?_, fun x hx y hy => ?_⟩
  · rw [List.pairwise_cons]
    split
    · rename_i h0
      have hw {o : Nat} (ho : 32 ≤ o ∧ o + 4 ≤ 17024) {y : Eff} (hy : y ∈ (List.range (sg L r)).flatMap (lgS k d ρ c L r)) {v : Nat} : Follow (.put (wd c o) v) y := by
        obtain ⟨i, hi, hy⟩ := List.mem_flatMap.1 hy
        have hi := List.mem_range.1 hi
        refine disj_follow fun l h1 h2 => ?_
        obtain ⟨_, _, rfl⟩ := wd_mem.1 h1; obtain ⟨_, e, ho'⟩ := lgS_place hy _ h2
        have := sr_inj e; omega
      refine ⟨fun y hy => ?_, List.pairwise_cons.2 ⟨fun y hy => ?_, List.pairwise_cons.2 ⟨fun y hy => hw (by omega) hy, List.pairwise_flatMap.2 ⟨fun i hi => lgS_follow (by have := List.mem_range.1 hi; omega), List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab x hx y hy => disj_follow fun l h1 h2 => ?_⟩⟩⟩⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact pp
        rcases List.mem_cons.1 hy with rfl | hy
        · exact pp
        · exact hw (by omega) hy
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact pp
        · exact hw (by omega) hy
      · have ha := List.mem_range.1 ha; have hb := List.mem_range.1 hb
        obtain ⟨_, rfl, h1⟩ := lgS_place hx _ h1; obtain ⟨_, e, h2⟩ := lgS_place hy _ h2
        have := sr_inj e; omega
    · exact ⟨fun _ h => (by cases h), .nil⟩
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
    rcases List.mem_cons.1 hy with rfl | hy
    · exact pp
    split at hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact pp
      rcases List.mem_cons.1 hy with rfl | hy
      · exact pp
      obtain ⟨i, hi, hy⟩ := List.mem_flatMap.1 hy
      refine disj_follow fun l h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := lw_mem.1 h1; obtain ⟨_, e, _⟩ := lgS_place hy _ h2
      simp [sr] at e
    · cases hy

/-- What the phase leaves at a byte that it writes or asks for. -/
noncomputable def bt (k : KLaunch) (d : KDecoded) (ρ L r : Nat) : Loc → Nat
  | .byte _ (some (_, none)) o => if 17024 ≤ o then val k d ρ L (st L r + (o - 17024) / 2) / 256 ^ ((o - 17024) % 2) % 256 else 0
  | _ => 0
theorem bt_sr {ρ L r c o : Nat} : bt k d ρ L r (sr c o) = if 17024 ≤ o then val k d ρ L (st L r + (o - 17024) / 2) / 256 ^ ((o - 17024) % 2) % 256 else 0 := rfl

theorem lg2_bt {ρ c L r q : Nat} (h4 : sg L r ≤ 4) (hq : q < 1024) {fp : Fp} {v : Nat} (he : .put fp v ∈ lg2 k d ρ c L r q) {l : Loc} (hl : l ∈ fp) : ∃ i : Nat, fp[i]? = some l ∧ bt k d ρ L r l = v / 256 ^ i % 256 := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl
  refine ⟨i, hi, ?_⟩
  have h0 {o : Nat} (ho : o + 4 ≤ 17024) (hi : (wd c o)[i]? = some l) : bt k d ρ L r l = 0 / 256 ^ i % 256 := by
    obtain ⟨h1, rfl⟩ := wd_get hi
    rw [bt_sr, ite_eq_right (by omega), Nat.zero_div]
  rcases lg2_mem.1 he with ⟨j, _, e⟩ | e | ⟨h0', e | e | ⟨i', hi', he⟩⟩
  · cases e
    obtain ⟨_, _, rfl⟩ := lw_mem.1 hl
    simp [bt]
  iterate 3 (cases e; exact h0 (by omega) hi)
  · rcases lgS_mem.1 he with ⟨hm, j, hj, e⟩ | ⟨_, e⟩ | ⟨_, e | e⟩ <;> cases e
    unfold hw at hi
    rw [List.getElem?_map] at hi
    obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.1 hi
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hj'
    simp at h1 h2; subst h2
    rw [bt_sr, ite_eq_left (by omega)]
    rw [show st L r + (17024 + 32768 * i' + 16 * (lm L r i' / 8) + 2 * j + i - 17024) / 2 = st L r + 16384 * i' + 8 * (lm L r i' / 8) + j by omega, show (17024 + 32768 * i' + 16 * (lm L r i' / 8) + 2 * j + i - 17024) % 2 = i by omega]

/-- What touches a byte. -/
theorem lg2_kind {ρ c L r q : Nat} {x : Eff} (he : x ∈ lg2 k d ρ c L r q) {l : Loc} (hl : l ∈ x.locs) : (∃ fp v, x = .put fp v) ∨ ∃ i < sg L r, q = 0 ∧ (l ∈ mbp c i ∨ l ∈ dsts c L r i ∧ x = .cpy (srcs k ρ L r i) (dsts c L r i) (mbp c i)) := by
  rcases lg2_mem.1 he with ⟨j, _, e⟩ | e | ⟨h0', e | e | ⟨i, hi, he⟩⟩
  iterate 4 (exact .inl ⟨_, _, e⟩)
  rcases lgS_mem.1 he with ⟨hm, j, hj, e⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩
  · exact .inl ⟨_, _, e⟩
  · exact .inr ⟨i, hi, h0', .inl hl⟩
  · rcases List.mem_append.1 hl with hl | hl
    · exact .inr ⟨i, hi, h0', .inr ⟨hl, rfl⟩⟩
    · exact .inr ⟨i, hi, h0', .inl hl⟩
  · exact .inr ⟨i, hi, h0', .inl hl⟩

theorem dsts_disj {c L r i i' : Nat} (hi : i ≠ i') : Disj (dsts c L r i) (dsts c L r i') := fun l h1 h2 => by
  have h3 : lm L r i = min (ln L r - 16384 * i) 16384 := rfl
  have h4 : lm L r i' = min (ln L r - 16384 * i') 16384 := rfl
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h1; obtain ⟨j', hj', e⟩ := List.mem_map.1 h2
  have := List.mem_range.1 hj; have := List.mem_range.1 hj'
  have := sr_inj e; omega
theorem mbp_dsts {c L r i i' : Nat} (hi : i < 4) : Disj (mbp c i) (dsts c L r i') := fun l h1 h2 => by
  obtain ⟨_, _, rfl⟩ := mbp_mem.1 h1; obtain ⟨_, _, e⟩ := List.mem_map.1 h2
  have := sr_inj e; omega

open Classical in
/-- The memory that the phase leaves. -/
noncomputable def mem2 (k : KLaunch) (d : KDecoded) (ρ c L r : Nat) (M : Mem) : Mem := fun l =>
  if h : ∃ i < sg L r, l ∈ mbp c i then .armed (mbp c h.choose) else if h : ∃ i < sg L r, l ∈ dsts c L r i then .pend (mbp c h.choose) (bt k d ρ L r l)
  else if ∃ t < 1024, ∃ fp v, .put fp v ∈ lg2 k d ρ c L r t ∧ l ∈ fp then .num (bt k d ρ L r l) else M l

section
variable {ρ c L r : Nat} {M : Mem} {l : Loc}
theorem mem2_mb {i : Nat} (hi : i < sg L r) (hl : l ∈ mbp c i) : mem2 k d ρ c L r M l = .armed (mbp c i) := by
  have h : ∃ i < sg L r, l ∈ mbp c i := ⟨i, hi, hl⟩
  unfold mem2
  rw [dite_eq_left h]
  by_cases he : h.choose = i
  · rw [he]
  · exact (mbp_disj he l h.choose_spec.2 hl).elim
theorem mem2_dst (h4 : sg L r ≤ 4) {i : Nat} (hi : i < sg L r) (hl : l ∈ dsts c L r i) : mem2 k d ρ c L r M l = .pend (mbp c i) (bt k d ρ L r l) := by
  have h : ∃ i < sg L r, l ∈ dsts c L r i := ⟨i, hi, hl⟩
  unfold mem2
  rw [dite_eq_right fun ⟨i', hi', hl'⟩ => mbp_dsts (by omega) l hl' hl, dite_eq_left h]
  by_cases he : h.choose = i
  · rw [he]
  · exact (dsts_disj he l h.choose_spec.2 hl).elim
theorem mem2_put (h4 : sg L r ≤ 4) {t : Nat} (ht : t < 1024) {fp : Fp} {v : Nat} (he : .put fp v ∈ lg2 k d ρ c L r t) (hl : l ∈ fp) : mem2 k d ρ c L r M l = .num (bt k d ρ L r l) := by
  have := (lg2_put h4 ht he).2 l hl
  unfold mem2
  rw [dite_eq_right fun ⟨i', hi', hl'⟩ => (this i' (by omega)).1 hl', dite_eq_right fun ⟨i', hi', hl'⟩ => (this i' (by omega)).2 hl', ite_eq_left ⟨t, ht, fp, v, he, hl⟩]
theorem mem2_same (h1 : ∀ i < sg L r, l ∉ mbp c i ∧ l ∉ dsts c L r i) (h2 : ∀ t < 1024, ∀ fp v, .put fp v ∈ lg2 k d ρ c L r t → l ∉ fp) : mem2 k d ρ c L r M l = M l := by
  unfold mem2
  rw [dite_eq_right fun ⟨i', hi', hl'⟩ => (h1 i' hi').1 hl', dite_eq_right fun ⟨i', hi', hl'⟩ => (h1 i' hi').2 hl', ite_eq_right fun ⟨t, ht, fp, v, he, hl⟩ => h2 t ht fp v he hl]
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {r q n : Nat} {es : List Eff}
include h hρ

/-- The loop over the stages. -/
theorem Lw.lp {L N F : Nat} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hN : sg L r ≤ N ∧ N ≤ 4) (hM : Mb0 k d (blk h hρ r) N M) (hrd : ∀ l, Given k l → rd q l) :
    ∀ (m i : Nat) (es : List Eff) (F' : Nat), i + (m + 1) = sg L r → m + 1 ≤ F' → (∀ l, Given k l → ∀ x ∈ es, l ∉ x.locs) →
      Lw (eb h hρ r) M rd q Q n (es ++ (List.range (m + 1)).flatMap fun j => lgS k d ρ (blk h hρ r) L r (i + j)) (T1804 (t := tb h hρ r q) F L (TopK.st L r) (ln L r) (sg L r)) →
        Lw (eb h hρ r) M rd q Q (n + 20 * (m + 1)) es (TopK.lp k d h hρ r q F F' L i)
  | m, i, es, 0, hm, hF, hes, hX => by omega
  | 0, i, es, F' + 1, hm, hF, hes, hX => by
    rw [lp_eq h hρ hr hL hL2 (by omega), ite_eq_left (by omega)]
    exact .tau (Lw.stage h hρ hr hL hL2 (by omega) hN hM hrd hes (by simpa using hX))
  | m + 1, i, es, F' + 1, hm, hF, hes, hX => by
    rw [lp_eq h hρ hr hL hL2 (by omega), ite_eq_right (by omega), show n + 20 * (m + 1 + 1) = n + 20 * (m + 1) + 19 + 1 by ring]
    refine .tau (Lw.stage h hρ hr hL hL2 (by omega) hN hM hrd hes (Lw.lp hr hL hL2 hN hM hrd m (i + 1) _ F' (by omega) (by omega) (fun l hl x hx hl' => ?_) ?_))
    · rcases List.mem_append.1 hx with hx | hx
      · exact hes l hl x hx hl'
      · obtain ⟨o, rfl⟩ := lgS_own hx l hl'
        exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
    · rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map] at hX
      rw [List.append_assoc]
      convert hX using 4
      funext j; exact congrArg _ (by omega)

/-- What a thread does in the phase. -/
theorem Lw.long2 {L N F : Nat} (hF : 4 ≤ F) (hr : r < 8) (hq : q < 1024) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hN : sg L r ≤ N ∧ N ≤ 4) (hM : Mb0 k d (blk h hρ r) N M) (hrd : ∀ l, Given k l → rd q l)
    (hX : Lw (eb h hρ r) M rd q Q n (lg2 k d ρ (blk h hρ r) L r q) (T1804 (t := tb h hρ r q) F L (TopK.st L r) (ln L r) (sg L r))) :
    Lw (eb h hρ r) M rd q Q (n + 84) [] ((T1698 (t := tb h hρ r q) F L (L + 7) (vL L) L).next []) := by
  have hp := (sg_pos hr hL2.1).1
  have h4 := sg_le (r := r) hL2.2
  rw [T1698_next h hρ hr hq hL hL2]
  refine .st (n := n + 83) (elems_lo h (tb h hρ r q) (j := 0) (by omega) (by omega) (.inr ⟨rfl, rfl⟩)) ?_ ?_
  · rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {a b} hij l h1 h2 => ?_
    obtain ⟨_, _, rfl⟩ := lw_mem.1 h1; obtain ⟨_, _, e⟩ := lw_mem.1 h2
    simp only [Loc.byte.injEq] at e; omega
  refine Lw.stR h hρ (n := n + 82) (o := 528 + 4 * q) rfl (by simp; omega) (by simp) (by simp) ?_
  have hu : ((tb h hρ r q).2 : Nat) = q := th_val h hq
  rw [br_ind]
  unfold lg2 at hX
  split
  · rename_i hc
    rw [ite_eq_right hc] at hX
    refine Lw.mono (n := n) ?_ (by omega)
    simp only [hu]
    exact hX
  · rename_i hc
    have hc := not_not.1 hc
    rw [ite_eq_left hc] at hX
    refine Lw.stR h hρ (n := n + 81) (o := 128) rfl (by simp) (by simp) (by simp) (Lw.stR h hρ (n := n + 80) (o := 256) rfl (by simp) (by simp) (by simp) ?_)
    obtain ⟨m, hm⟩ : ∃ m, sg L r = m + 1 := ⟨sg L r - 1, by omega⟩
    refine (Lw.lp h hρ (n := n) hr hL hL2 hN hM hrd m 0 _ F (by omega) (by omega) (fun l hl x hx hl' => ?_) ?_).mono (by omega)
    · refine not_given h (ρ := ρ) (c := blk h hρ r) (.inl (lg2_own (k := k) (d := d) (ρ := ρ) (L := L) (r := r) (q := q) (lg2_mem.2 ?_) l hl')) hl
      simp only [hu] at hx
      simp [show List.range 4 = [0, 1, 2, 3] from rfl] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [.inl ⟨0, by omega, rfl⟩, .inl ⟨1, by omega, rfl⟩, .inl ⟨2, by omega, rfl⟩, .inl ⟨3, by omega, rfl⟩, .inr (.inl rfl), .inr (.inr ⟨hc, .inl rfl⟩), .inr (.inr ⟨hc, .inr (.inl rfl)⟩)]
    · simp only [hu]
      convert hX using 1
      rw [hm]
      simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.nil_append, List.cons_append, List.append_assoc, List.zip_cons_cons, List.zip_nil_right, Nat.zero_add, List.singleton_append, show List.range 1 = [0] from rfl]
      rfl

/-- The memory after the second phase: the block's words are 0, and the staged scores are there or on their way, each stage's mbarrier armed. -/
structure Stg (k : KLaunch) (d : KDecoded) (ρ c L r : Nat) (M : Mem) : Prop where
  given : ∀ l, Given k l → M l = mem0 k d l
  plain : ∀ l, Shr c l → ¬Dl k c l → (∀ o < 32, l ≠ sr c o) → (M l).plain
  mb : ∀ i < sg L r, ∀ l ∈ mbp c i, M l = .armed (mbp c i)
  score : ∀ p < 8 * ((ln L r + 7) / 8), ∀ j < 2, M (sr c (17024 + 2 * p + j)) = .num (val k d ρ L (st L r + p) / 256 ^ j % 256) ∨ M (sr c (17024 + 2 * p + j)) = .pend (mbp c (p / 16384)) (val k d ρ L (st L r + p) / 256 ^ j % 256)
  hist : ∀ x < 1024, Holds4 M c (528 + 4 * x) 0
  above : Holds4 M c 128 0
  equal : Holds4 M c 256 0
  loc : ∀ q < 1024, ∀ j < 4, ∀ i < 4, M (.byte depot.name (some (c, some q)) (16 + 4 * j + i)) = .num 0

theorem half_into {R : Loc → Prop} {a o v : Nat} (ha : a = win k (tb h hρ r q) + (1280 + o)) (h2 : o + 2 ≤ 156416) (h4 : o % 2 = 0) (hR : ∀ l ∈ hw (blk h hρ r) o, R l) : (Act.st (.sp .shared) 2 a [v]).into (eb h hρ r q) R := by
  intro fps he fp hf l hl
  rw [h.elems_sr _ (o := o) ha (by simpa using h2) (by simp) (by simpa using h4) (by simp)] at he
  cases he
  refine hR l ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
  have : i = 0 := by simpa using hi
  subst this
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
  exact hw_mem.2 ⟨j, List.mem_range.1 hj, by rw [Nat.zero_mul, Nat.add_zero]; rfl⟩

/-- What a thread may be told, the tail's stores stay. -/
theorem Free.tl {R : Loc → Prop} {z o g b m : Nat} {X : Tree} (hz : z = win k (tb h hρ r q) + (1280 + o)) (ho : o + 16 ≤ 156416) (ho2 : o % 2 = 0) (hR : ∀ j < 8, ∀ l ∈ hw (blk h hρ r) (o + 2 * j), R l)
    (hX : Free (eb h hρ r q) (mem0 k d) (Given k) R (fun _ => False) [] (0 + 1024 * 0) 0 X) : ∀ (n' j v : Nat), n' + j = 7 → Free (eb h hρ r q) (mem0 k d) (Given k) R (fun _ => False) [] (0 + 1024 * 0) 0 (tlT z g b m X n' j v)
  | 0, j, v, hj => .inr (.inl ⟨half_into h hρ (o := o + 2 * j) (by omega) (by omega) (by omega) (hR j (by omega)), fun _ _ => hX⟩)
  | n' + 1, j, v, hj => .inr (.inl ⟨half_into h hρ (o := o + 2 * j) (by omega) (by omega) (by omega) (hR j (by omega)), fun _ _ =>
      Free.br' (fun _ => .inr (.inl ⟨trivial, fun _ _ => Free.tl hz ho ho2 hR hX n' (j + 1) _ (by omega)⟩)) fun _ => Free.tl hz ho ho2 hR hX n' (j + 1) _ (by omega)⟩)

theorem Free.lp {R : Loc → Prop} {L F : Nat} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hR : ∀ i < sg L r, ∀ e ∈ lgS k d ρ (blk h hρ r) L r i, ∀ l ∈ e.locs, R l)
    (hX : Free (eb h hρ r q) (mem0 k d) (Given k) R (fun _ => False) [] (0 + 1024 * 0) 0 (T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r))) :
    ∀ (F' i : Nat), i < sg L r → Free (eb h hρ r q) (mem0 k d) (Given k) R (fun _ => False) [] (0 + 1024 * 0) 0 (TopK.lp k d h hρ r q F F' L i)
  | 0, i, hi => trivial
  | F' + 1, i, hi => by
    have h4 := sg_le (r := r) hL2.2
    rw [lp_eq h hρ hr hL hL2 hi]
    have hX' : Free (eb h hρ r q) (mem0 k d) (Given k) R (fun _ => False) [] (0 + 1024 * 0) 0 (if i + 1 = sg L r then T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else TopK.lp k d h hρ r q F F' L (i + 1)) := by
      split
      · exact hX
      · exact Free.lp hr hL hL2 hR hX F' (i + 1) (by omega)
    generalize (if i + 1 = sg L r then T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else TopK.lp k d h hρ r q F F' L (i + 1)) = X at *
    have hlm : lm L r i = min (ln L r - 16384 * i) 16384 := rfl
    have hm := hR i hi
    have hE : ∀ l ∈ mbp (blk h hρ r) i, R l := fun l hl => by
      by_cases hc : lm L r i / 8 = 0
      · exact hm _ (lgS_mem.2 (.inr (.inl ⟨hc, rfl⟩))) l hl
      · exact hm _ (lgS_mem.2 (.inr (.inr ⟨hc, .inr rfl⟩))) l hl
    have hexp (tx : Nat) : Free (eb h hρ r q) (mem0 k d) (Given k) R (fun _ => False) [] (0 + 1024 * 0) 0 (.act (.expect (win k (tb h hρ r q) + (1280 + 8 * i)) 1 tx) fun _ => X) := by
      refine .inr (.inl ⟨fun fp he l hl => ?_, fun _ _ => hX'⟩)
      have : (eb h hρ r q).mbar (.sp .shared) _ = some fp := he
      rw [mbar_at h hρ rfl (by omega)] at this
      cases this; exact hE l hl
    have hY : Free (eb h hρ r q) (mem0 k d) (Given k) R (fun _ => False) [] (0 + 1024 * 0) 0 (br (ind (lm L r i / 8 = 0)) (.act (.copy (win k (tb h hρ r q) + (1280 + (17024 + 32768 * i))) (sbase k ρ + 2 * (st L r + 16384 * i)) (16 * (lm L r i / 8)) (win k (tb h hρ r q) + (1280 + 8 * i))) fun _ => .act (.expect (win k (tb h hρ r q) + (1280 + 8 * i)) 1 (16 * (lm L r i / 8))) fun _ => X) (.act (.expect (win k (tb h hρ r q) + (1280 + 8 * i)) 1 0) fun _ => X)) := by
      refine Free.br' (fun hc => ?_) fun _ => hexp _
      have hc := ind_eq.1 hc
      refine .inr (.inl ⟨⟨fun fp he l hl => ?_, fun fp he l hl => ?_⟩, fun _ _ => hexp _⟩)
      · rw [Nat.mod_eq_of_lt (by omega)] at he
        rw [h.bytes_sr _ (o := 17024 + 32768 * i) rfl (by omega) rfl (by omega) (by omega)] at he
        cases he
        exact hm _ (lgS_mem.2 (.inr (.inr ⟨hc, .inl rfl⟩))) l (List.mem_append_left _ hl)
      · have : (eb h hρ r q).mbar (.sp .shared) _ = some fp := he
        rw [mbar_at h hρ rfl (by omega)] at this
        cases this; exact hE l hl
    refine Free.br' (fun hc => .inr (.inl ⟨trivial, fun _ _ => ?_⟩)) fun _ => hY
    have hc := ind_eq.1 hc
    exact Free.tl h hρ (o := 17024 + 32768 * i + 16 * (lm L r i / 8)) (by omega) (by omega) (by omega) (fun j hj l hl => hm _ (lgS_mem.2 (.inl ⟨hc, j, hj, rfl⟩)) l hl) hY 7 0 _ rfl

theorem long2 {F L B n : Nat} {Fin : Mem → (Nat → Tree) → Prop} {M : Mem} {Ts : Nat → Tree} (hF : 4 ≤ F) (hr : r < 8) (hL : L = length k ρ) (hL3 : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hM : Mb0 k d (blk h hρ r) ((vL L + 16383) / 16384) M)
    (hT : ∀ q < 1024, Ts q = (T1698 (t := tb h hρ r q) F L (L + 7) (vL L) L).next [])
    (next : ∀ M Ts, Stg k d ρ (blk h hρ r) L r M → (∀ q < 1024, Ts q = (T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []) → Fst h hρ r (B + 86) n 2 Fin M Ts) :
    Fst h hρ r (B + 86) (n + 1) 1 Fin M Ts := by
  have hN : sg L r ≤ (vL L + 16383) / 16384 ∧ (vL L + 16383) / 16384 ≤ 4 := ⟨sg_mb hL2.1, by unfold vL; omega⟩
  generalize (vL L + 16383) / 16384 = N at *
  have h4 := sg_le (r := r) hL2.2
  let Te (q : Nat) : Tree := T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)
  let lg (q : Nat) := lg2 k d ρ (blk h hρ r) L r q
  have hDl {l : Loc} : Dl k (blk h hρ r) l ↔ ∃ i < sg L r, l ∈ mbp (blk h hρ r) i ∨ l ∈ dsts (blk h hρ r) L r i := by
    unfold Dl
    rw [blk_row h hρ r, blk_rk h hρ hr, ← hL]
    exact and_iff_right (by rw [toInt_small (by omega)]; omega)
  refine .inr ⟨fun q l => ∃ e ∈ lg q, l ∈ e.locs, fun _ => False, [], 0, 0, _, Phase.lanes (B := B + 85) (P := fun q es T => es = lg q ∧ T = Te q) (fun q hq => ?_) (fun q hq => ?_) (fun q es T hP => by rw [hP.2]; exact rfl) (fun es Ts' hP => ?_) fun es fin Ts' hP => ?_⟩
  · rw [hT q hq, T1698_next h hρ hr hq hL3 hL2]
    have hu : ((tb h hρ r q).2 : Nat) = q := th_val h hq
    have hX : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => ∃ e ∈ lg q, l ∈ e.locs) (fun _ => False) [] (0 + 1024 * 0) 0 (Te q) := .inl rfl
    refine .inr (.inl ⟨fun fps he fp hf l hl => ?_, fun _ _ => .inr (.inl ⟨st_intoR h hρ (o := 528 + 4 * q) rfl (by simp; omega) (by simp) (by simp) fun i hi l hl => ?_, fun _ _ => Free.br' (fun hc => ?_) fun _ => hX⟩)⟩)
    · rw [show ([0, 0, 0, 0] : List Nat).length = 4 from rfl, elems_lo h (tb h hρ r q) (j := 0) (by omega) (by omega) (.inr ⟨rfl, rfl⟩)] at he
      cases he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
      rw [hu, Nat.zero_add] at hl
      exact ⟨_, lg2_mem.2 (.inl ⟨i, List.mem_range.1 hi, rfl⟩), hl⟩
    · obtain rfl : i = 0 := by simpa using hi
      exact ⟨_, lg2_mem.2 (.inr (.inl rfl)), hl⟩
    · have hc := not_not.1 (ind_eq.1 hc)
      refine .inr (.inl ⟨st_intoR h hρ (o := 128) rfl (by simp) (by simp) (by simp) fun i hi l hl => ?_, fun _ _ => .inr (.inl ⟨st_intoR h hρ (o := 256) rfl (by simp) (by simp) (by simp) fun i hi l hl => ?_, fun _ _ =>
        Free.lp h hρ hr hL3 hL2 (fun i hi e he l hl => ⟨e, lg2_mem.2 (.inr (.inr ⟨hc, .inr (.inr ⟨i, hi, he⟩)⟩)), hl⟩) hX F 0 (sg_pos hr hL2.1).1⟩)⟩)
      · obtain rfl : i = 0 := by simpa using hi
        exact ⟨_, lg2_mem.2 (.inr (.inr ⟨hc, .inl rfl⟩)), hl⟩
      · obtain rfl : i = 0 := by simpa using hi
        exact ⟨_, lg2_mem.2 (.inr (.inr ⟨hc, .inr (.inl rfl)⟩)), hl⟩
  · rw [hT q hq]
    refine (Lw.long2 h hρ (n := 0) hF hr hq hL3 hL2 hN hM (fun l hl => ⟨rdF_given h hρ hl, fun _ _ hD => ?_, id, by simp, fun t' _ _ ⟨e, he, h'⟩ => ?_⟩) (.stop ⟨rfl, rfl⟩ rfl)).mono (by omega)
    · obtain ⟨o, rfl⟩ := hD.sr; exact not_given h (ρ := ρ) (c := blk h hρ r) (.inl ⟨_, _, _, rfl⟩) hl
    · exact not_given h (ρ := ρ) (.inl (lg2_own he l h')) hl
  · have hin {t : Nat} (ht : t < 1024) {y : Eff} (hy : y ∈ es t) : y ∈ lg t := by rwa [(hP t ht).1] at hy
    refine ⟨⟨fun t ht t' ht' hne x hx y hy => (disj_together (lg2_apart h4 ht ht' hne (hin ht hx) (hin ht' hy))).1, fun t ht => by rw [(hP t ht).1]; exact lg2_follow h4⟩, fun l ⟨t, ht, y, hy, hl⟩ => lg2_own (hin ht hy) l hl, fun t ht fp v hy => ⟨fun l hl => ?_, fun _ _ l hl hD => ?_⟩, fun t ht ls ld mb hy l hl => ?_, fun t ht fp m hy => ?_, fun t ht fp tx hy l hl => rdF_own h hρ hr (lg2_own (hin ht hy) l hl)⟩
    · rw [hM.rest l fun i hi => ((lg2_put h4 ht (hin ht hy)).2 l hl i (by omega)).1]
      exact mem0_shr h hρ (lg2_own (hin ht hy) l hl)
    · obtain ⟨i, hi, hD⟩ := hDl.1 hD
      have := (lg2_put h4 ht (hin ht hy)).2 l hl i (by omega)
      exact hD.elim this.1 this.2
    · rcases lg2_mem.1 (hin ht hy) with ⟨j, _, e⟩ | e | ⟨h0, e | e | ⟨i, hi, he⟩⟩
      iterate 4 (cases e)
      rcases lgS_mem.1 he with ⟨hm, j, hj, e⟩ | ⟨_, e⟩ | ⟨_, e | e⟩ <;> cases e
      exact srcs_given h hρ hr hL3 hL2 hi l hl
    · rcases lg2_mem.1 (hin ht hy) with ⟨j, _, e⟩ | e | ⟨h0, e | e | ⟨i, hi, he⟩⟩
      iterate 4 (cases e)
      rcases lgS_mem.1 he with ⟨hm, j, hj, e⟩ | ⟨_, e⟩ | ⟨_, e | e⟩ <;> cases e
  · have hin {t : Nat} (ht : t < 1024) {y : Eff} (hy : y ∈ es t) : y ∈ lg t := by rwa [(hP t ht).1] at hy
    have his {t : Nat} (ht : t < 1024) {y : Eff} (hy : y ∈ lg t) : y ∈ es t := by rwa [(hP t ht).1]
    have hs {i : Nat} (hi : i < sg L r) {y : Eff} (hy : y ∈ lgS k d ρ (blk h hρ r) L r i) : y ∈ es 0 := his (by omega) (lg2_mem.2 (.inr (.inr ⟨rfl, .inr (.inr ⟨i, hi, hy⟩)⟩)))
    refine ⟨mem2 k d ρ (blk h hρ r) L r M, fun l => ?_, .inr ⟨⟨3503, fun q hq => by rw [(hP q hq).2]; exact ⟨_, rfl⟩⟩, fun Ts'' hT'' => next _ _ ?_ fun q hq => by rw [hT'' q hq, (hP q hq).2]⟩⟩
    · by_cases c1 : ∃ i < sg L r, l ∈ mbp (blk h hρ r) i
      · obtain ⟨i, hi, hl⟩ := c1
        rw [mem2_mb hi hl]
        by_cases hc : lm L r i / 8 = 0
        · refine .arm (tx := 0) (t := 0) (hM.mb i (by omega) l hl) hl (by omega) (hs hi (lgS_mem.2 (.inr (.inl ⟨hc, rfl⟩)))) (.inl ⟨rfl, fun t' ht' s dst hy => ?_⟩)
          rcases lg2_kind (hin ht' hy) (l := l) (List.mem_append_right _ hl) with ⟨_, _, e⟩ | ⟨i', hi', h0, _⟩
          · cases e
          · rcases lg2_mem.1 (hin ht' hy) with ⟨j, _, e⟩ | e | ⟨h0, e | e | ⟨i', hi', he⟩⟩
            iterate 4 (cases e)
            rcases lgS_mem.1 he with ⟨hm, j, hj, e⟩ | ⟨_, e⟩ | ⟨hc', e | e⟩ <;> try cases e
            injection e with _ _ e
            by_cases hii : i = i'
            · subst hii; exact hc' hc
            · have hl0 := hl; rw [e] at hl; exact mbp_disj hii l hl0 hl
        · exact .arm (t := 0) (hM.mb i (by omega) l hl) hl (by omega) (hs hi (lgS_mem.2 (.inr (.inr ⟨hc, .inr rfl⟩)))) (.inr ⟨_, _, hs hi (lgS_mem.2 (.inr (.inr ⟨hc, .inl rfl⟩))), by simp [dsts]⟩)
      by_cases c2 : ∃ i < sg L r, l ∈ dsts (blk h hρ r) L r i
      · obtain ⟨i, hi, hl⟩ := c2
        rw [mem2_dst h4 hi hl]
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
        have hj := List.mem_range.1 hj
        have hc : lm L r i / 8 ≠ 0 := by omega
        have hgv := srcs_given h hρ hr hL3 hL2 hi (gb k (sbase k ρ + 2 * (st L r + 16384 * i) + j)) (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
        refine .copied (t := 0) (i := j) (s := gb k (sbase k ρ + 2 * (st L r + 16384 * i) + j)) (by omega) (hs hi (lgS_mem.2 (.inr (.inr ⟨hc, .inl rfl⟩)))) (by simp [dsts, hj]) (by simp [srcs, hj]) ?_ fun t' ht' x hx hl' => ?_
        · have hlm : lm L r i = min (ln L r - 16384 * i) 16384 := rfl
          have hge := ln_end hr hL2.1
          have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
          have e1 : sbase k ρ + 2 * (st L r + 16384 * i) + j = sbase k ρ + (2 * (st L r + 16384 * i) + j) := by omega
          obtain ⟨b, hb⟩ := mem0_known h hgv
          have h2 := (hby_at h hρ (M := mem0 k d) (fun _ _ => rfl) (j := 2 * (st L r + 16384 * i) + j) (by omega) (ps := [])).2
          rw [← e1, hb] at h2
          rw [hM.rest _ fun i' _ hl' => by obtain ⟨_, _, e⟩ := mbp_mem.1 hl'; rw [e] at hgv; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hgv, hb]
          congr 1
          rw [Option.some.inj h2, bt_sr, ite_eq_left (by omega), show st L r + (17024 + 32768 * i + j - 17024) / 2 = st L r + 16384 * i + j / 2 by omega, show (17024 + 32768 * i + j - 17024) % 2 = j % 2 by omega]
          unfold val
          rw [ite_eq_left (by omega)]
          unfold sco
          have hlt (a : Nat) : hby k d a < 256 := by unfold hby; split <;> omega
          have h5 := hlt (sbase k ρ + 2 * (st L r + 16384 * i + j / 2)); have h6 := hlt (sbase k ρ + 2 * (st L r + 16384 * i + j / 2) + 1)
          rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2
          · rw [hj2, show sbase k ρ + 2 * (st L r + 16384 * i) + j = sbase k ρ + 2 * (st L r + 16384 * i + j / 2) by omega]; omega
          · rw [hj2, show sbase k ρ + 2 * (st L r + 16384 * i) + j = sbase k ρ + 2 * (st L r + 16384 * i + j / 2) + 1 by omega]; omega
        · rcases lg2_kind (hin ht' hx) hl' with ⟨fp, v, rfl⟩ | ⟨i', hi', h0, hl2 | ⟨hl2, rfl⟩⟩
          · exact (((lg2_put h4 ht' (hin ht' hx)).2 _ hl' i (by omega)).2 hl).elim
          · exact (c1 ⟨i', hi', hl2⟩).elim
          · by_cases hii : i = i'
            · subst hii; exact ⟨rfl, h0⟩
            · exact (dsts_disj hii _ hl hl2).elim
      · by_cases c3 : ∃ t < 1024, ∃ fp v, .put fp v ∈ lg t ∧ l ∈ fp
        · obtain ⟨t, ht, fp, v, he, hl⟩ := c3
          rw [mem2_put h4 ht he hl]
          refine .put ⟨t, ht, _, his ht he, hl⟩ fun t' ht' x hx hl' => ?_
          rcases lg2_kind (hin ht' hx) hl' with ⟨fp', v', rfl⟩ | ⟨i', hi', h0, hl2 | ⟨hl2, rfl⟩⟩
          · obtain ⟨i, h1, h2⟩ := lg2_bt h4 ht' (hin ht' hx) hl'
            exact ⟨fp', v', i, rfl, h1, h2⟩
          · exact (c1 ⟨i', hi', hl2⟩).elim
          · exact (c2 ⟨i', hi', hl2⟩).elim
        · rw [mem2_same (fun i hi => ⟨fun h' => c1 ⟨i, hi, h'⟩, fun h' => c2 ⟨i, hi, h'⟩⟩) fun t ht fp v he hl => c3 ⟨t, ht, fp, v, he, hl⟩]
          refine .same fun ⟨t', ht', x, hx, hl'⟩ => ?_
          rcases lg2_kind (hin ht' hx) hl' with ⟨fp', v', rfl⟩ | ⟨i', hi', h0, hl2 | ⟨hl2, rfl⟩⟩
          · exact c3 ⟨t', ht', fp', v', hin ht' hx, hl'⟩
          · exact (c1 ⟨i', hi', hl2⟩).elim
          · exact (c2 ⟨i', hi', hl2⟩).elim
    · have h0 {q o : Nat} (hq : q < 1024) (ho : o + 4 ≤ 17024) (he : .put (wd (blk h hρ r) o) 0 ∈ lg q) : Holds4 (mem2 k d ρ (blk h hρ r) L r M) (blk h hρ r) o 0 := fun j hj => by
        rw [mem2_put h4 hq he (wd_mem.2 ⟨j, hj, rfl⟩), bt_sr, ite_eq_right (by omega), Nat.zero_div]
      have hshr {l : Loc} (hl : ¬Shr (blk h hρ r) l) : mem2 k d ρ (blk h hρ r) L r M l = M l :=
        mem2_same (fun i _ => ⟨fun h' => hl (by obtain ⟨_, _, rfl⟩ := mbp_mem.1 h'; exact ⟨_, _, _, rfl⟩), fun h' => hl (by obtain ⟨_, _, rfl⟩ := List.mem_map.1 h'; exact ⟨_, _, _, rfl⟩)⟩) fun t ht fp v he h' => hl (lg2_own he l h')
      refine ⟨fun l hl => ?_, fun l hl hD hl2 => ?_, fun i hi l hl => mem2_mb hi hl, fun p hp j hj => ?_, fun x hx => h0 hx (by omega) (lg2_mem.2 (.inr (.inl rfl))), h0 (q := 0) (by omega) (by omega) (lg2_mem.2 (.inr (.inr ⟨rfl, .inl rfl⟩))), h0 (q := 0) (by omega) (by omega) (lg2_mem.2 (.inr (.inr ⟨rfl, .inr (.inl rfl)⟩))), fun q hq j hj i hi => ?_⟩
      · rw [hshr fun hs => not_given h (ρ := ρ) (.inl hs) hl]
        exact hM.rest l fun i _ hl' => by obtain ⟨_, _, rfl⟩ := mbp_mem.1 hl'; exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
      · by_cases c3 : ∃ t < 1024, ∃ fp v, .put fp v ∈ lg t ∧ l ∈ fp
        · obtain ⟨t, ht, fp, v, he, hl⟩ := c3
          rw [mem2_put h4 ht he hl]; trivial
        · rw [mem2_same (fun i hi => ⟨fun h' => hD (hDl.2 ⟨i, hi, .inl h'⟩), fun h' => hD (hDl.2 ⟨i, hi, .inr h'⟩)⟩) fun t ht fp v he hl => c3 ⟨t, ht, fp, v, he, hl⟩, hM.rest l fun i hi h' => ?_]
          · exact mem0_shr h hρ hl
          · obtain ⟨j, hj, rfl⟩ := mbp_mem.1 h'; exact hl2 _ (by omega) rfl
      · have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
        have hi : p / 16384 < sg L r := by omega
        have hlm : lm L r (p / 16384) = min (ln L r - 16384 * (p / 16384)) 16384 := rfl
        have hb : bt k d ρ L r (sr (blk h hρ r) (17024 + 2 * p + j)) = val k d ρ L (st L r + p) / 256 ^ j % 256 := by
          rw [bt_sr, ite_eq_left (by omega), show (17024 + 2 * p + j - 17024) / 2 = p by omega, show (17024 + 2 * p + j - 17024) % 2 = j by omega]
        by_cases hc : p % 16384 < 8 * (lm L r (p / 16384) / 8)
        · refine .inr ?_
          rw [mem2_dst h4 hi (List.mem_map.2 ⟨2 * (p % 16384) + j, List.mem_range.2 (by omega), by congr 1; omega⟩), hb]
        · refine .inl ?_
          rw [mem2_put h4 (t := 0) (by omega) (lg2_mem.2 (.inr (.inr ⟨rfl, .inr (.inr ⟨p / 16384, hi, lgS_mem.2 (.inl ⟨by omega, p % 16384 - 8 * (lm L r (p / 16384) / 8), by omega, rfl⟩)⟩)⟩))) (hw_mem.2 ⟨j, hj, by congr 1; omega⟩), hb]
      · rw [mem2_put h4 hq (lg2_mem.2 (.inl ⟨j, hj, rfl⟩)) (lw_mem.2 ⟨i, hi, rfl⟩)]; rfl
end
end Lachesis.TopK
#print axioms Lachesis.TopK.long2

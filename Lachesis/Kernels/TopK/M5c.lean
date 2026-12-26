import Kernels.TopK.M5b
import Kernels.TopK.Tickets

/-! # The scatter's log -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

theorem Sc.mem {ρ c L thr ab q m : Nat} {tie : Bool} {R x : Nat → Nat} {e : Eff} (h1 : ∀ i < m, ix q i < L) (he : e ∈ (List.range m).flatMap fun i => ev k ρ c thr ab tie R q i (x i)) :
    ∃ i < m, ix q i < L ∧ e ∈ ev k ρ c thr ab tie R q i (x i) := by
  obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
  exact ⟨i, List.mem_range.1 hi, h1 i (List.mem_range.1 hi), he⟩

theorem ticks_flat {fp : Fp} {l : List Nat} {f : Nat → List Eff} : ticksAt fp (l.flatMap f) = l.flatMap fun i => ticksAt fp (f i) := by
  unfold ticksAt; rw [List.filterMap_flatMap]

theorem ticks_ev {ρ c thr ab q i x : Nat} {tie : Bool} {R : Nat → Nat} :
    ticksAt (wd c 0) (ev k ρ c thr ab tie R q i x) = (if thr < bn R i then [(.alu (.add 32), 1, x)] else []) ∧ ticksAt (wd c 128) (ev k ρ c thr ab tie R q i x) = if bn R i = thr then [(.alu (.add 32), 1, x)] else [] := by
  classical
  have h1 : wd c 128 ≠ wd c 0 := fun h => by have := wd_inj h; omega
  unfold ev ticksAt
  constructor
  · by_cases hb : thr < bn R i
    · simp only [hb, ↓reduceIte]; split <;> simp
    · by_cases hb' : bn R i = thr
      · simp only [hb', lt_irrefl, ↓reduceIte]; cases tie <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> simp [h1]
      · simp [hb, hb']
  · by_cases hb : thr < bn R i
    · simp only [hb, ↓reduceIte, show ¬bn R i = thr by omega]; split <;> simp [h1.symm]
    · by_cases hb' : bn R i = thr
      · simp only [hb', lt_irrefl, ↓reduceIte]; cases tie <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> simp
      · simp [hb, hb']

theorem flat_filter {m : Nat} {P : Nat → Prop} [DecidablePred P] {x : Nat → Nat} : ((List.range m).flatMap fun i => if P i then [((.alu (.add 32), 1, x i) : AtomOp × Nat × Nat)] else []) = ((List.range m).filter fun i => P i).map fun i => (.alu (.add 32), 1, x i) := by
  induction List.range m with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, ih]
    by_cases h : P i
    · rw [ite_eq_left h, List.filter_cons_of_pos (by simpa using h)]; rfl
    · rw [ite_eq_right h, List.filter_cons_of_neg (by simpa using h)]; rfl

/-- Up to where the row ends is all of the sixteen that lie in it. -/
theorem range_slots {q m L : Nat} {P : Nat → Prop} [DecidablePred P] (hm : m ≤ 16) (h1 : ∀ i < m, ix q i < L) (hL : m = 16 ∨ L ≤ ix q m) :
    ((List.range m).filter fun i => P i) = (List.range 16).filter fun i => ix q i < L ∧ P i := by
  obtain ⟨j, hj⟩ : ∃ j, 16 = m + j := ⟨16 - m, by omega⟩
  rw [hj, List.range_add, List.filter_append]
  have : ((List.map (fun x => m + x) (List.range j)).filter fun i => decide (ix q i < L ∧ P i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi
    have := List.mem_range.1 hi'
    rcases hL with hL | hL
    · omega
    · have : L ≤ ix q (m + i') := by unfold ix at hL ⊢; omega
      simp; omega
  rw [this, List.append_nil]
  exact List.filter_congr fun i hi => by simp [h1 i (List.mem_range.1 hi)]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ
theorem outw_wd {i c o : Nat} (hi : i < 2048) : Disj (outw k ρ i) (wd c o) := fun l h1 h2 => by
  obtain ⟨_, _, e⟩ := mine_heap h (outw_mine h hρ hi l h1)
  obtain ⟨j, _, e'⟩ := wd_mem.1 h2
  rw [e'] at e; cases e

/-- **What the scatter does**: its logs go together, and a tied score's ticket names its place. -/
theorem scatter {L thr : Nat} {tie : Bool} {R : Nat → Nat → Nat} {M : Mem} {es : Nat → List Eff} {fin : Fp → Nat} (hL : L ≤ 16384) (hthr : IsThr R L thr) (hf : Linear M es fin)
    (h0 : Holds4 M (blk h hρ 0) 0 0) (h1 : Holds4 M (blk h hρ 0) 128 0) (hR : ∀ q < 1024, Halves k d ρ L q (R q)) (hes : ∀ q < 1024, ∃ m ≤ 16, (m = 16 ∨ L ≤ ix q m) ∧ Sc k ρ (blk h hρ 0) L thr (L - cum R L (thr + 1)) tie (R q) q m (es q)) :
    (∀ q < 1024, ∀ e ∈ es q, Wordy e ∧ ∀ l ∈ e.locs, Own0 k ρ (blk h hρ 0) l) ∧ (∀ q < 1024, ∀ q' < 1024, ∀ e ∈ es q, ∀ e' ∈ es q', Agree e e') ∧
      (∃ f : Nat → Nat, (∀ j < L - cum R L (thr + 1), f j < L ∧ thr < bin12 k d ρ (f j) ∧ (j < 2048 → ∃ q < 1024, .put (outw k ρ j) (f j) ∈ es q)) ∧ (∀ i < L - cum R L (thr + 1), ∀ j < L - cum R L (thr + 1), f i = f j → i = j) ∧ ∀ p < L, thr < bin12 k d ρ p → ∃ j < L - cum R L (thr + 1), f j = p) ∧
      ∃ g : Nat → Nat, (∀ j < hst R L thr, g j < L ∧ bin12 k d ρ (g j) = thr ∧ (tie = true → j < 2048 → ∃ q < 1024, .put (wd (blk h hρ 0) (288 + 8 * j)) (g j) ∈ es q ∧ .put (wd (blk h hρ 0) (288 + 8 * j + 4)) (sco k d ρ (g j) * 65536) ∈ es q) ∧
        (tie = false → L - cum R L (thr + 1) + j < 2048 → ∃ q < 1024, .put (outw k ρ (L - cum R L (thr + 1) + j)) (g j) ∈ es q)) ∧ (∀ i < hst R L thr, ∀ j < hst R L thr, g i = g j → i = j) ∧ ∀ p < L, bin12 k d ρ p = thr → ∃ j < hst R L thr, g j = p := by
  have : ∀ q, ∃ m, ∃ x : Nat → Nat, q < 1024 → m ≤ 16 ∧ (m = 16 ∨ L ≤ ix q m) ∧ (∀ i < m, ix q i < L) ∧ (∀ i, x i < 2 ^ 32) ∧ es q = (List.range m).flatMap fun i => ev k ρ (blk h hρ 0) thr (L - cum R L (thr + 1)) tie (R q) q i (x i) := fun q => by
    by_cases hq : q < 1024
    · obtain ⟨m, hm, hm', h2, x, h3, h4⟩ := hes q hq; exact ⟨m, x, fun _ => ⟨hm, hm', h2, h3, h4⟩⟩
    · exact ⟨0, fun _ => 0, fun h => absurd h hq⟩
  choose m x hx using this
  -- tickets of the higher bins and of the threshold's
  have t0 := tickets hf h0 ((slots L).filter fun p => thr < bin R p) x (fun q => (List.range 16).filter fun i => ix q i < L ∧ thr < bn (R q) i) (fun q hq => by
      obtain ⟨g1, g2, g3, g4, g5⟩ := hx q hq
      rw [g5, ticks_flat]; simp only [(ticks_ev).1]
      rw [flat_filter, range_slots g1 g3 g2]) (fun q => List.nodup_range.filter _) (fun q i => by rw [Finset.mem_filter, mem_slots]; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, bin]; tauto) (by rw [above_card hL]; omega)
  have t1 := tickets hf h1 ((slots L).filter fun p => bin R p = thr) x (fun q => (List.range 16).filter fun i => ix q i < L ∧ bn (R q) i = thr) (fun q hq => by
      obtain ⟨g1, g2, g3, g4, g5⟩ := hx q hq
      rw [g5, ticks_flat]; simp only [(ticks_ev).2]
      rw [flat_filter, range_slots g1 g3 g2]) (fun q => List.nodup_range.filter _) (fun q i => by rw [Finset.mem_filter, mem_slots]; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, bin]; tauto) (by rw [← hst_card]; exact (hst_le R L thr).trans_lt (by decide))
  rw [above_card hL] at t0
  rw [← hst_card] at t1
  obtain ⟨a0, b0, c0⟩ := t0
  obtain ⟨a1, b1, c1⟩ := t1
  have hst' := hst_le R L thr
  -- what an effect of a log is
  have mem {q : Nat} (hq : q < 1024) {e : Eff} (he : e ∈ es q) : ∃ i, ((q, i) ∈ ((slots L).filter fun p => thr < bin R p) ∧ (e = .tick (wd (blk h hρ 0) 0) (.alu (.add 32)) 1 (x q i) ∨ x q i < 2048 ∧ e = .put (outw k ρ (x q i)) (ix q i))) ∨
      (q, i) ∈ ((slots L).filter fun p => bin R p = thr) ∧ (e = .tick (wd (blk h hρ 0) 128) (.alu (.add 32)) 1 (x q i) ∨ x q i < 2048 ∧ (e = .put (wd (blk h hρ 0) (288 + 8 * x q i)) (ix q i) ∨ e = .put (wd (blk h hρ 0) (288 + 8 * x q i + 4)) (sv (R q) i)) ∨
        x q i + (L - cum R L (thr + 1)) < 2048 ∧ e = .put (outw k ρ (x q i + (L - cum R L (thr + 1)))) (ix q i)) := by
    obtain ⟨g1, g2, g3, g4, g5⟩ := hx q hq
    rw [g5] at he
    obtain ⟨i, hi, hiL, he⟩ := Sc.mem g3 he
    have hs : (q, i) ∈ slots L := mem_slots.2 ⟨hq, by omega, hiL⟩
    unfold ev at he
    refine ⟨i, ?_⟩
    split at he
    · rename_i hb
      refine .inl ⟨Finset.mem_filter.2 ⟨hs, hb⟩, ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact .inl rfl
      · split at he
        · exact .inr ⟨‹_›, List.mem_singleton.1 he⟩
        · cases he
    · split at he
      · rename_i hb
        have hc : (q, i) ∈ ((slots L).filter fun p => bin R p = thr) := Finset.mem_filter.2 ⟨hs, hb⟩
        have hxl := a1 _ hc
        simp only at hxl
        refine .inr ⟨hc, ?_⟩
        rcases List.mem_cons.1 he with rfl | he
        · exact .inl rfl
        · split at he
          · split at he
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              exact .inr (.inl ⟨‹_›, he⟩)
            · cases he
          · rw [Nat.mod_eq_of_lt (by omega)] at he
            split at he
            · exact .inr (.inr ⟨‹_›, List.mem_singleton.1 he⟩)
            · cases he
      · cases he
  refine ⟨fun q hq e he => ?_, fun q hq q' hq' e he e' he' => ?_, ?_⟩
  · obtain ⟨i, ⟨-, rfl | ⟨h2, rfl⟩⟩ | ⟨-, rfl | ⟨h2, rfl | rfl⟩ | ⟨h2, rfl⟩⟩⟩ := mem hq he
    · exact ⟨wd_nodup, fun l hl => wd_own hl⟩
    · exact ⟨outw_nodup h hρ h2, fun l hl => .inr (outw_mine h hρ h2 l hl)⟩
    · exact ⟨wd_nodup, fun l hl => wd_own hl⟩
    · exact ⟨wd_nodup, fun l hl => wd_own hl⟩
    · exact ⟨wd_nodup, fun l hl => wd_own hl⟩
    · exact ⟨outw_nodup h hρ h2, fun l hl => .inr (outw_mine h hρ h2 l hl)⟩
  · -- places of the output: a higher bin's tickets first, then the threshold's
    have oo {g g' c c' : Nat} (hg : g < 2048) (hg' : g' < 2048) (hc : g = g' → c = c') : Agree (.put (outw k ρ g) c) (.put (outw k ρ g') c') := by
      by_cases he : g = g'
      · exact .inr ⟨by rw [he], hc he⟩
      · exact .inl (outw_disj h hρ hg hg' he)
    have ow {g o : Nat} {op a v c} (hg : g < 2048) : Agree (.put (outw k ρ g) c) (.tick (wd (blk h hρ 0) o) op a v) := outw_wd h hρ hg
    have op {g o c c' : Nat} (hg : g < 2048) : Agree (.put (outw k ρ g) c) (.put (wd (blk h hρ 0) o) c') := .inl (outw_wd h hρ hg)
    have tp {o o' : Nat} {op a v c} (ho : o + 4 ≤ o' ∨ o' + 4 ≤ o) : Agree (.tick (wd (blk h hρ 0) o) op a v) (.put (wd (blk h hρ 0) o') c) := wd_disj ho
    have pp {o o' c c' : Nat} (ho : o = o' ∧ c = c' ∨ o + 4 ≤ o' ∨ o' + 4 ≤ o) : Agree (.put (wd (blk h hρ 0) o) c) (.put (wd (blk h hρ 0) o') c') := by
      rcases ho with ⟨rfl, rfl⟩ | ho
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj ho)
    have tt {o : Nat} {op a v op' a' v'} : Agree (.tick (wd (blk h hρ 0) o) op a v) (.tick (wd (blk h hρ 0) o) op' a' v') := .inl rfl
    have tt' {o o' : Nat} {op a v op' a' v'} (ho : o + 4 ≤ o' ∨ o' + 4 ≤ o) : Agree (.tick (wd (blk h hρ 0) o) op a v) (.tick (wd (blk h hρ 0) o') op' a' v') := .inr (wd_disj ho)
    obtain ⟨i, hi⟩ := mem hq he
    obtain ⟨i', hi'⟩ := mem hq' he'
    rcases hi with ⟨hC, hi⟩ | ⟨hC, hi⟩ <;> rcases hi' with ⟨hC', hi'⟩ | ⟨hC', hi'⟩
    · rcases hi with rfl | ⟨h2, rfl⟩ <;> rcases hi' with rfl | ⟨h2', rfl⟩
      · exact tt
      · exact (ow h2').symm
      · exact ow h2
      · exact oo h2 h2' fun e => by cases b0 _ hC _ hC' e; rfl
    · have hlt := a0 _ hC
      simp only at hlt
      rcases hi with rfl | ⟨h2, rfl⟩ <;> rcases hi' with rfl | ⟨h2', rfl | rfl⟩ | ⟨h2', rfl⟩
      · exact tt' (by omega)
      · exact tp (by omega)
      · exact tp (by omega)
      · exact (ow h2').symm
      · exact ow h2
      · exact op h2
      · exact op h2
      · exact oo h2 h2' fun e => by omega
    · have hlt := a0 _ hC'
      simp only at hlt
      rcases hi' with rfl | ⟨h2', rfl⟩ <;> rcases hi with rfl | ⟨h2, rfl | rfl⟩ | ⟨h2, rfl⟩
      · exact tt' (by omega)
      · exact (tp (by omega)).symm
      · exact (tp (by omega)).symm
      · exact ow h2
      · exact (ow h2').symm
      · exact (op h2').symm
      · exact (op h2').symm
      · exact oo h2 h2' fun e => by omega
    · have hinj := b1 _ hC _ hC'
      simp only at hinj
      have hsame : x q i = x q' i' → q = q' ∧ i = i' := fun e => by cases hinj e; exact ⟨rfl, rfl⟩
      have h4 : x q i = x q' i' ∨ 8 * x q i + 8 ≤ 8 * x q' i' ∨ 8 * x q' i' + 8 ≤ 8 * x q i := by omega
      rcases hi with rfl | ⟨h2, rfl | rfl⟩ | ⟨h2, rfl⟩ <;> rcases hi' with rfl | ⟨h2', rfl | rfl⟩ | ⟨h2', rfl⟩
      · exact tt
      · exact tp (by omega)
      · exact tp (by omega)
      · exact (ow h2').symm
      · exact (tp (by omega)).symm
      · refine pp ?_
        rcases h4 with h4 | h4
        · obtain ⟨rfl, rfl⟩ := hsame h4; exact .inl ⟨rfl, rfl⟩
        · exact .inr (by omega)
      · exact pp (.inr (by omega))
      · exact (op h2').symm
      · exact (tp (by omega)).symm
      · exact pp (.inr (by omega))
      · refine pp ?_
        rcases h4 with h4 | h4
        · obtain ⟨rfl, rfl⟩ := hsame h4; exact .inl ⟨rfl, rfl⟩
        · exact .inr (by omega)
      · exact (op h2').symm
      · exact ow h2
      · exact op h2
      · exact op h2
      · exact oo h2 h2' fun e => by obtain ⟨rfl, rfl⟩ := hsame (by omega); rfl
  · -- by its ticket each score of the two kinds is found again
    have way {C : Finset (Nat × Nat)} {n : Nat} (hC : ∀ p ∈ C, p ∈ slots L) (hin : ∀ p ∈ C, ∀ p' ∈ C, x p.1 p.2 = x p'.1 p'.2 → p = p') (hlt : ∀ p ∈ C, x p.1 p.2 < n) (hon : ∀ j < n, ∃ p ∈ C, x p.1 p.2 = j) :
        ∃ P : Nat → Nat × Nat, (∀ j < n, P j ∈ C ∧ x (P j).1 (P j).2 = j) ∧ (∀ i < n, ∀ j < n, ix (P i).1 (P i).2 = ix (P j).1 (P j).2 → i = j) ∧ ∀ q i, (q, i) ∈ C → ∃ j < n, ix (P j).1 (P j).2 = ix q i := by
      choose! P hP hP' using hon
      refine ⟨P, fun j hj => ⟨hP j hj, hP' j hj⟩, fun i hi j hj e => ?_, fun q i hp => ⟨_, hlt _ hp, by rw [hin _ (hP _ (hlt _ hp)) _ hp (hP' _ (hlt _ hp))]⟩⟩
      have h1 := mem_slots.1 (hC _ (hP i hi)); have h2 := mem_slots.1 (hC _ (hP j hj))
      have : P i = P j := Prod.ext (by unfold ix at e; omega) (by unfold ix at e; omega)
      rw [← hP' i hi, ← hP' j hj, this]
    have slot {p : Nat} (hp : p < L) : (p % 4096 / 4, 4 * (p / 4096) + p % 4) ∈ slots L ∧ ix (p % 4096 / 4) (4 * (p / 4096) + p % 4) = p := by
      have e : ix (p % 4096 / 4) (4 * (p / 4096) + p % 4) = p := by unfold ix; omega
      exact ⟨mem_slots.2 ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩, e⟩
    have hb {q i : Nat} (hp : (q, i) ∈ slots L) : bin R (q, i) = bin12 k d ρ (ix q i) := by have := mem_slots.1 hp; exact (hR q this.1).bn this.2.1 this.2.2
    have key {q i : Nat} (hp : (q, i) ∈ slots L) : ∀ e ∈ ev k ρ (blk h hρ 0) thr (L - cum R L (thr + 1)) tie (R q) q i (x q i), e ∈ es q := fun e he => by
      have hs := mem_slots.1 hp
      obtain ⟨g1, g2, g3, g4, g5⟩ := hx q hs.1
      rw [g5]; refine List.mem_flatMap.2 ⟨_, List.mem_range.2 ?_, he⟩
      rcases g2 with g2 | g2
      · have := hs.2.1; simp only at this; omega
      · by_contra hn
        have : ix q (m q) ≤ ix q i := by unfold ix; omega
        have := hs.2.2; simp only at this; omega
    refine ⟨?_, ?_⟩
    · obtain ⟨P, p1, p2, p3⟩ := way (fun p hp => (Finset.mem_filter.1 hp).1) b0 a0 c0
      refine ⟨fun j => ix (P j).1 (P j).2, fun j hj => ?_, p2, fun p hp hpb => ?_⟩
      · obtain ⟨h1, h2⟩ := p1 j hj
        obtain ⟨h1, h3⟩ := Finset.mem_filter.1 h1
        have hs := mem_slots.1 h1
        refine ⟨hs.2.2, by rw [← hb h1]; exact h3, fun hj2 => ⟨_, hs.1, key h1 _ ?_⟩⟩
        unfold ev; rw [ite_eq_left (show thr < bn (R (P j).1) (P j).2 from h3), h2, ite_eq_left hj2]; exact .tail _ (.head _)
      · obtain ⟨h1, h2⟩ := slot hp
        obtain ⟨j, hj, e⟩ := p3 _ _ (Finset.mem_filter.2 ⟨h1, by rw [hb h1, h2]; exact hpb⟩)
        exact ⟨j, hj, e.trans h2⟩
    · obtain ⟨P, p1, p2, p3⟩ := way (fun p hp => (Finset.mem_filter.1 hp).1) b1 a1 c1
      refine ⟨fun j => ix (P j).1 (P j).2, fun j hj => ?_, p2, fun p hp hpb => ?_⟩
      · obtain ⟨h1, h2⟩ := p1 j hj
        obtain ⟨h1, h3⟩ := Finset.mem_filter.1 h1
        have hs := mem_slots.1 h1
        have ht : bn (R (P j).1) (P j).2 = thr := h3
        have k1 := key h1
        unfold ev at k1; rw [ht, ite_eq_right (lt_irrefl _), ite_eq_left rfl, h2] at k1
        refine ⟨hs.2.2, by rw [← hb h1]; exact h3, fun e hj2 => ⟨_, hs.1, ?_⟩, fun e hj2 => ⟨_, hs.1, ?_⟩⟩
        · subst e; rw [ite_eq_left rfl, ite_eq_left hj2] at k1
          rw [← (hR _ hs.1).sv hs.2.1 hs.2.2]
          exact ⟨k1 _ (.tail _ (.head _)), k1 _ (.tail _ (.tail _ (.head _)))⟩
        · subst e; rw [ite_eq_right (by decide), Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega), Nat.add_comm j] at k1
          exact k1 _ (.tail _ (.head _))
      · obtain ⟨h1, h2⟩ := slot hp
        obtain ⟨j, hj, e⟩ := p3 _ _ (Finset.mem_filter.2 ⟨h1, by rw [hb h1, h2]; exact hpb⟩)
        exact ⟨j, hj, e.trans h2⟩
end
end Lachesis.TopK

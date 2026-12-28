import Kernels.TopK.E6
import Kernels.TopK.G3

/-! # The fourth step, whole -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- **The bin that a pair's turn is counted in is the score's own.** -/
theorem kb_sbn {ρ L r p : Nat} : kb k d ρ L r p = sbn (val k d ρ L (st L r + p)) := by
  have v0 := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := st L r + 2 * (p / 2)); have v1 := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := st L r + 2 * (p / 2) + 1)
  have h0 := hkz_lt v0; have h1 := hkz_lt v1
  have e0 : pw k d ρ L r (p / 2) % 65536 = val k d ρ L (st L r + 2 * (p / 2)) := by unfold pw; omega
  have e1 : pw k d ρ L r (p / 2) / 65536 % 65536 = val k d ρ L (st L r + 2 * (p / 2) + 1) := by unfold pw; omega
  unfold kb cb cl ch kyz sbn bnr
  rw [e0, e1]
  split
  · rw [show st L r + p = st L r + 2 * (p / 2) by omega]; omega
  · rw [show st L r + p = st L r + 2 * (p / 2) + 1 by omega]; omega

omit [Behind] in
theorem pre_mono {f : Nat → Nat} {a b : Nat} (hab : a ≤ b) : pre f a ≤ pre f b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [pre_succ]; omega
omit [Behind] in
theorem pre_pack {f g : Nat → Nat} (n : Nat) : pre (fun j => f j + 65536 * g j) n = pre f n + 65536 * pre g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pre_succ, pre_succ, pre_succ, ih]; omega
omit [Behind] in
theorem pre_le {f : Nat → Nat} {c n : Nat} (h : ∀ j < n, f j ≤ c) : pre f n ≤ n * c := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [pre_succ, Nat.succ_mul]; have := ih fun j hj => h j (by omega); have := h n (by omega); omega
omit [Behind] in
/-- Every place below the sum is of one of the shares. -/
theorem pre_find {f : Nat → Nat} : ∀ {n g : Nat}, g < pre f n → ∃ r < n, ∃ i < f r, g = pre f r + i
  | 0, g, h => absurd h (Nat.not_lt_zero _)
  | n + 1, g, h => by
    by_cases h1 : g < pre f n
    · obtain ⟨r, hr, x⟩ := pre_find h1; exact ⟨r, by omega, x⟩
    · rw [pre_succ] at h; exact ⟨n, by omega, g - pre f n, by omega, by omega⟩

omit [Behind] in
/-- Shares do not meet. -/
theorem pre_inj {f : Nat → Nat} {r r' i i' : Nat} (hi : i < f r) (hi' : i' < f r') (e : pre f r + i = pre f r' + i') : r = r' ∧ i = i' := by
  have key {r r' : Nat} (h : r < r') : pre f r + f r ≤ pre f r' := by rw [← pre_succ]; exact pre_mono h
  rcases Nat.lt_trichotomy r r' with h | rfl | h
  · have := key h; omega
  · exact ⟨rfl, by omega⟩
  · have := key h; omega

omit [Behind] in
/-- A place of a block's part, and of the row. -/
theorem part_lt {L r p : Nat} (hp : p < ln L r) : st L r + p < L := by unfold ln at hp; omega
omit [Behind] in
theorem part_inj {L r r' p p' : Nat} (hp : p < ln L r) (hp' : p' < ln L r') (e : st L r + p = st L r' + p') : r = r' ∧ p = p' := by
  have key {r r' : Nat} (h : r < r') : st L (r + 1) ≤ st L r' := by induction h with | refl => exact le_rfl | step _ ih => exact ih.trans (st_mono L _)
  unfold ln at hp hp'
  rcases Nat.lt_trichotomy r r' with h | rfl | h
  · have := key h; omega
  · exact ⟨rfl, by omega⟩
  · have := key h; omega
omit [Behind] in
theorem part_find {L p : Nat} (hp : p < L) : ∃ r < 8, ∃ q < ln L r, p = st L r + q := by
  have : ∀ n, p < st L n → ∃ r < n, st L r ≤ p ∧ p < st L (r + 1) := fun n => by
    induction n with
    | zero => rw [st_zero]; omega
    | succ n ih =>
      intro h
      by_cases h1 : p < st L n
      · obtain ⟨r, hr, x⟩ := ih h1; exact ⟨r, by omega, x⟩
      · exact ⟨n, by omega, by omega, h⟩
  obtain ⟨r, hr, h1, h2⟩ := this 8 (hp.trans_le (st_end L))
  exact ⟨r, hr, p - st L r, by unfold ln; omega, by omega⟩

omit [Behind] in
/-- As many distinct places as have a property are all that have it. -/
theorem all_of {n : Nat} {P : Nat → Prop} [DecidablePred P] {f : Nat → Nat} (h : ∀ y < num n P, f y < n ∧ P (f y)) (inj : ∀ y < num n P, ∀ y' < num n P, f y = f y' → y = y') {p : Nat} (hp : p < n) (hP : P p) : ∃ y < num n P, f y = p := by
  have e : ((Finset.range n).filter P).card = num n P := by
    unfold num; rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]; congr 1; ext x; simp
  have h1 : (Finset.range (num n P)).image f = (Finset.range n).filter P := Finset.eq_of_subset_of_card_le (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨a, b⟩ := h y (Finset.mem_range.1 hy); exact Finset.mem_filter.2 ⟨Finset.mem_range.2 a, b⟩) (by
    rw [e, Finset.card_image_of_injOn fun a ha b hb e => inj a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb) e, Finset.card_range])
  have h2 : p ∈ (Finset.range (num n P)).image f := h1 ▸ Finset.mem_filter.2 ⟨Finset.mem_range.2 hp, hP⟩
  obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h2; exact ⟨y, Finset.mem_range.1 hy, e⟩

/-- How many of block `r`'s scores are above the margin's bin, and how many in it. -/
noncomputable def na4 (k : KLaunch) (d : KDecoded) (ρ L b0 r : Nat) : Nat := num (ln L r) fun p => b0 < kb k d ρ L r p
noncomputable def ne4 (k : KLaunch) (d : KDecoded) (ρ L b0 r : Nat) : Nat := num (ln L r) fun p => kb k d ρ L r p = b0
noncomputable def te4 (k : KLaunch) (d : KDecoded) (ρ L b0 r : Nat) : Nat := min (ne4 k d ρ L b0 r) 2048

theorem na4_full {ρ L b0 : Nat} (hL : 16384 < L) (hb : b0 < 1024) : pre (na4 k d ρ L b0) 8 + cs3 k d ρ L (b0 + 1) = L := by
  have h2 := cs3_all (k := k) (d := d) (ρ := ρ) hL
  have h3 := cs3_hb (k := k) (d := d) (ρ := ρ) (L := L) (n := 1024)
  have h4 := cs3_hb (k := k) (d := d) (ρ := ρ) (L := L) (n := b0 + 1)
  simp only [range8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h3 h4
  rw [h2] at h3
  have hs (R : Nat) : num (ln L R) (fun p => kb k d ρ L R p < 1024) = num (ln L R) (fun p => kb k d ρ L R p < b0 + 1) + na4 k d ρ L b0 R :=
    num_add (fun p => by have := kb_lt (k := k) (d := d) (ρ := ρ) (L := L) (r := R) (p := p); omega) fun p => by omega
  have a0 := hs 0; have a1 := hs 1; have a2 := hs 2; have a3 := hs 3; have a4 := hs 4; have a5 := hs 5; have a6 := hs 6; have a7 := hs 7
  unfold pre
  simp only [range8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega
theorem na4_sum {ρ L b0 : Nat} (hL : 16384 < L) (hb : b0 < 1024) (hbin : IsBin3 k d ρ L b0) : pre (na4 k d ρ L b0) 8 ≤ 2047 := by
  have := hbin.1; have := na4_full (k := k) (d := d) (ρ := ρ) hL hb; omega

omit [Behind] in
theorem sv3_lt {e u : Nat} : sv3 e u < 2 ^ 32 := by
  unfold sv3; split
  · rw [a_shl]; exact Nat.mod_lt _ (by decide)
  · rw [a_and]; exact Nat.mod_lt _ (by decide)

/-- The lines where the threads of a block meet in the fourth step. -/
def G4 (s : Nat) : Option (List Nat) := if s = 9573 then some [9653] else none

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

omit [Behind] in
theorem stay4 {F r q s a b c : Nat} (hr : r < 8) (hc : c ≤ 2048) : Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Mine k ρ l) G4 [] (((T2699 (t := tb h hρ r q) F s a b c).next []).next []) := by
  have fX : Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Mine k ρ l) G4 [] (T2773 (t := tb h hρ r q) F s a b c) :=
    ⟨rfl, [9653], rfl, Whole.stay h (blk_row h hρ r) (fun _ => .inr) rfl ((wh2773 h F s a b c).2.2 [] rfl) gl2773⟩
  have inW {nm : String} {a0 : Nat} {x : Nat} (hv : ∀ {al c o : Nat}, o < 4 → 4 % al = 0 → o % al = 0 → shLoc al c (a0 + o) = some (.byte nm (some (c, none)) o)) (ha : a0 + 4 ≤ 1280) :
      (Act.st (.sp .shared) 4 (win k (tb h hρ r q) + (a0 + 0)) [x]).into (eb h hρ r q) (fun l => Shr (blk h hρ r) l ∨ Mine k ρ l) := fun fps he fp hf l hl => by
    replace he : (eb h hρ r q).elems (.sp .shared) 4 1 _ = some fps := he
    rw [elems_v h hρ hv ha (by omega) (by omega)] at he
    cases he; rw [List.mem_singleton.1 hf] at hl
    obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact .inl ⟨_, _, _, rfl⟩
  rw [T2699_next']
  refine Stay.br' (fun _ => ?_) fun _ => fX
  have fst {x w : Nat} {X : Tree} (hX : Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Mine k ρ l) G4 [] X) : Stay (eb h hρ r q) (mem0 k d) (Given k) (fun l => Shr (blk h hρ r) l ∨ Mine k ρ l) G4 [] (br w (.act (.st (.sp .shared) 4 (win k (tb h hρ r q) + (1176 + 0)) [x]) fun _ => X) X) :=
    Stay.br' (fun _ => ⟨inW (fun h1 h2 h3 => shLoc_P h1 h2 h3) (by omega), fun _ _ => hX⟩) fun _ => hX
  refine fst ?_
  rw [T2706_eq]; refine ⟨trivial, fun x _ => fst ?_⟩
  rw [T2710_eq]; refine ⟨trivial, fun x _ => fst ?_⟩
  rw [T2715_eq]; refine ⟨trivial, fun x _ => fst ?_⟩
  rw [T2730_eq]; refine ⟨trivial, fun x _ => fst ?_⟩
  rw [T2739_eq]; refine ⟨trivial, fun x _ => fst ?_⟩
  rw [T2748_eq]; refine ⟨trivial, fun x _ => fst ?_⟩
  rw [T2757_eq]; refine ⟨trivial, fun x _ => fst ?_⟩
  rw [T2766_eq]
  exact ⟨trivial, fun x _ => ⟨inW (fun h1 h2 h3 => shLoc_A h1 h2 h3) (by omega), fun _ _ => ⟨inW (fun h1 h2 h3 => shLoc_E h1 h2 h3) (by omega), fun _ _ => fX⟩⟩⟩

omit h hρ in
/-- What block `r` writes in the step: its sums, and its shares of the output and of the workspace. -/
noncomputable def O4 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (L b0 r : Nat) (l : Loc) : Prop :=
  W4 (blk h hρ r) l ∨ Own4 k ρ (na4 k d ρ L b0 r) (pre (na4 k d ρ L b0) r) (pre (na4 k d ρ L b0) 8) (pre (te4 k d ρ L b0) r) (te4 k d ρ L b0 r) l

omit [Behind] in
theorem own4_mine {A pa TA pe te : Nat} (hA : pa + A ≤ TA) (hTA : TA ≤ 2047) {l : Loc} (hl : Own4 k ρ A pa TA pe te l) : Mine k ρ l := by
  rcases hl with ⟨i, hi, hl⟩ | ⟨i, hi, h2, hl⟩ | ⟨i, hi, h2, hl | hl⟩
  · exact outw_mine h hρ (by omega) l hl
  · exact outw_mine h hρ h2 l hl
  · exact wsw_mine h hρ h2 (by omega) l hl
  · exact wsw_mine h hρ h2 (by omega) l hl

omit [Behind] in
theorem w4_mine {r : Nat} {l : Loc} (hl : W4 (blk h hρ r) l) : ¬Mine k ρ l := by
  rcases hl with hl | hl | hl <;> exact mine_offV h hρ hl

theorem o4_apart {L b0 : Nat} (hTA : pre (na4 k d ρ L b0) 8 ≤ 2047) {r r' : Nat} (hr : r < 8) (hr' : r' < 8) (hne : r' ≠ r) (l : Loc) (h1 : O4 k d h hρ L b0 r l) (h2 : O4 k d h hρ L b0 r' l) : False := by
  have hA {r : Nat} (hr : r < 8) : pre (na4 k d ρ L b0) r + na4 k d ρ L b0 r ≤ pre (na4 k d ρ L b0) 8 := by rw [← pre_succ]; exact pre_mono hr
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have h1 : ∃ v u o, l = .byte v (some ((blk h hρ r : Nat), u)) o := by rcases h1 with h1 | h1 | h1 <;> (obtain ⟨_, _, rfl⟩ := wv_mem.1 h1; exact ⟨_, _, _, rfl⟩)
    have h2 : ∃ v u o, l = .byte v (some ((blk h hρ r' : Nat), u)) o := by rcases h2 with h2 | h2 | h2 <;> (obtain ⟨_, _, rfl⟩ := wv_mem.1 h2; exact ⟨_, _, _, rfl⟩)
    obtain ⟨_, _, _, rfl⟩ := h1; obtain ⟨_, _, _, e⟩ := h2
    simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e
    exact hne (blk_inj h hρ hr' hr e.2.1.1.symm)
  · exact w4_mine h hρ h1 (own4_mine h hρ (hA hr') hTA h2)
  · exact w4_mine h hρ h2 (own4_mine h hρ (hA hr) hTA h1)
  · have a1 := hA hr; have a2 := hA hr'
    have key (f : Nat → Nat) : pre f r + f r ≤ pre f r' ∨ pre f r' + f r' ≤ pre f r := by
      rw [← pre_succ, ← pre_succ]
      rcases Nat.lt_or_gt_of_ne hne with hh | hh
      · exact .inr (pre_mono hh)
      · exact .inl (pre_mono hh)
    have k1 := key (na4 k d ρ L b0); have k2 := key (te4 k d ρ L b0)
    generalize pre (na4 k d ρ L b0) r = p1 at *; generalize pre (na4 k d ρ L b0) r' = p2 at *; generalize pre (na4 k d ρ L b0) 8 = TA at *
    generalize pre (te4 k d ρ L b0) r = e1 at *; generalize pre (te4 k d ρ L b0) r' = e2 at *
    generalize na4 k d ρ L b0 r = n1 at *; generalize na4 k d ρ L b0 r' = n2 at *; generalize te4 k d ρ L b0 r = t1 at *; generalize te4 k d ρ L b0 r' = t2 at *
    rcases h1 with ⟨i, hi, h1⟩ | ⟨i, hi, g1, h1⟩ | ⟨i, hi, g1, h1⟩ <;> rcases h2 with ⟨j, hj, h2⟩ | ⟨j, hj, g2, h2⟩ | ⟨j, hj, g2, h2⟩
    · exact outw_disj h hρ (by omega) (by omega) (by omega) l h1 h2
    · exact outw_disj h hρ (by omega) (by omega) (by omega) l h1 h2
    · rcases h2 with h2 | h2 <;> exact outw_wsw h hρ (by omega) (by omega) (by omega) l h1 h2
    · exact outw_disj h hρ (by omega) (by omega) (by omega) l h1 h2
    · exact outw_disj h hρ (by omega) (by omega) (by omega) l h1 h2
    · rcases h2 with h2 | h2 <;> exact outw_wsw h hρ (by omega) (by omega) (by omega) l h1 h2
    · rcases h1 with h1 | h1 <;> exact outw_wsw h hρ (by omega) (by omega) (by omega) l h2 h1
    · rcases h1 with h1 | h1 <;> exact outw_wsw h hρ (by omega) (by omega) (by omega) l h2 h1
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> exact wsw_disj h hρ (by omega) (by omega) (by omega) (by omega) (by omega) l h1 h2

omit h hρ in
theorem sv3_sco {ρ L r p : Nat} (hp : st L r + p < L) : sv3 (p % 2) (pw k d ρ L r (p / 2)) = sco k d ρ (st L r + p) * 65536 := by
  have v0 := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := st L r + 2 * (p / 2)); have v1 := val_lt (k := k) (d := d) (ρ := ρ) (L := L) (p := st L r + 2 * (p / 2) + 1)
  have e : sco k d ρ (st L r + p) = val k d ρ L (st L r + p) := by unfold val; rw [ite_eq_left hp]
  rw [e]; unfold sv3 pw
  split
  · rw [show st L r + p = st L r + 2 * (p / 2) by omega, a_shl]; simp only [show Nat.min (16 % 2 ^ 32) 32 = 16 from rfl]; omega
  · rw [show st L r + p = st L r + 2 * (p / 2) + 1 by omega, a_and, show 4294901760 = (2 ^ 16 - 1) * 2 ^ 16 from rfl, and_high]; omega

omit h hρ in
/-- **What the blocks chose and what ties**, put one block after the other: all scores above the margin's bin, and all in it. -/
theorem lead4 {ρ L b0 : Nat} (hL3 : L = len k ρ) (htot : tot k d ρ L b0 ≤ 2048) {I J : Nat → Nat → Nat}
    (hI : ∀ r < 8, (∀ y < na4 k d ρ L b0 r, I r y < ln L r ∧ b0 < kb k d ρ L r (I r y)) ∧ ∀ y < na4 k d ρ L b0 r, ∀ y' < na4 k d ρ L b0 r, I r y = I r y' → y = y')
    (hJ : ∀ r < 8, (∀ y < te4 k d ρ L b0 r, J r y < ln L r ∧ kb k d ρ L r (J r y) = b0) ∧ ∀ y < te4 k d ρ L b0 r, ∀ y' < te4 k d ρ L b0 r, J r y = J r y' → y = y') :
    ∃ f I' V' : Nat → Nat, (∀ r < 8, ∀ y < na4 k d ρ L b0 r, f (pre (na4 k d ρ L b0) r + y) = I r y + st L r) ∧ (∀ r < 8, ∀ y < te4 k d ρ L b0 r, I' (pre (te4 k d ρ L b0) r + y) = J r y + st L r ∧ V' (pre (te4 k d ρ L b0) r + y) = sv3 (J r y % 2) (pw k d ρ L r (J r y / 2))) ∧
      (∀ M : Mem, (∀ g < pre (na4 k d ρ L b0) 8, M.Has (outw k ρ g) (f g)) → Lead k d ρ (pre (na4 k d ρ L b0) 8) f M) ∧ Ties k d ρ (pre (na4 k d ρ L b0) 8) (pre (te4 k d ρ L b0) 8) f I' V' := by
  have hk {r p : Nat} (hp : p < ln L r) : kb k d ρ L r p = sbn (sco k d ρ (st L r + p)) := by rw [kb_sbn]; unfold val; rw [ite_eq_left (part_lt hp)]
  have hlt {p q : Nat} (h : sbn (sco k d ρ p) < sbn (sco k d ρ q)) : ek (sco k d ρ p) ≤ ek (sco k d ρ q) := (ek_lt_of_sbn (sco_lt _ _ _ _) (sco_lt _ _ _ _) h).le
  have ht4 {r : Nat} (hr : r < 8) : te4 k d ρ L b0 r = num (ln L r) fun p => kb k d ρ L r p = b0 := by
    refine Nat.min_eq_left (le_trans ?_ htot)
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩)
  have share (f : Nat → Nat) : ∀ g, ∃ a : Nat × Nat, (g < pre f 8 → a.1 < 8 ∧ a.2 < f a.1 ∧ g = pre f a.1 + a.2) := fun g => by
    by_cases h : g < pre f 8
    · obtain ⟨r, h1, i, h2⟩ := pre_find h; exact ⟨(r, i), fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose a ha using share (na4 k d ρ L b0)
  choose b hb using share (te4 k d ρ L b0)
  have hlt8 {f : Nat → Nat} {r y : Nat} (hr : r < 8) (hy : y < f r) : pre f r + y < pre f 8 := by have : pre f (r + 1) ≤ pre f 8 := pre_mono hr; rw [pre_succ] at this; omega
  have ea {r y : Nat} (hr : r < 8) (hy : y < na4 k d ρ L b0 r) : (a (pre (na4 k d ρ L b0) r + y)).1 = r ∧ (a (pre (na4 k d ρ L b0) r + y)).2 = y := by
    obtain ⟨_, h2, h3⟩ := ha _ (hlt8 hr hy); obtain ⟨h4, h5⟩ := pre_inj hy h2 h3; exact ⟨h4.symm, h5.symm⟩
  have eb {r y : Nat} (hr : r < 8) (hy : y < te4 k d ρ L b0 r) : (b (pre (te4 k d ρ L b0) r + y)).1 = r ∧ (b (pre (te4 k d ρ L b0) r + y)).2 = y := by
    obtain ⟨_, h2, h3⟩ := hb _ (hlt8 hr hy); obtain ⟨h4, h5⟩ := pre_inj hy h2 h3; exact ⟨h4.symm, h5.symm⟩
  -- all that are above are chosen, and all in the bin tie
  have allA {r p : Nat} (hr : r < 8) (hp : p < ln L r) (h : b0 < kb k d ρ L r p) : ∃ g < pre (na4 k d ρ L b0) 8, I (a g).1 (a g).2 + st L (a g).1 = st L r + p := by
    obtain ⟨y, hy, rfl⟩ := all_of (P := fun p => b0 < kb k d ρ L r p) (hI r hr).1 (hI r hr).2 hp h
    refine ⟨_, hlt8 hr hy, ?_⟩; rw [(ea hr hy).1, (ea hr hy).2, Nat.add_comm]
  have allB {r p : Nat} (hr : r < 8) (hp : p < ln L r) (h : kb k d ρ L r p = b0) : ∃ g < pre (te4 k d ρ L b0) 8, J (b g).1 (b g).2 + st L (b g).1 = st L r + p := by
    have h1 := hJ r hr; rw [ht4 hr] at h1
    obtain ⟨y, hy, rfl⟩ := all_of (P := fun p => kb k d ρ L r p = b0) h1.1 h1.2 hp h
    have hy : y < te4 k d ρ L b0 r := by rw [ht4 hr]; exact hy
    refine ⟨_, hlt8 hr hy, ?_⟩; rw [(eb hr hy).1, (eb hr hy).2, Nat.add_comm]
  have binA {g : Nat} (hg : g < pre (na4 k d ρ L b0) 8) : I (a g).1 (a g).2 + st L (a g).1 < L ∧ b0 < sbn (sco k d ρ (I (a g).1 (a g).2 + st L (a g).1)) := by
    obtain ⟨h1, h2, -⟩ := ha g hg; obtain ⟨h3, h4⟩ := (hI _ h1).1 _ h2
    rw [hk h3] at h4; rw [Nat.add_comm]; exact ⟨part_lt h3, h4⟩
  have binB {g : Nat} (hg : g < pre (te4 k d ρ L b0) 8) : J (b g).1 (b g).2 + st L (b g).1 < L ∧ sbn (sco k d ρ (J (b g).1 (b g).2 + st L (b g).1)) = b0 := by
    obtain ⟨h1, h2, -⟩ := hb g hg; obtain ⟨h3, h4⟩ := (hJ _ h1).1 _ h2
    rw [hk h3] at h4; rw [Nat.add_comm]; exact ⟨part_lt h3, h4⟩
  refine ⟨fun g => I (a g).1 (a g).2 + st L (a g).1, fun g => J (b g).1 (b g).2 + st L (b g).1, fun g => sv3 (J (b g).1 (b g).2 % 2) (pw k d ρ L (b g).1 (J (b g).1 (b g).2 / 2)),
    fun r hr y hy => by beta_reduce; rw [(ea hr hy).1, (ea hr hy).2], fun r hr y hy => by beta_reduce; rw [(eb hr hy).1, (eb hr hy).2]; exact ⟨rfl, rfl⟩, fun M hw => ⟨hw, fun g hg => hL3 ▸ (binA hg).1, fun g hg g' hg' e => ?_, fun g hg p hp hn => ?_⟩, ⟨fun g hg => hL3 ▸ (binB hg).1, fun g hg => ?_, fun g hg g' hg' e => ?_, fun g hg g' hg' e => ?_, fun p hp h1 h2 g hg => ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := ha g hg; obtain ⟨h1', h2', h3'⟩ := ha g' hg'
    obtain ⟨e1, e2⟩ := part_inj ((hI _ h1).1 _ h2).1 ((hI _ h1').1 _ h2').1 (by beta_reduce at e; omega)
    rw [← e1] at e2 h2' h3'
    have := (hI _ h1).2 _ h2 _ h2' e2; rw [h3, h3', this]
  · obtain ⟨r, hr, q, hq, rfl⟩ := part_find (hL3 ▸ hp)
    refine hlt (lt_of_le_of_lt ?_ (binA hg).2)
    rw [← hk hq]
    by_contra h; obtain ⟨g', hg', e⟩ := allA hr hq (by omega); exact hn g' hg' e
  · obtain ⟨h1, h2, -⟩ := hb g hg
    beta_reduce; rw [sv3_sco (part_lt ((hJ _ h1).1 _ h2).1), Nat.add_comm (st L _)]
  · obtain ⟨h1, h2, h3⟩ := hb g hg; obtain ⟨h1', h2', h3'⟩ := hb g' hg'
    obtain ⟨e1, e2⟩ := part_inj ((hJ _ h1).1 _ h2).1 ((hJ _ h1').1 _ h2').1 (by beta_reduce at e; omega)
    rw [← e1] at e2 h2' h3'
    have := (hJ _ h1).2 _ h2 _ h2' e2; rw [h3, h3', this]
  · have h1 := (binA hg).2; have h2 := (binB hg').2
    beta_reduce at e; rw [e, h2] at h1; omega
  · obtain ⟨r, hr, q, hq, rfl⟩ := part_find (hL3 ▸ hp)
    refine hlt ?_
    rw [(binB hg).2, ← hk hq]
    by_contra h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h) with h | h
    · obtain ⟨g', hg', e⟩ := allA hr hq h; exact h1 g' hg' e
    · obtain ⟨g', hg', e⟩ := allB hr hq h.symm; exact h2 g' hg' e

/-- A long row's memory when its blocks have shared the output out: how many are chosen and how many tie, on every block; and at each of the first places of the workspace a tie, by its index and its bits. -/
structure Tm (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (L b0 : Nat) (M : Mem) : Prop extends Grp k d h hρ L M where
  ta : ∀ r < 8, HoldsV M (blk h hρ r) nmA 0 (pre (na4 k d ρ L b0) 8)
  tq : ∀ r < 8, HoldsV M (blk h hρ r) nmE 0 (pre (te4 k d ρ L b0) 8)
  /-- Places filled: the chosen, then the ties that still find room; and the ties in the workspace, each by its index and its score's bits. -/
  lead : ∃ f I V, Lead k d ρ (pre (na4 k d ρ L b0) 8) f M ∧ Ties k d ρ (pre (na4 k d ρ L b0) 8) (pre (te4 k d ρ L b0) 8) f I V ∧ (∀ g < min (pre (te4 k d ρ L b0) 8) 2048, M.Has (wsw k ρ g 0) (I g) ∧ M.Has (wsw k ρ g 1) (V g)) ∧
    ∀ g < pre (te4 k d ρ L b0) 8, pre (na4 k d ρ L b0) 8 + g < 2048 → M.Has (outw k ρ (pre (na4 k d ρ L b0) 8 + g)) (I g)

/-- **The fourth step.** -/
theorem step4 {F L N B n b0 : Nat} {M : Mem} {Ts : Nat → Nat → Tree} (hF : 2 ≤ F) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hL3 : L = len k ρ) (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) (htot : tot k d ρ L b0 ≤ 2048) (hM : Grp k d h hρ L M) (hS : ∀ r < 8, Sc3 k d h hρ L r b0 M)
    (hC : ∀ r < 8, ∀ j < 8, HoldsV M (blk h hρ r) nmC (4 * j) (pk k d ρ L b0 j))
    (hT : ∀ r < 8, ∀ q < 1024, Ts r q = ((T2699 (t := tb h hρ r q) F (st L r) (na4 k d ρ L b0 r) (ne4 k d ρ L b0 r) (te4 k d ρ L b0 r)).next []).next [])
    (next : ∀ M Ts, Tm k d h hρ L b0 M → (∀ r < 8, ∀ q < 1024, Ts r q = ((T2888 (t := tb h hρ r q) F).next []).next []) → Row h hρ (N + 2) (B + 42) false n M Ts) :
    Row h hρ (N + 2) (B + 42) false (n + 1) M Ts := by
  have hTA := na4_sum (k := k) (d := d) (ρ := ρ) hL2.1 hb0 hbin
  have hA {r : Nat} (hr : r < 8) : pre (na4 k d ρ L b0) r + na4 k d ρ L b0 r ≤ pre (na4 k d ρ L b0) 8 := by rw [← pre_succ]; exact pre_mono hr
  have hte (r : Nat) : te4 k d ρ L b0 r ≤ 2048 := Nat.min_le_right _ _
  have hE {r : Nat} (hr : r < 8) : pre (te4 k d ρ L b0) r + te4 k d ρ L b0 r ≤ pre (te4 k d ρ L b0) 8 := by rw [← pre_succ]; exact pre_mono hr
  have hE8 : pre (te4 k d ρ L b0) 8 ≤ 8 * 2048 := pre_le fun j _ => hte j
  have hap : ∀ r < 8, ∀ r' < 8, r' ≠ r → ∀ l, O4 k d h hρ L b0 r l → ¬O4 k d h hρ L b0 r' l := fun r hr r' hr' hne l h1 h2 => o4_apart h hρ hTA hr hr' hne l h1 h2
  have hOp {r : Nat} (hr : r < 8) : ∀ l, O4 k d h hρ L b0 r l → (M l).plain := fun l hl => by
    rcases hl with hl | hl
    · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := names4
      rcases hl with hl | hl | hl <;> obtain ⟨_, _, rfl⟩ := wv_mem.1 hl <;> refine hM.plain r hr _ ⟨_, _, _, rfl⟩ fun o _ e => ?_ <;> simp only [sr, Loc.byte.injEq] at e
      · exact n7 e.1
      · exact n8 e.1
      · exact n9 e.1
    · exact hM.mine l (own4_mine h hρ (hA hr) hTA hl)
  have hI' : ∀ r, ∃ I : Nat → Nat, r < 8 → _ := fun r => if hr : r < 8 then (hS r hr).chosen.imp fun _ h _ => h else ⟨fun _ => 0, fun h => absurd h hr⟩
  have hJ' : ∀ r, ∃ J : Nat → Nat, r < 8 → _ := fun r => if hr : r < 8 then (hS r hr).tied.imp fun _ h _ => h else ⟨fun _ => 0, fun h => absurd h hr⟩
  choose I hI using hI'
  choose J hJ using hJ'
  refine ⟨fun r l => Shr (blk h hρ r) l ∨ Mine k ρ l, O4 k d h hρ L b0, fun _ _ => G4, fun _ _ => [], true, fun r M' Ts' => (∀ l, O4 k d h hρ L b0 r l → (M' l).plain) ∧ HoldsV M' (blk h hρ r) nmA 0 (pre (na4 k d ρ L b0) 8) ∧ HoldsV M' (blk h hρ r) nmE 0 (pre (te4 k d ρ L b0) 8) ∧
    (∀ i < na4 k d ρ L b0 r, M'.Has (outw k ρ (pre (na4 k d ρ L b0) r + i)) (I r i + st L r)) ∧ (∀ i < te4 k d ρ L b0 r, pre (na4 k d ρ L b0) 8 + (pre (te4 k d ρ L b0) r + i) < 2048 → M'.Has (outw k ρ (pre (na4 k d ρ L b0) 8 + (pre (te4 k d ρ L b0) r + i))) (J r i + st L r)) ∧
    (∀ i < te4 k d ρ L b0 r, pre (te4 k d ρ L b0) r + i < 2048 → M'.Has (wsw k ρ (pre (te4 k d ρ L b0) r + i) 0) (J r i + st L r) ∧ M'.Has (wsw k ρ (pre (te4 k d ρ L b0) r + i) 1) (sv3 (J r i % 2) (pw k d ρ L r (J r i / 2)))) ∧ ∀ q < 1024, Ts' q = T2888 (t := tb h hρ r q) F, ?_⟩
  constructor
  · refine ⟨_, fun r hr q hq => ?_, .inl fun _ _ _ h => h⟩
    rw [hT r hr q hq]; exact stay4 h hρ hr (hte r)
  · exact .inl rfl
  · intro r hr
    have hs {l : Loc} (hl : Shr (blk h hρ r) l) : ¬Aw k ρ l ∧ (∀ r' < 8, r' ≠ r → ¬(Shr (blk h hρ r') l ∨ Mine k ρ l)) ∧ (true = true ∨ Home (blk h hρ r) l) := by
      obtain ⟨_, _, _, rfl⟩ := hl
      refine ⟨fun ⟨i, _, hm⟩ => ?_, fun r' hr' hne hl' => ?_, .inl rfl⟩
      · obtain ⟨_, _, e⟩ := mine_heap h hm; cases e
      · rcases hl' with ⟨_, _, _, e⟩ | hm
        · simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact hne (blk_inj h hρ hr' hr e.2.1.1.symm)
        · obtain ⟨_, _, e⟩ := mine_heap h hm; cases e
    have hvs {nm : String} {o : Nat} {l : Loc} (hl : l ∈ wv (blk h hρ r) nm o) : Shr (blk h hρ r) l := by obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact ⟨_, _, _, rfl⟩
    have hws {o : Nat} {l : Loc} (hl : l ∈ wd (blk h hρ r) o) : Shr (blk h hρ r) l := by obtain ⟨_, _, rfl⟩ := wd_mem.1 hl; exact ⟨_, _, _, rfl⟩
    have hln := ln_le (L := L) (r := r) hL2.2
    have hst := st_le hr hL2.1
    have hP := pre_pack (f := na4 k d ρ L b0) (g := te4 k d ρ L b0) r
    have hAr := hA hr; have hEr := hE hr
    refine pfx4 h hρ (na := na4 k d ρ L b0) (te := te4 k d ρ L b0) (n := N + 1) hr (fun j hj => by have := hA hj; omega) (fun j _ => hte j) (hC r hr) (hOp hr) (fun _ h _ => by cases h) (fun l hl => .inl hl) (fun j _ l hl => hs (hvs hl)) (hT r hr) fun M1 Ts1 hpl hsame h1 h2 h3 hT1 => ?_
    rw [hP] at h1
    have keep {o v : Nat} (hv : Holds4 M (blk h hρ r) o v) : Holds4 M1 (blk h hρ r) o v := hv.eq_of fun l hl _ => hsame l fun hw => by
      obtain ⟨_, _, rfl⟩ := wd_mem.1 hl
      obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := names4
      rcases hw with hw | hw | hw <;> obtain ⟨_, _, e⟩ := wv_mem.1 hw <;> simp only [sr, Loc.byte.injEq] at e
      · exact n7 e.1.symm
      · exact n8 e.1.symm
      · exact n9 e.1.symm
    refine emit4 h hρ (B := B + 24) (n := N) (I := I r) (J := J r) (V := fun i => sv3 (J r i % 2) (pw k d ρ L r (J r i / 2))) (E := ne4 k d ρ L b0 r) (te := te4 k d ρ L b0 r) (pa := pre (na4 k d ρ L b0) r) (pe := pre (te4 k d ρ L b0) r) hF hr h1 (by omega) (by omega) (by omega) h2 hTA hAr rfl (by have : ne4 k d ρ L b0 r ≤ ln L r := num_le _ _; omega) (by omega)
      (fun i hi => let ⟨a, _, c⟩ := (hI r hr).1 i hi; ⟨keep c, by omega⟩) (fun i hi => let ⟨a, _, c, e⟩ := (hJ r hr).1 i hi; ⟨keep c, by omega, keep e, sv3_lt⟩) hpl (fun _ h _ => by cases h) (fun l hl => .inr hl)
      (fun l hl => hs (hl.elim (fun ⟨_, _, h⟩ => hvs h) fun ⟨_, h⟩ => hws h)) hT1 fun M2 Ts2 hpl2 hsame2 ho1 ho2 hws2 hT2 => ⟨hpl2, fun j hj => ?_, fun j hj => ?_, ho1, ho2, hws2, hT2⟩
    · rw [hsame2 _ fun hw => mine_offV h hρ (nm := nmA) (o := 0) (r := r) (wv_mem.2 ⟨j, hj, rfl⟩) (own4_mine h hρ hAr hTA hw)]; exact h2 j hj
    · rw [hsame2 _ fun hw => mine_offV h hρ (nm := nmE) (o := 0) (r := r) (wv_mem.2 ⟨j, hj, rfl⟩) (own4_mine h hρ hAr hTA hw)]; exact h3 j hj
  · exact hap
  · intro Ms Ts' hFn
    refine .inr ⟨fun _ => rfl, fun r hr => ⟨9653, fun q hq => by rw [(hFn r hr).2.2.2.2.2.2 q hq]; exact T2888_arr⟩, ?_⟩
    obtain ⟨M', k1, k2, k3⟩ := glue (O := O4 k d h hρ L b0) hap Ms M
    have hoff {r : Nat} (hr : r < 8) {l : Loc} (hl : O4 k d h hρ L b0 r l) : (∃ nm o, l = .byte nm (some ((blk h hρ r : Nat), none)) o ∧ nm ≠ srVar.name) ∨ Mine k ρ l := by
      obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := names4
      rcases hl with (hl | hl | hl) | hl
      · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact .inl ⟨_, _, rfl, n7⟩
      · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact .inl ⟨_, _, rfl, n8⟩
      · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact .inl ⟨_, _, rfl, n9⟩
      · exact .inr (own4_mine h hρ (hA hr) hTA hl)
    have hpl {l : Loc} (hl : (M l).plain) : (M' l).plain := by
      by_cases h1 : ∃ r < 8, O4 k d h hρ L b0 r l
      · obtain ⟨r, hr, h1⟩ := h1
        have hp := (hFn r hr).1 l h1
        rw [k2 r hr l h1 hp]; exact hp
      · rw [k3 l (fun r hr h2 => h1 ⟨r, hr, h2⟩) hl]; exact hl
    refine ⟨M', k1, fun Ts'' hT'' => next M' Ts'' ⟨⟨fun l hl => ?_, fun R hR l hl ho => hpl (hM.plain R hR l hl ho), fun R hR p hp j hj => ?_, fun l hl => hpl (hM.mine l hl)⟩, fun r hr j hj => ?_, fun r hr j hj => ?_, ?_⟩ fun r hr q hq => by rw [hT'' r hr q hq, (hFn r hr).2.2.2.2.2.2 q hq]⟩
    · have h1 : ∀ r < 8, ¬O4 k d h hρ L b0 r l := fun r hr hl' => by
        rcases hoff hr hl' with ⟨_, _, rfl, _⟩ | hm'
        · exact not_given h (ρ := ρ) (.inl ⟨_, _, _, rfl⟩) hl
        · exact not_given h (ρ := ρ) (c := 0) (.inr hm') hl
      rw [k3 l h1 ?_, hM.given l hl]
      rw [hM.given l hl]; exact mem0_plain h hl
    · have e := hM.score R hR p hp j hj
      rw [k3 _ (fun r hr h2 => ?_) (by rw [e]; trivial)]
      · exact e
      · rcases hoff hr h2 with ⟨_, _, e, hne⟩ | hm'
        · simp only [sr, Loc.byte.injEq] at e; exact hne e.1.symm
        · obtain ⟨_, _, e⟩ := mine_heap h hm'; cases e
    · have e := (hFn r hr).2.1 j hj
      rw [k2 r hr _ (.inl (.inr (.inl (wv_mem.2 ⟨j, hj, rfl⟩)))) (by rw [e]; trivial)]; exact e
    · have e := (hFn r hr).2.2.1 j hj
      rw [k2 r hr _ (.inl (.inr (.inr (wv_mem.2 ⟨j, hj, rfl⟩)))) (by rw [e]; trivial)]; exact e
    · obtain ⟨f, I', V', e1, e2, e3, e4⟩ := lead4 (k := k) (d := d) (ρ := ρ) hL3 htot (fun r hr => ⟨fun y hy => let ⟨a, b, _⟩ := (hI r hr).1 y hy; ⟨a, b⟩, (hI r hr).2⟩) fun r hr => ⟨fun y hy => let ⟨a, b, _⟩ := (hJ r hr).1 y hy; ⟨a, b⟩, (hJ r hr).2⟩
      have has {r v : Nat} {fp : Fp} (hr : r < 8) (hO : ∀ l ∈ fp, Own4 k ρ (na4 k d ρ L b0 r) (pre (na4 k d ρ L b0) r) (pre (na4 k d ρ L b0) 8) (pre (te4 k d ρ L b0) r) (te4 k d ρ L b0 r) l) (hv : (Ms r).Has fp v) : M'.Has fp v := hv.mono fun l hl b hb => by
        rw [k2 r hr l (.inr (hO l hl)) (by rw [hb]; trivial)]; exact hb
      refine ⟨f, I', V', e3 M' fun g hg => ?_, e4, fun g hg => ?_, fun g hg hg2 => ?_⟩
      · obtain ⟨r, hr, i, hi, rfl⟩ := pre_find hg
        rw [e1 r hr i hi]; exact has hr (fun l hl => .inl ⟨i, hi, hl⟩) ((hFn r hr).2.2.2.1 i hi)
      · obtain ⟨r, hr, i, hi, rfl⟩ := pre_find (show g < pre (te4 k d ρ L b0) 8 by omega)
        obtain ⟨h1, h2⟩ := (hFn r hr).2.2.2.2.2.1 i hi (by omega)
        rw [(e2 r hr i hi).1, (e2 r hr i hi).2]
        exact ⟨has hr (fun l hl => .inr (.inr ⟨i, hi, by omega, .inl hl⟩)) h1, has hr (fun l hl => .inr (.inr ⟨i, hi, by omega, .inr hl⟩)) h2⟩
      · obtain ⟨r, hr, i, hi, rfl⟩ := pre_find hg
        rw [(e2 r hr i hi).1]; exact has hr (fun l hl => .inr (.inl ⟨i, hi, hg2, hl⟩)) ((hFn r hr).2.2.2.2.1 i hi hg2)
end
end Lachesis.TopK
#print axioms Lachesis.TopK.step4

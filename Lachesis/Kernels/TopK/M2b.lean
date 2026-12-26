import Kernels.TopK.M2

/-! # The histogram's phase -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- How many of thread `q`'s scores are in bin `b`; how many of the row's. -/
noncomputable def cnt (R : Nat → Nat) (q L b : Nat) : Nat := ((List.range 16).filter fun i => ix q i < L ∧ bn R i = b).length
noncomputable def hst (R : Nat → Nat → Nat) (L b : Nat) : Nat := ((List.range 1024).map fun q => cnt (R q) q L b).sum

theorem hst_le (R : Nat → Nat → Nat) (L b : Nat) : hst R L b ≤ 16384 := by
  have : ∀ (l : List Nat), (l.map fun q => cnt (R q) q L b).sum ≤ 16 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      have : cnt (R q) q L b ≤ 16 := (List.length_filter_le _ _).trans (by simp)
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  exact (this _).trans (by simp)

theorem ticks_cnt {c q L m b : Nat} {R : Nat → Nat} {es : List Eff} (h : Tk c q L R m es) (hm : m ≤ 16) (hL : m = 16 ∨ L ≤ ix q m) :
    (ticksAt (wd c (288 + 4 * b)) es).length = cnt R q L b ∧ ∀ x ∈ ticksAt (wd c (288 + 4 * b)) es, x.1 = .alu (.add 32) ∧ x.2.1 = 1 := by
  classical
  obtain ⟨h1, x, rfl⟩ := h
  unfold ticksAt
  rw [List.filterMap_map]
  constructor
  · have e1 : cnt R q L b = ((List.range m).filter fun i => bn R i = b).length := by
      unfold cnt
      obtain ⟨j, hj⟩ : ∃ j, 16 = m + j := ⟨16 - m, by omega⟩
      rw [hj, List.range_add, List.filter_append, List.length_append]
      have : ((List.map (fun x => m + x) (List.range j)).filter fun i => decide (ix q i < L ∧ bn R i = b)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i hi
        obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hi
        have := List.mem_range.1 hi'
        rcases hL with hL | hL
        · omega
        · have : L ≤ ix q (m + i') := by unfold ix at hL ⊢; omega
          simp; omega
      rw [this, List.length_nil, Nat.add_zero]
      congr 1
      exact List.filter_congr fun i hi => by simp [h1 i (List.mem_range.1 hi)]
    rw [e1]
    generalize List.range m = l
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases hb : bn R i = b
      · rw [List.filterMap_cons_some (by simp [hb]; rfl), List.filter_cons_of_pos (by simpa using hb), List.length_cons, List.length_cons, ih]
      · rw [List.filterMap_cons_none (by have : ¬wd c (288 + 4 * bn R i) = wd c (288 + 4 * b) := fun h => hb (by have := wd_inj h; omega)
                                         simp [this]), List.filter_cons_of_neg (by simpa using hb), ih]
  · intro y hy
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hy
    simp only [Function.comp] at hi
    split at hi
    · cases hi; exact ⟨rfl, rfl⟩
    · cases hi

/-- **What a counter holds after a phase** in which some threads added 1 to it: `n q` times thread `q`. -/
theorem settled_ones {M M' : Mem} {es : Nat → List Eff} {fin : Fp → Nat} {c o v : Nat} {n : Nat → Nat} (hf : Linear M es fin) (hv : Holds4 M c o v)
    (hn : ∀ q < 1024, (ticksAt (wd c o) (es q)).length = n q ∧ ∀ x ∈ ticksAt (wd c o) (es q), x.1 = .alu (.add 32) ∧ x.2.1 = 1)
    (hs : v + ((List.range 1024).map n).sum < 2 ^ 32)
    (hsep : ∀ q < 1024, ∀ x ∈ es q, (∃ op a v, x = .tick (wd c o) op a v) ∨ ∀ l ∈ wd c o, l ∉ x.locs)
    (hsame : ∀ l, ¬Wrote es l → M' l = M l)
    (htick : ∀ t < 1024, ∀ fp op a v, .tick fp op a v ∈ es t → ∀ i l, fp[i]? = some l → M' l = .num (fin fp / 256 ^ i % 256)) :
    Holds4 M' c o (v + ((List.range 1024).map n).sum) := by
  classical
  obtain ⟨L, hp, hc⟩ := hf (wd c o) v (by simp [wd]) (hv.word (by omega))
  have hlen : L.length = ((List.range 1024).map n).sum := by
    rw [hp.length_eq, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun q hq => (hn q (List.mem_range.1 hq)).1)
  have hfin : fin (wd c o) = v + ((List.range 1024).map n).sum := by
    rw [← hlen]
    refine chain_ones (fun x hx => ?_) (by omega) hc
    obtain ⟨q, hq, hx⟩ := List.mem_flatMap.1 (hp.subset hx)
    exact (hn q (List.mem_range.1 hq)).2 x hx
  by_cases hw : ∃ q < 1024, ∃ op a x, .tick (wd c o) op a x ∈ es q
  · obtain ⟨q, hq, op, a, x, hx⟩ := hw
    rw [← hfin]
    exact fun j hj => htick q hq _ _ _ _ hx j _ (by simp [wd, hj])
  · have hnw : ∀ l ∈ wd c o, ¬Wrote es l := by
      rintro l hl ⟨q, hq, x, hx, hl'⟩
      rcases hsep q hq x hx with ⟨op, a, v, rfl⟩ | h
      · exact hw ⟨q, hq, op, a, v, hx⟩
      · exact h l hl hl'
    have h0 : ((List.range 1024).map n).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro m hm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      rw [← (hn q (List.mem_range.1 hq)).1, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
      intro y hy
      unfold ticksAt at hy
      obtain ⟨x, hx, hy⟩ := List.mem_filterMap.1 hy
      cases x <;> simp at hy
      obtain ⟨rfl, -⟩ := hy
      exact hw ⟨q, List.mem_range.1 hq, _, _, _, hx⟩
    rw [h0, Nat.add_zero]
    exact hv.same fun l hl => hsame l (hnw l hl)

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem side0 {q : Nat} (hq : q < 1024) : v54 k (th h (blk h hρ 0) q) = ix q (4 * 0) ∧ v178 k (th h (blk h hρ 0) q) = ix q (4 * 0 + 1) ∧ v184 k (th h (blk h hρ 0) q) = ix q (4 * 0 + 2) ∧ v190 k (th h (blk h hρ 0) q) = ix q (4 * 0 + 3) ∧ (∀ K < 2 ^ 32, aA (v50 k (th h (blk h hρ 0) q)) K = 1280 + (288 + 4 * lo K)) ∧ (∀ K < 2 ^ 32, aB (v50 k (th h (blk h hρ 0) q)) K = 1280 + (288 + 4 * hi K)) ∧ (∀ K < 2 ^ 32, aC (v50 k (th h (blk h hρ 0) q)) K = 1280 + (288 + 4 * lo K)) ∧ (∀ K < 2 ^ 32, aB (v50 k (th h (blk h hρ 0) q)) K = 1280 + (288 + 4 * hi K)) := by
  have hv : (th h (blk h hρ 0) q).2.val = q := th_val h hq
  have hw := win0 h (th h (blk h hρ 0) q) (rk0 h hρ)
  exact ⟨(by rw [s54 h, hv]; unfold ix; omega), (by rw [s178 h, hv]; unfold ix; omega), (by rw [s184 h, hv]; unfold ix; omega), (by rw [s190 h, hv]; unfold ix; omega), fun K hK => (by rw [show v50 k (th h (blk h hρ 0) q) = 1280 by change win k _ + 1280 = _; rw [hw]]; exact aA_eq hK), fun K hK => (by rw [show v50 k (th h (blk h hρ 0) q) = 1280 by change win k _ + 1280 = _; rw [hw]]; exact aB_eq hK), fun K hK => (by rw [show v50 k (th h (blk h hρ 0) q) = 1280 by change win k _ + 1280 = _; rw [hw]]; exact aC_eq hK), fun K hK => (by rw [show v50 k (th h (blk h hρ 0) q) = 1280 by change win k _ + 1280 = _; rw [hw]]; exact aB_eq hK)⟩
theorem side1 {q : Nat} (hq : q < 1024) : v76 k (th h (blk h hρ 0) q) = ix q (4 * 1) ∧ v85 k (th h (blk h hρ 0) q) = ix q (4 * 1 + 1) ∧ v89 k (th h (blk h hρ 0) q) = ix q (4 * 1 + 2) ∧ v81 k (th h (blk h hρ 0) q) = ix q (4 * 1 + 3) ∧ (∀ K < 2 ^ 32, aA (v50 k (th h (blk h hρ 0) q)) K = 1280 + (288 + 4 * lo K)) ∧ (∀ K < 2 ^ 32, aD (v50 k (th h (blk h hρ 0) q)) K = 1280 + (288 + 4 * hi K)) ∧ (∀ K < 2 ^ 32, aE (v50 k (th h (blk h hρ 0) q)) K = 1280 + (288 + 4 * lo K)) ∧ (∀ K < 2 ^ 32, aD (v50 k (th h (blk h hρ 0) q)) K = 1280 + (288 + 4 * hi K)) := by
  have hv : (th h (blk h hρ 0) q).2.val = q := th_val h hq
  have hw := win0 h (th h (blk h hρ 0) q) (rk0 h hρ)
  exact ⟨(by rw [s76 h, hv]; unfold ix; omega), (by rw [s235 h, hv]; unfold ix; omega), (by rw [s242 h, hv]; unfold ix; omega), (by rw [s249 h, hv]; unfold ix; omega), fun K hK => (by rw [show v50 k (th h (blk h hρ 0) q) = 1280 by change win k _ + 1280 = _; rw [hw]]; exact aA_eq hK), fun K hK => (by rw [show v50 k (th h (blk h hρ 0) q) = 1280 by change win k _ + 1280 = _; rw [hw]]; exact aD_eq hK), fun K hK => (by rw [show v50 k (th h (blk h hρ 0) q) = 1280 by change win k _ + 1280 = _; rw [hw]]; exact aE_eq hK), fun K hK => (by rw [show v50 k (th h (blk h hρ 0) q) = 1280 by change win k _ + 1280 = _; rw [hw]]; exact aD_eq hK)⟩
theorem side2 {q : Nat} (hq : q < 1024) : v96 k (th h (blk h hρ 0) q) = ix q (4 * 2) ∧ v105 k (th h (blk h hρ 0) q) = ix q (4 * 2 + 1) ∧ v109 k (th h (blk h hρ 0) q) = ix q (4 * 2 + 2) ∧ v101 k (th h (blk h hρ 0) q) = ix q (4 * 2 + 3) ∧ (∀ K < 2 ^ 32, aA (v50 k (th h (blk h hρ 0) q)) K = 1280 + (288 + 4 * lo K)) ∧ (∀ K < 2 ^ 32, aD (v50 k (th h (blk h hρ 0) q)) K = 1280 + (288 + 4 * hi K)) ∧ (∀ K < 2 ^ 32, aE (v50 k (th h (blk h hρ 0) q)) K = 1280 + (288 + 4 * lo K)) ∧ (∀ K < 2 ^ 32, aD (v50 k (th h (blk h hρ 0) q)) K = 1280 + (288 + 4 * hi K)) := by
  have hv : (th h (blk h hρ 0) q).2.val = q := th_val h hq
  have hw := win0 h (th h (blk h hρ 0) q) (rk0 h hρ)
  exact ⟨(by rw [s96 h, hv]; unfold ix; omega), (by rw [s295 h, hv]; unfold ix; omega), (by rw [s302 h, hv]; unfold ix; omega), (by rw [s309 h, hv]; unfold ix; omega), fun K hK => (by rw [show v50 k (th h (blk h hρ 0) q) = 1280 by change win k _ + 1280 = _; rw [hw]]; exact aA_eq hK), fun K hK => (by rw [show v50 k (th h (blk h hρ 0) q) = 1280 by change win k _ + 1280 = _; rw [hw]]; exact aD_eq hK), fun K hK => (by rw [show v50 k (th h (blk h hρ 0) q) = 1280 by change win k _ + 1280 = _; rw [hw]]; exact aE_eq hK), fun K hK => (by rw [show v50 k (th h (blk h hρ 0) q) = 1280 by change win k _ + 1280 = _; rw [hw]]; exact aD_eq hK)⟩
theorem side3 {q : Nat} (hq : q < 1024) : v116 k (th h (blk h hρ 0) q) = ix q (4 * 3) ∧ v125 k (th h (blk h hρ 0) q) = ix q (4 * 3 + 1) ∧ v129 k (th h (blk h hρ 0) q) = ix q (4 * 3 + 2) ∧ v121 k (th h (blk h hρ 0) q) = ix q (4 * 3 + 3) ∧ (∀ K < 2 ^ 32, aA (v50 k (th h (blk h hρ 0) q)) K = 1280 + (288 + 4 * lo K)) ∧ (∀ K < 2 ^ 32, aD (v50 k (th h (blk h hρ 0) q)) K = 1280 + (288 + 4 * hi K)) ∧ (∀ K < 2 ^ 32, aE (v50 k (th h (blk h hρ 0) q)) K = 1280 + (288 + 4 * lo K)) ∧ (∀ K < 2 ^ 32, aD (v50 k (th h (blk h hρ 0) q)) K = 1280 + (288 + 4 * hi K)) := by
  have hv : (th h (blk h hρ 0) q).2.val = q := th_val h hq
  have hw := win0 h (th h (blk h hρ 0) q) (rk0 h hρ)
  exact ⟨(by rw [s116 h, hv]; unfold ix; omega), (by rw [s355 h, hv]; unfold ix; omega), (by rw [s362 h, hv]; unfold ix; omega), (by rw [s369 h, hv]; unfold ix; omega), fun K hK => (by rw [show v50 k (th h (blk h hρ 0) q) = 1280 by change win k _ + 1280 = _; rw [hw]]; exact aA_eq hK), fun K hK => (by rw [show v50 k (th h (blk h hρ 0) q) = 1280 by change win k _ + 1280 = _; rw [hw]]; exact aD_eq hK), fun K hK => (by rw [show v50 k (th h (blk h hρ 0) q) = 1280 by change win k _ + 1280 = _; rw [hw]]; exact aE_eq hK), fun K hK => (by rw [show v50 k (th h (blk h hρ 0) q) = 1280 by change win k _ + 1280 = _; rw [hw]]; exact aD_eq hK)⟩

/-- The memory when the histogram is done. -/
structure Counted (k : KLaunch) (d : KDecoded) (ρ c L : Nat) (R : Nat → Nat → Nat) (M : Mem) : Prop extends Mid k d ρ c M where
  hist : ∀ b < 4096, Holds4 M c (288 + 4 * b) (hst R L b)
  above : Holds4 M c 0 0
  equal : Holds4 M c 128 0

theorem mid2 {n F B L : Nat} {M : Mem} {Ts : Nat → Tree} (hL : L ≤ 16384) (hM : Zeroed k d ρ (blk h hρ 0) M)
    (hT : ∀ q < 1024, ∃ a1 a2 a3 a4 a5 a6 a7 a8, (∀ i < 8, Duo k d ρ L (4 * q + 4096 * (i / 2) + 2 * (i % 2)) ([a2, a1, a4, a3, a6, a5, a8, a7].getD i 0)) ∧ Ts q = (T193 (t := th h (blk h hρ 0) q) F L L a1 a2 a3 a4 a5 a6 a7 a8).next [])
    (next : ∀ M Ts R, (∀ q < 1024, Halves k d ρ L q (R q)) → Counted k d ρ (blk h hρ 0) L R M → (∀ q < 1024, Ts q = (T450' (t := th h (blk h hρ 0) q) F L L (R q) (key (R q 0)) (key (R q 1))).next []) → Solo h hρ (B + 25) n 2 M Ts) :
    Solo h hρ (B + 25) (n + 1) 1 M Ts := by
  have : ∀ q, ∃ R : Nat → Nat, q < 1024 → Halves k d ρ L q R ∧ Ts q = (T193 (t := th h (blk h hρ 0) q) F L L (R 1) (R 0) (R 3) (R 2) (R 5) (R 4) (R 7) (R 6)).next [] := fun q => by
    by_cases hq : q < 1024
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, hd, hT⟩ := hT q hq
      refine ⟨fun i => [a2, a1, a4, a3, a6, a5, a8, a7].getD i 0, fun _ => ⟨fun i hi => ?_, hT⟩⟩
      rw [show ix q (2 * i) = 4 * q + 4096 * (i / 2) + 2 * (i % 2) by unfold ix; omega]; exact hd i hi
    · exact ⟨fun _ => 0, fun h => absurd h hq⟩
  choose R hR' using this
  have hR := fun q hq => (hR' q hq).2.trans (T193_next (t := th h (blk h hρ 0) q) F L L (R q))
  have hhist : ∀ b < 4096, ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) (288 + 4 * b) x := fun b hb => ⟨0, by decide, hM.hist b hb⟩
  have own {b : Nat} {l : Loc} (hl : l ∈ wd (blk h hρ 0) (288 + 4 * b)) : Own0 k ρ (blk h hρ 0) l := wd_own hl
  refine Solo.phase h hρ (R := fun _ _ => False) (A := fun l => ∃ b < 4096, l ∈ wd (blk h hρ 0) (288 + 4 * b)) (B := B + 25)
    (fun q es T => ∃ m ≤ 16, (m = 16 ∨ L ≤ ix q m) ∧ Tk (blk h hρ 0) q L (R q) m es ∧ T = T450' (t := th h (blk h hρ 0) q) F L L (R q) (key (R q 0)) (key (R q 1))) hM.toMid
    (fun l ⟨b, _, hl⟩ => ⟨own hl, fun _ _ => id⟩) (fun q hq => ?_) (fun w hw => ?_) ?_ (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hR q hq]
    have hv : (th h (blk h hρ 0) q).2.val = q := th_val h hq
    have hD : ∀ a b, Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ b < 4096, l ∈ wd (blk h hρ 0) (288 + 4 * b)) [] (0 + 1024 * 0) 0 (T450' (t := th h (blk h hρ 0) q) F L L (R q) (ky a) (ky b)) := fun _ _ => id450 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨c00, c01, c02, c03, a00, a01, a02, a03⟩ := side0 h hρ hq
    obtain ⟨c10, c11, c12, c13, a10, a11, a12, a13⟩ := side1 h hρ hq
    obtain ⟨c20, c21, c22, c23, a20, a21, a22, a23⟩ := side2 h hρ hq
    obtain ⟨c30, c31, c32, c33, a30, a31, a32, a33⟩ := side3 h hρ hq
    exact Free.vec h hρ (R := R q) (g := 0) hq hL (by omega) rfl rfl c00 c01 c02 c03 a00 a01 a02 a03 (fun a b => hD a b) fun a b => Free.vec h hρ (R := R q) (g := 1) hq hL (by omega) rfl rfl c10 c11 c12 c13 a10 a11 a12 a13 (fun _ _ => hD a b) fun _ _ =>
      Free.vec h hρ (R := R q) (g := 2) hq hL (by omega) rfl rfl c20 c21 c22 c23 a20 a21 a22 a23 (fun _ _ => hD a b) fun _ _ => Free.vec h hρ (R := R q) (g := 3) hq hL (by omega) rfl rfl c30 c31 c32 c33 a30 a31 a32 a33 (fun _ _ => hD a b) fun _ _ => hD a b
  · refine Ww.lanes (P := fun q es T => ∃ m ≤ 16, (m = 16 ∨ L ≤ ix q m) ∧ Tk (blk h hρ 0) q L (R q) m es ∧ T = T450' (t := th h (blk h hρ 0) q) F L L (R q) (key (R q 0)) (key (R q 1))) (n := B + 24) (fun q hq => ?_) fun q es T hT => by
      obtain ⟨_, _, _, _, hT⟩ := hT; rw [hT]; exact rfl
    have hq' : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q at *
    rw [hR q hq']
    have hv : (th h (blk h hρ 0) q).2.val = q := th_val h hq'
    obtain ⟨c00, c01, c02, c03, a00, a01, a02, a03⟩ := side0 h hρ hq'
    obtain ⟨c10, c11, c12, c13, a10, a11, a12, a13⟩ := side1 h hρ hq'
    obtain ⟨c20, c21, c22, c23, a20, a21, a22, a23⟩ := side2 h hρ hq'
    obtain ⟨c30, c31, c32, c33, a30, a31, a32, a33⟩ := side3 h hρ hq'
    have h0 : Tk (blk h hρ 0) q L (R q) (4 * 0) [] := ⟨fun i hi => by omega, fun _ => 0, rfl⟩
    have fin_ {a b m n : Nat} {es : List Eff} {rd : Nat → Loc → Prop} (hm : m ≤ 16) (hm' : m = 16 ∨ L ≤ ix q m) (hk : Tk (blk h hρ 0) q L (R q) m es) (ha : ky a = key (R q 0)) (hb : ky b = key (R q 1)) :
        Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q (fun es T => ∃ m ≤ 16, (m = 16 ∨ L ≤ ix q m) ∧ Tk (blk h hρ 0) q L (R q) m es ∧ T = T450' (t := th h (blk h hρ 0) q) F L L (R q) (key (R q 0)) (key (R q 1))) n es (T450' (t := th h (blk h hρ 0) q) F L L (R q) (ky a) (ky b)) := by
      rw [ha, hb]; exact .stop ⟨m, hm, hm', hk, rfl⟩ rfl
    refine Lw.vec h hρ (R := R q) (g := 0) (n := B + 18) hq' hL (by omega) rfl rfl c00 c01 c02 c03 a00 a01 a02 a03 hhist h0 (fun a b es m hm hm' hk ha hb => fin_ (by omega) (.inr hm') hk ha hb) fun a b es hk ha hb' => ?_
    refine Lw.vec h hρ (R := R q) (g := 1) (n := B + 12) hq' hL (by omega) rfl rfl c10 c11 c12 c13 a10 a11 a12 a13 hhist hk (fun _ _ es m hm hm' hk _ _ => fin_ (by omega) (.inr hm') hk ha hb') fun _ _ es hk _ _ => ?_
    refine Lw.vec h hρ (R := R q) (g := 2) (n := B + 6) hq' hL (by omega) rfl rfl c20 c21 c22 c23 a20 a21 a22 a23 hhist hk (fun _ _ es m hm hm' hk _ _ => fin_ (by omega) (.inr hm') hk ha hb') fun _ _ es hk _ _ => ?_
    refine Lw.vec h hρ (R := R q) (g := 3) (n := B) hq' hL (by omega) rfl rfl c30 c31 c32 c33 a30 a31 a32 a33 hhist hk (fun _ _ es m hm hm' hk _ _ => fin_ (by omega) (.inr hm') hk ha hb') fun _ _ es hk _ _ => fin_ (m := 16) (by omega) (.inl rfl) hk ha hb'
  · rintro q hq es T ⟨m, _, _, ⟨_, x, rfl⟩, _⟩ y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨wd_nodup, fun l hl => own hl⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      obtain ⟨m, _, _, ⟨_, a, ha⟩, _⟩ := hP q hq
      obtain ⟨m', _, _, ⟨_, a', ha'⟩, _⟩ := hP q' hq'
      rw [ha] at hx; rw [ha'] at hy
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i', -, rfl⟩ := List.mem_map.1 hy
      by_cases he : bn (R q) i = bn (R q') i'
      · exact .inl (by rw [he])
      · exact .inr (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    have nw {o : Nat} (ho : o + 4 ≤ 288) : ∀ l ∈ wd (blk h hρ 0) o, M' l = M l := fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => by
      obtain ⟨m, _, _, ⟨_, a, ha⟩, _⟩ := hP q hq
      rw [ha] at hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact wd_disj (o := o) (o' := 288 + 4 * bn (R q) i) (by omega) l hl hl'
    refine ⟨⟨395, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' R (fun q hq => (hR' q hq).1) ⟨hM', fun b hb => ?_, hM.above.same (nw (by omega)), hM.equal.same (nw (by omega))⟩ fun q hq => ?_⟩
    · obtain ⟨m, _, _, _, hT⟩ := hP q hq; rw [hT]; unfold T450' T450; exact ⟨_, rfl⟩
    · have := settled_ones (n := fun q => cnt (R q) q L b) hf (hM.hist b hb) (fun q hq => ?_) (by have := hst_le R L b; unfold hst at this; omega) (fun q hq x hx => ?_) hs htick
      · rwa [Nat.zero_add] at this
      · obtain ⟨m, hm, hm', hk, _⟩ := hP q hq; exact ticks_cnt hk hm hm'
      · obtain ⟨m, _, _, ⟨_, a, ha⟩, _⟩ := hP q hq
        rw [ha] at hx
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        by_cases he : bn (R q) i = b
        · exact .inl ⟨_, _, _, by rw [he]⟩
        · exact .inr (wd_disj (by omega))
    · obtain ⟨m, _, _, _, hT⟩ := hP q hq; rw [hT'' q hq, hT]
end
end Lachesis.TopK

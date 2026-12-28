import Kernels.TopK.D5

/-! # The third step's first two phases: the prefix, the bin at the margin -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- A word of a shared variable of block `c`. -/
def wv (c : Nat) (n : String) (o : Nat) : Fp := (List.range 4).map fun j => .byte n (some (c, none)) (o + j)
omit [Behind] in
theorem wv_mem {c o : Nat} {n : String} {l : Loc} : l ∈ wv c n o ↔ ∃ j < 4, l = .byte n (some (c, none)) (o + j) := by
  unfold wv; simp only [List.mem_map, List.mem_range, eq_comm]
/-- The blocks' counts, one word for each block. -/
def nmC : String := topk true "14s_local_counts"

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)

/-- What block `r` may write in the third step: its own memory but the mbarriers, and its count in every block. -/
def X3 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r : Nat) (l : Loc) : Prop := (∃ o, 32 ≤ o ∧ l = sr (blk h hρ r) o) ∨ (∃ v u o, l = .byte v (some (((blk h hρ r : Fin _) : Nat), some u)) o) ∨ ∃ R < 8, l ∈ wv (blk h hρ R) nmC (4 * r)

/-- One phase of the third step, whatever may be loaded: `rd` holds of the block's own words but those where the others' keys go. -/
abbrev Pw3 (r : Nat) (rd O : Loc → Prop) (B b : Nat) (Fin After : Mem → (Nat → Tree) → Prop) (M : Mem) (Ts : Nat → Tree) : Prop :=
  Ph (eb h hρ r) (mem0 k d) (Given k) rd O (Dl k (blk h hρ r)) false B Fin After b M Ts
omit h hρ in
def OwnR (c : Nat) (rd : Loc → Prop) : Prop := ∀ o, o < 148352 ∨ 148416 ≤ o → rd (sr c o)
omit [Behind] in
theorem OwnR.wd {c o : Nat} {rd : Loc → Prop} (h : OwnR c rd) (ho : o + 4 ≤ 148352) {l : Loc} (hl : l ∈ TopK.wd c o) : rd l := by
  obtain ⟨j, _, rfl⟩ := wd_mem.1 hl; exact h _ (.inl (by omega))

/-- What a block may write: at least its own words between the mbarriers and those places. -/
structure OwnO (k : KLaunch) (c : Nat) (O : Loc → Prop) : Prop where
  own : ∀ o, 32 ≤ o → o < 148352 → O (sr c o)
  given : ∀ l, O l → ¬Given k l
omit [Behind] in
theorem OwnO.wd {c o : Nat} {O : Loc → Prop} (h : OwnO k c O) (h1 : 32 ≤ o) (h2 : o + 4 ≤ 148352) {l : Loc} (hl : l ∈ TopK.wd c o) : O l := by
  obtain ⟨j, _, rfl⟩ := wd_mem.1 hl; exact h.own _ (by omega) (by omega)

/-- What block `r` holds in the third step. -/
structure S3 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (L r : Nat) (M : Mem) : Prop where
  given : ∀ l, Given k l → M l = mem0 k d l
  plain : ∀ l, X3 k d h hρ r l → (M l).plain
  score : ∀ p < 8 * ((ln L r + 7) / 8), ∀ j < 2, M (sr (blk h hρ r) (17024 + 2 * p + j)) = .num (val k d ρ L (st L r + p) / 256 ^ j % 256)

include h hρ
variable {r q : Nat}

omit h hρ [Behind] in
theorem nmC_ne : nmC ≠ srVar.name := by unfold nmC; decide +kernel
omit [Behind] in
theorem x3_shr {l : Loc} (hl : X3 k d h hρ r l) : ∃ R < 8, Shr (blk h hρ R) l ∨ Shr (blk h hρ r) l := by
  rcases hl with ⟨o, _, rfl⟩ | ⟨v, u, o, rfl⟩ | ⟨R, hR, hl⟩
  · exact ⟨0, by omega, .inr ⟨_, _, _, rfl⟩⟩
  · exact ⟨0, by omega, .inr ⟨_, _, _, rfl⟩⟩
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 hl; exact ⟨R, hR, .inl ⟨_, _, _, rfl⟩⟩
theorem x3_given {l : Loc} (hl : X3 k d h hρ r l) : ¬Given k l := fun hg => by
  obtain ⟨R, _, hs | hs⟩ := x3_shr h hρ hl
  · exact not_given h (ρ := ρ) (.inl hs) hg
  · exact not_given h (ρ := ρ) (.inl hs) hg
omit [Behind] in
theorem x3_apart {r' : Nat} (hr : r < 8) (hr' : r' < 8) (hne : r' ≠ r) (l : Loc) (h1 : X3 k d h hρ r l) (h2 : X3 k d h hρ r' l) : False := by
  have hb (e : ((blk h hρ r : Fin _) : Nat) = blk h hρ r') : False := hne (blk_inj h hρ hr hr' e).symm
  rcases h1 with ⟨o, _, rfl⟩ | ⟨v, u, o, rfl⟩ | ⟨R, hR, h1⟩ <;> rcases h2 with ⟨o', _, e⟩ | ⟨v', u', o', e⟩ | ⟨R', hR', h2⟩
  · simp only [sr, Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact hb e.2.1.1
  · simp [sr] at e
  · obtain ⟨_, _, e⟩ := wv_mem.1 h2; simp only [sr, Loc.byte.injEq] at e; exact nmC_ne e.1.symm
  · simp [sr] at e
  · simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e; exact hb e.2.1.1
  · obtain ⟨_, _, e⟩ := wv_mem.1 h2; simp at e
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 h1; simp only [sr, Loc.byte.injEq] at e; exact nmC_ne e.1
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 h1; simp at e
  · obtain ⟨_, _, rfl⟩ := wv_mem.1 h1; obtain ⟨_, _, e⟩ := wv_mem.1 h2
    simp only [Loc.byte.injEq] at e; omega
theorem x3_own : OwnO k (blk h hρ r) (X3 k d h hρ r) := ⟨fun o h1 _ => .inl ⟨o, h1, rfl⟩, fun _ hl => x3_given h hρ hl⟩
omit [Behind] in
theorem wd_x3 {o : Nat} (ho : 32 ≤ o) {l : Loc} (hl : l ∈ wd (blk h hρ r) o) : X3 k d h hρ r l := by
  obtain ⟨j, _, rfl⟩ := wd_mem.1 hl; exact .inl ⟨_, by omega, rfl⟩

/-- What stays when a phase writes only below the staged scores. -/
theorem S3.next {L : Nat} {M M' : Mem} (hM : S3 k d h hρ L r M) (hp : ∀ l, X3 k d h hρ r l → (M' l).plain) (hs : ∀ l, ¬X3 k d h hρ r l → M' l = M l) (hk : ∀ p < 8 * ((ln L r + 7) / 8), ∀ j < 2, M' (sr (blk h hρ r) (17024 + 2 * p + j)) = M (sr (blk h hρ r) (17024 + 2 * p + j))) : S3 k d h hρ L r M' :=
  ⟨fun l hl => by rw [hs l fun hx => x3_given h hρ hx hl]; exact hM.given l hl, hp, fun p hp' j hj => (hk p hp' j hj).trans (hM.score p hp' j hj)⟩

theorem S3.nextO {L : Nat} {M M' : Mem} {O : Loc → Prop} (hM : S3 k d h hρ L r M) (hO : OwnO k (blk h hρ r) O) (hp : ∀ l, O l → (M' l).plain) (hs : ∀ l, ¬O l → M' l = M l) (hk : ∀ p < 8 * ((ln L r + 7) / 8), ∀ j < 2, M' (sr (blk h hρ r) (17024 + 2 * p + j)) = M (sr (blk h hρ r) (17024 + 2 * p + j))) : S3 k d h hρ L r M' := by
  refine ⟨fun l hl => by rw [hs l fun hx => hO.given l hx hl]; exact hM.given l hl, fun l hl => ?_, fun p hp' j hj => (hk p hp' j hj).trans (hM.score p hp' j hj)⟩
  by_cases h' : O l
  · exact hp l h'
  · rw [hs l h']; exact hM.plain l hl

omit [Behind] in
theorem v41s (hq : q < 1024) : v47 k (tb h hρ r q) = q % 32 ∧ v48 k (tb h hρ r q) = q / 32 := by
  have h19 : v2 k (tb h hρ r q) = q := th_val h hq
  constructor
  · rw [v47, h19, a_and, show 31 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [v48, h19, a_shr, show Nat.min (5 % 2 ^ 32) 32 = 5 from rfl, Nat.shiftRight_eq_div_pow]; omega
omit [Behind] in
theorem lanes3 (hq : q < 1024) : v393 k (tb h hρ r q) = ind (q % 32 < 1) ∧ v398 k (tb h hρ r q) = ind (q % 32 < 2) ∧ v403 k (tb h hρ r q) = ind (q % 32 < 4) ∧ v408 k (tb h hρ r q) = ind (q % 32 < 8) ∧ v413 k (tb h hρ r q) = ind (q % 32 < 16) ∧
    v416 k (tb h hρ r q) = ind (¬q % 32 = 31) ∧ v423 k (tb h hρ r q) = ind (q % 32 < q / 32) := by
  obtain ⟨e1, e2⟩ := v41s h hρ (r := r) hq
  simp only [v393, v398, v403, v408, v413, v416, v423, e1, e2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a_eq]; exact ind_iff (by omega)
  · rw [a_ltu]; exact ind_iff (by omega)
  · rw [a_ltu]; exact ind_iff (by omega)
  · rw [a_ltu]; exact ind_iff (by omega)
  · rw [a_ltu]; exact ind_iff (by omega)
  · rw [a_ne]; exact ind_iff (by omega)
  · rw [a_ltu]; exact ind_iff (by omega)
omit [Behind] in
theorem adr3 (hr : r < 8) (hq : q < 1024) : dis 32 (v1291 k (tb h hρ r q)) 528 = win k (tb h hρ r q) + (1280 + (528 + 4 * q)) ∧ dis 32 (v418 k (tb h hρ r q)) 400 = win k (tb h hρ r q) + (1280 + (400 + 4 * (q / 32))) ∧ dis 32 (v421 k (tb h hρ r q)) 400 = win k (tb h hρ r q) + (1280 + (400 + 4 * (q % 32))) := by
  have hw := win_r h hρ (q := q) hr
  have h19 : v2 k (tb h hρ r q) = q := th_val h hq
  obtain ⟨e1, e2⟩ := v41s h hρ (r := r) hq
  refine ⟨?_, ?_, ?_⟩
  · rw [v1291, v1274, v50, v1090, v54, h19, a_shl, a_shl, a_add, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]
    rw [show AluOp.apply (.sub 32) [(win k (tb h hρ r q) + 1280 + q * 2 ^ 3 % 2 ^ 32) % 2 ^ 32, q * 2 ^ 2 % 2 ^ 32] = win k (tb h hρ r q) + 1280 + 4 * q from (sb_eq (by omega) (by omega)).trans (by omega)]
    exact (disp (j := 528) (by omega)).trans (by omega)
  · rw [v418, v417, v50, e2, a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    exact (disp (j := 400) (by omega)).trans (by omega)
  · rw [v421, v50, v419, e1, a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    exact (disp (j := 400) (by omega)).trans (by omega)

set_option maxRecDepth 100000 in
/-- **The prefix**: each warp's last thread writes the sum of the warp's bins. -/
theorem pre3p {F L B b : Nat} {Fin After : Mem → (Nat → Tree) → Prop} {rd O : Loc → Prop} (hrd : OwnR (blk h hρ r) rd) (hOw : OwnO k (blk h hρ r) O) {M : Mem} {Ts : Nat → Tree} (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hM : S3 k d h hρ L r M) (hh : ∀ b < 1024, Holds4 M (blk h hρ r) (528 + 4 * b) (tot k d ρ L b)) (hOp : ∀ l, O l → (M l).plain)
    (hT : ∀ q < 1024, Ts q = ((T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next [])
    (next : ∀ M Ts, (∀ l, O l → (M l).plain) → S3 k d h hρ L r M → (∀ w < 32, Holds4 M (blk h hρ r) (400 + 4 * w) (cs3 k d ρ L (32 * w + 32) - cs3 k d ρ L (32 * w))) →
      (∀ q < 1024, Ts q = (T2153 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) (tot k d ρ L q) (ps3 k d ρ L 32 q)).next []) → After M Ts) :
    Pw3 h hρ r rd O (B + 9) b Fin After M Ts := by
  let Te (q : Nat) : Tree := T2153 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) (tot k d ρ L q) (ps3 k d ρ L 32 q)
  let lg (q : Nat) : List Eff := if q % 32 = 31 then [.put (wd (blk h hρ r) (400 + 4 * (q / 32))) (ps3 k d ρ L 32 q)] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q % 32 = 31 ∧ e = .put (wd (blk h hρ r) (400 + 4 * (q / 32))) (ps3 k d ρ L 32 q) := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  have hp32 (δ q : Nat) (hq : q < 1024) : ps3 k d ρ L δ q < 2 ^ 32 := by have := cs3_le (k := k) (d := d) (ρ := ρ) (n := q + 1) hL2.1 (by omega); unfold ps3; omega
  refine Ph.phase (B := B + 9) (R := fun q l => q % 32 = 31 ∧ l ∈ wd (blk h hρ r) (400 + 4 * (q / 32))) (A := fun _ => False) (fun q es T => es = lg q ∧ T = Te q) hOp (fun _ _ h => by cases h) (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hpl hs hO hput htick => ?_
  · rw [hT q hq, T2123_next, (adr3 h hρ hr hq).2.1, (lanes3 h hρ hq).2.2.2.2.2.1]
    refine .inr (.inl ⟨trivial, fun a _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.br' (fun hb => ?_) fun _ => .inl rfl⟩)
    have hb := not_not.1 (ind_eq.1 hb)
    refine .inr (.inl ⟨st_intoR h hρ (o := 400 + 4 * (q / 32)) rfl (by simp; omega) (by simp) (by simp) fun i hi l hl => ⟨hb, ?_⟩, fun _ _ => .inl rfl⟩)
    obtain rfl : i = 0 := by simpa using hi
    exact hl
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    have hv {q : Nat} (hq : q < 32) : (tb h hρ r (32 * w + q)).2.val % 32 = q := by rw [show (tb h hρ r (32 * w + q)).2.val = 32 * w + q from th_val h (hq0 hq)]; omega
    have hl {q : Nat} (hq : q < 32) := lanes3 h hρ (r := r) (hq0 hq)
    have hm {q : Nat} (hq : q < 32) : (32 * w + q) % 32 = q := by omega
    refine .run (n := B + 8) (fun q es T => es = [] ∧ T = sc 3785 1 q (v393 k (tb h hρ r (32 * w + q))) (ps3 k d ρ L 1 (32 * w + q)) fun x1 =>
      sc 3789 2 q (v398 k (tb h hρ r (32 * w + q))) x1 fun x2 => sc 3793 4 q (v403 k (tb h hρ r (32 * w + q))) x2 fun x3 => sc 3797 8 q (v408 k (tb h hρ r (32 * w + q))) x3 fun x4 => sc 3801 16 q (v413 k (tb h hρ r (32 * w + q))) x4 fun x5 =>
      br (v416 k (tb h hρ r (32 * w + q))) (.act (.st (.sp .shared) 4 (dis 32 (v418 k (tb h hρ r (32 * w + q))) 400) [x5]) fun _ => T2153 (t := tb h hρ r (32 * w + q)) F L (st L r) (ln L r) (sg L r) (tot k d ρ L (32 * w + q)) x5)
        (T2153 (t := tb h hρ r (32 * w + q)) F L (st L r) (ln L r) (sg L r) (tot k d ρ L (32 * w + q)) x5)) (fun q hq => ?_) fun es Ts' hP => ?_
    · rw [hT _ (hq0 hq), T2123_next, hv hq]
      have hq1 := hq0 hq
      generalize 32 * w + q = q' at *
      have e1 : ps3 k d ρ L 1 q' = tot k d ρ L q' := by
        unfold ps3; rw [show max (q' + 1 - 1) (32 * (q' / 32)) = q' by omega, cs3_succ]; omega
      refine Lw.ldR h hρ (n := B + 7) (o := 528 + 4 * q') (x := fun _ => tot k d ρ L q') (adr3 h hρ hr hq1).1 (by omega) (by omega) (by omega) (fun i hi => ⟨?_, by have := tot_le (k := k) (d := d) (ρ := ρ) (b := q') hL2.2; omega⟩) (fun i hi l hl => ⟨⟨hrd.wd (by omega) hl, (fun h => by cases h), id, by simp, fun t' ht' _ hr' => ?_⟩, by simp⟩) ?_
      · obtain rfl : i = 0 := by omega
        exact hh q' hq1
      · exact wd_disj (o := 528 + 4 * q' + 4 * i) (o' := 400 + 4 * (t' / 32)) (by omega) l hl hr'.2
      · exact .stop ⟨rfl, by rw [e1]; rfl⟩ rfl
    · have go {δ q : Nat} (hq : q < 32) (hδ : 0 < δ) := ps3_step (k := k) (d := d) (ρ := ρ) (w := w) hL2 hq hw hδ
      refine Ww.scan (n := B + 7) (δ := 1) (x := fun q => ps3 k d ρ L 1 (32 * w + q)) (by decide) (fun q hq => (hP q hq).2) (fun q hq => by have := (hl hq).1; rwa [hm hq] at this) (fun q hq => hp32 _ _ (hq0 hq)) fun T1 h1 => ?_
      refine Ww.scan (n := B + 6) (δ := 2) (x := fun q => ps3 k d ρ L 2 (32 * w + q)) (by decide) (fun q hq => by rw [h1 q hq, go hq (by omega)]) (fun q hq => by have := (hl hq).2.1; rwa [hm hq] at this) (fun q hq => hp32 _ _ (hq0 hq)) fun T2 h2 => ?_
      refine Ww.scan (n := B + 5) (δ := 4) (x := fun q => ps3 k d ρ L 4 (32 * w + q)) (by decide) (fun q hq => by rw [h2 q hq, go hq (by omega)]) (fun q hq => by have := (hl hq).2.2.1; rwa [hm hq] at this) (fun q hq => hp32 _ _ (hq0 hq)) fun T3 h3 => ?_
      refine Ww.scan (n := B + 4) (δ := 8) (x := fun q => ps3 k d ρ L 8 (32 * w + q)) (by decide) (fun q hq => by rw [h3 q hq, go hq (by omega)]) (fun q hq => by have := (hl hq).2.2.2.1; rwa [hm hq] at this) (fun q hq => hp32 _ _ (hq0 hq)) fun T4 h4 => ?_
      refine Ww.scan (n := B + 3) (δ := 16) (x := fun q => ps3 k d ρ L 16 (32 * w + q)) (by decide) (fun q hq => by rw [h4 q hq, go hq (by omega)]) (fun q hq => by have := (hl hq).2.2.2.2.1; rwa [hm hq] at this) (fun q hq => hp32 _ _ (hq0 hq)) fun T5 h5 => ?_
      refine Ww.lanes (P := fun q es T => es = lg q ∧ T = Te q) (n := B + 2) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact rfl
      rw [h5 q hq, go hq (by omega), (hP q hq).1, (hl hq).2.2.2.2.2.1]
      have hq1 := hq0 hq
      generalize 32 * w + q = q' at *
      refine Lw.br' (fun hb => ?_) fun hb => ?_
      · have hb := not_not.1 (ind_eq.1 hb)
        refine Lw.stR h hρ (n := B + 1) (o := 400 + 4 * (q' / 32)) (adr3 h hρ hr hq1).2.1 (by simp; omega) (by simp) (by simp) (.stop ⟨?_, rfl⟩ rfl)
        simp only [lg]; rw [ite_eq_left hb]
        simp [Nat.mod_eq_of_lt (hp32 32 q' hq1)]; exact hp32 32 q' hq1
      · have hb := ind_ne.1 hb
        exact .stop ⟨by simp only [lg]; rw [ite_eq_right hb], rfl⟩ rfl
  · rw [hP.1]; intro e he
    obtain ⟨_, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => hOw.wd (by omega) (by omega) hl⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨h1, rfl⟩ := mem hx; obtain ⟨h2, rfl⟩ := mem hy
      by_cases he : q = q'
      · subst he; exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · refine .inr ⟨⟨3810, fun q hq => by rw [(hP q hq).2]; exact ⟨_, rfl⟩⟩, fun Ts'' hT'' => next M' Ts'' hpl (hM.nextO h hρ hOw hpl hO fun p hp j hj => hs _ fun ⟨q, hq, x, hx, hl⟩ => ?_) (fun w hw j hj => ?_) fun q hq => by rw [hT'' q hq, (hP q hq).2]⟩
    · rw [(hP q hq).1] at hx
      obtain ⟨_, rfl⟩ := mem hx
      obtain ⟨_, _, e⟩ := wd_mem.1 hl; have := sr_inj e; omega
    · have := hput (32 * w + 31) (by omega) (wd (blk h hρ r) (400 + 4 * w)) (ps3 k d ρ L 32 (32 * w + 31)) (by rw [(hP _ (by omega)).1]; simp only [lg]; rw [ite_eq_left (by omega), show (32 * w + 31) / 32 = w by omega]; exact .head _) j (sr (blk h hρ r) (400 + 4 * w + j)) (by simp [wd, hj])
      unfold ps3 at this
      rwa [show max (32 * w + 31 + 1 - 32) (32 * ((32 * w + 31) / 32)) = 32 * w by omega] at this

omit h hρ [Behind] in
set_option maxRecDepth 100000 in
theorem T2153_next {t : Thread k} (F L s n g h' x : Nat) : (T2153 (t := t) F L s n g h' x).next [] = .act (.ld (.sp .shared) 4 1 (dis 32 (v421 k t) 400)) fun a => .act (.coll 3815 (a.getD 0 0 % 2 ^ 32) (reduxF (.add 32) 0)) fun a1 => .act (.coll 3818 (AluOp.apply .selp [a.getD 0 0, 0, v423 k t] % 2 ^ 32) (reduxF (.add 32) 0)) fun a2 =>
    br (AluOp.apply (.or 1) [AluOp.apply (.setp .gt 32 false) [AluOp.apply (.sub 32) [a1.getD 0 0, AluOp.apply (.add 32) [x, a2.getD 0 0]], 2047], AluOp.apply (.setp .lt 32 false) [AluOp.apply (.add 32) [AluOp.apply (.sub 32) [a1.getD 0 0, AluOp.apply (.add 32) [x, a2.getD 0 0]], h'], 2048]])
      (.act (.st (.sp .shared) 4 (win k t + 1536) [0]) fun _ => .act (.st (.sp .shared) 4 (win k t + 1408) [0]) fun _ => .act (.st (.sp .shared) 4 (win k t + 1664) [v2 k t, AluOp.apply (.sub 32) [a1.getD 0 0, AluOp.apply (.add 32) [x, a2.getD 0 0]], h', 0]) fun _ => T2172 (t := t) F L s n g) (T2172 (t := t) F L s n g) := by
  unfold T2153; rfl

/-- The words that the finder of the bin at the margin writes. -/
noncomputable def lgF (k : KLaunch) (d : KDecoded) (ρ c L b : Nat) : List Eff := [.put (wd c 256) 0, .put (wd c 128) 0, .put (wd c 384) b, .put (wd c 388) (L - cs3 k d ρ L (b + 1)), .put (wd c 392) (tot k d ρ L b), .put (wd c 396) 0]

/-- The memory when the bin is known. -/
structure Fd3 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (L r b : Nat) (M : Mem) : Prop extends S3 k d h hρ L r M where
  above : Holds4 M (blk h hρ r) 128 0
  equal : Holds4 M (blk h hρ r) 256 0
  w0 : Holds4 M (blk h hρ r) 384 b
  w1 : Holds4 M (blk h hρ r) 388 (L - cs3 k d ρ L (b + 1))
  w2 : Holds4 M (blk h hρ r) 392 (tot k d ρ L b)
  w3 : Holds4 M (blk h hρ r) 396 0

theorem fnd3p {F L B b b0 : Nat} {Fin After : Mem → (Nat → Tree) → Prop} {rd O : Loc → Prop} (hrd : OwnR (blk h hρ r) rd) (hOw : OwnO k (blk h hρ r) O) {M : Mem} {Ts : Nat → Tree} (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hb0 : b0 < 1024) (hbin : IsBin3 k d ρ L b0) (hM : S3 k d h hρ L r M) (hw : ∀ w < 32, Holds4 M (blk h hρ r) (400 + 4 * w) (cs3 k d ρ L (32 * w + 32) - cs3 k d ρ L (32 * w))) (hOp : ∀ l, O l → (M l).plain)
    (hT : ∀ q < 1024, Ts q = (T2153 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) (tot k d ρ L q) (ps3 k d ρ L 32 q)).next [])
    (next : ∀ M Ts, (∀ l, O l → (M l).plain) → Fd3 k d h hρ L r b0 M → (∀ q < 1024, Ts q = (T2172 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []) → After M Ts) :
    Pw3 h hρ r rd O (B + 9) b Fin After M Ts := by
  let Te (q : Nat) : Tree := T2172 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)
  let lg (q : Nat) : List Eff := if q = b0 then lgF k d ρ (blk h hρ r) L b0 else []
  let vF (o : Nat) : Nat := if o = 384 then b0 else if o = 388 then L - cs3 k d ρ L (b0 + 1) else if o = 392 then tot k d ρ L b0 else 0
  have mem' {e : Eff} (he : e ∈ lgF k d ρ (blk h hρ r) L b0) : ∃ o, (o = 256 ∨ o = 128 ∨ o = 384 ∨ o = 388 ∨ o = 392 ∨ o = 396) ∧ e = .put (wd (blk h hρ r) o) (vF o) := by
    simp only [lgF, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨256, by simp, by simp [vF]⟩, ⟨128, by simp, by simp [vF]⟩, ⟨384, by simp, by simp [vF]⟩, ⟨388, by simp, by simp [vF]⟩, ⟨392, by simp, by simp [vF]⟩, ⟨396, by simp, by simp [vF]⟩]
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q = b0 ∧ e ∈ lgF k d ρ (blk h hρ r) L b0 := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, he⟩
    · cases he
  let W (w : Nat) : Nat := cs3 k d ρ L (32 * w + 32) - cs3 k d ρ L (32 * w)
  have hW (w : Nat) (hw : w < 32) : W w ≤ L := by have := cs3_le (k := k) (d := d) (ρ := ρ) (n := 32 * w + 32) hL2.1 (by omega); simp only [W]; omega
  have hsm (w : Nat) (hw : w ≤ 32) : ((List.range 32).map fun i => if i < w then W i else 0).sum = cs3 k d ρ L (32 * w) := by
    have := sum_warps (fun i => cs3 k d ρ L (32 * i)) (fun i => cs3_mono (by omega)) (by simp [cs3_zero]) w 32
    rw [show min 32 w = w by omega] at this
    exact this
  refine Ph.phase (B := B + 9) (R := fun _ l => ∃ o, (o = 256 ∨ o = 128 ∨ o = 384 ∨ o = 388 ∨ o = 392 ∨ o = 396) ∧ l ∈ wd (blk h hρ r) o) (A := fun _ => False) (fun q es T => es = lg q ∧ T = Te q) hOp (fun _ _ h => by cases h) (fun _ h => h.elim) (fun q hq => ?_) (fun w hw' => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hpl hs hO hput htick => ?_
  · rw [hT q hq, T2153_next]
    refine .inr (.inl ⟨trivial, fun a _ => .inr (.inl ⟨trivial, fun a1 _ => .inr (.inl ⟨trivial, fun a2 _ => Free.br' (fun _ => ?_) fun _ => .inl rfl⟩)⟩)⟩)
    refine .inr (.inl ⟨st_intoR h hρ (o := 256) rfl (by simp) (by simp) (by simp) fun i hi l hl => ⟨256, by simp, ?_⟩, fun _ _ => .inr (.inl ⟨st_intoR h hρ (o := 128) rfl (by simp) (by simp) (by simp) fun i hi l hl => ⟨128, by simp, ?_⟩, fun _ _ => .inr (.inl ⟨st_intoR h hρ (o := 384) rfl (by simp) (by simp) (by simp) fun i hi l hl => ⟨384 + 4 * i, ?_, hl⟩, fun _ _ => .inl rfl⟩)⟩)⟩)
    · obtain rfl : i = 0 := by simpa using hi
      exact hl
    · obtain rfl : i = 0 := by simpa using hi
      exact hl
    · have : i < 4 := hi
      omega
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    let V (q : Nat) : Nat := if q % 32 < w then W (q % 32) else 0
    let K2 (q a1 : Nat) (a : List Nat) : Tree := br (AluOp.apply (.or 1) [AluOp.apply (.setp .gt 32 false) [AluOp.apply (.sub 32) [a1, AluOp.apply (.add 32) [ps3 k d ρ L 32 q, a.getD 0 0]], 2047], AluOp.apply (.setp .lt 32 false) [AluOp.apply (.add 32) [AluOp.apply (.sub 32) [a1, AluOp.apply (.add 32) [ps3 k d ρ L 32 q, a.getD 0 0]], tot k d ρ L q], 2048]])
      (.act (.st (.sp .shared) 4 (win k (tb h hρ r q) + 1536) [0]) fun _ => .act (.st (.sp .shared) 4 (win k (tb h hρ r q) + 1408) [0]) fun _ => .act (.st (.sp .shared) 4 (win k (tb h hρ r q) + 1664) [v2 k (tb h hρ r q), AluOp.apply (.sub 32) [a1, AluOp.apply (.add 32) [ps3 k d ρ L 32 q, a.getD 0 0]], tot k d ρ L q, 0]) fun _ => Te q) (Te q)
    let K1 (q : Nat) (a : List Nat) : Tree := .act (.coll 3818 (V q) (reduxF (.add 32) 0)) (K2 q (a.getD 0 0))
    refine .run (n := B + 8) (fun q es T => es = [] ∧ T = .act (.coll 3815 (W ((32 * w + q) % 32)) (reduxF (.add 32) 0)) (K1 (32 * w + q))) (fun q hq => ?_) fun es Ts' hP => ?_
    · rw [hT _ (hq0 hq), T2153_next]
      have hq1 := hq0 hq
      have hqw : (32 * w + q) / 32 = w := by omega
      generalize 32 * w + q = q' at *
      have hlt := hW (q' % 32) (by omega)
      refine Lw.ldR h hρ (n := B + 7) (o := 400 + 4 * (q' % 32)) (x := fun _ => W (q' % 32)) (adr3 h hρ hr hq1).2.2 (by omega) (by omega) (by omega) (fun i hi => ⟨?_, by omega⟩) (fun i hi l hl => ⟨⟨hrd.wd (by omega) hl, (fun h => by cases h), id, by simp, fun t' ht' _ ⟨o, ho, hr'⟩ => ?_⟩, by simp⟩) ?_
      · obtain rfl : i = 0 := by omega
        exact hw (q' % 32) (by omega)
      · exact wd_disj (o := 400 + 4 * (q' % 32) + 4 * i) (o' := o) (by omega) l hl hr'
      · refine .stop ⟨rfl, ?_⟩ rfl
        have e1 : AluOp.apply .selp [W (q' % 32), 0, v423 k (tb h hρ r q')] % 2 ^ 32 = V q' := by
          rw [(lanes3 h hρ hq1).2.2.2.2.2.2, a_sel_ind, hqw]
          exact Nat.mod_eq_of_lt (by split <;> omega)
        simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.mod_eq_of_lt (show W (q' % 32) < 2 ^ 32 by omega), e1]
        rfl
    · refine .coll (n := B + 7) (s := 3815) (arg := fun t => W (t % 32)) (f := fun _ => reduxF (.add 32) 0) (K := K1) (x := fun _ => L) (fun q hq => (hP q hq).2) (fun q hq => ?_) fun T1 h1 => ?_
      · rw [redux_add]
        have e : ((List.range 32).map fun q => W ((32 * w + q) % 32)) = (List.range 32).map fun i => if i < 32 then W i else 0 := List.map_congr_left fun i hi => by have := List.mem_range.1 hi; rw [ite_eq_left this, show (32 * w + i) % 32 = i by omega]
        rw [e, hsm 32 (by omega), show 32 * 32 = 1024 from rfl, cs3_all hL2.1, Nat.mod_eq_of_lt (by omega)]
      refine .coll (n := B + 6) (s := 3818) (arg := V) (f := fun _ => reduxF (.add 32) 0) (K := fun q => K2 q L) (x := fun _ => cs3 k d ρ L (32 * w)) (fun q hq => by rw [h1 q hq]; rfl) (fun q hq => ?_) fun T2 h2 => ?_
      · rw [redux_add]
        have e : ((List.range 32).map fun q => V (32 * w + q)) = (List.range 32).map fun i => if i < w then W i else 0 := List.map_congr_left fun i hi => by have := List.mem_range.1 hi; simp only [V]; rw [show (32 * w + i) % 32 = i by omega]
        have hlt := cs3_le (k := k) (d := d) (ρ := ρ) (n := 32 * w) hL2.1 (by omega)
        rw [e, hsm w (by omega), Nat.mod_eq_of_lt (by omega)]
      refine Ww.lanes (P := fun q es T => es = lg q ∧ T = Te q) (n := B + 5) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact rfl
      rw [h2 q hq, (hP q hq).1]
      have hq1 := hq0 hq
      have hqw : (32 * w + q) / 32 = w := by omega
      generalize 32 * w + q = q' at *
      have c1 := cs3_le (k := k) (d := d) (ρ := ρ) (n := q' + 1) hL2.1 (by omega)
      have c2 := cs3_mono (k := k) (d := d) (ρ := ρ) (L := L) (show 32 * w ≤ q' + 1 by omega)
      have c3 : cs3 k d ρ L (q' + 1) = cs3 k d ρ L q' + tot k d ρ L q' := cs3_succ
      have e1 : AluOp.apply (.add 32) [ps3 k d ρ L 32 q', cs3 k d ρ L (32 * w)] = cs3 k d ρ L (q' + 1) := by
        rw [a_add]; unfold ps3; rw [show max (q' + 1 - 32) (32 * (q' / 32)) = 32 * w by omega]; omega
      have e2 : AluOp.apply (.sub 32) [L, cs3 k d ρ L (q' + 1)] = L - cs3 k d ρ L (q' + 1) := sb_eq c1 (by omega)
      have e3 : AluOp.apply (.add 32) [L - cs3 k d ρ L (q' + 1), tot k d ρ L q'] = L - cs3 k d ρ L q' := by rw [a_add]; omega
      have e4 : v2 k (tb h hρ r q') = q' := th_val h hq1
      simp only [K2, List.getD_cons_zero, e1, e2, e3, e4]
      rw [a_gtu, a_ltu, ind_or]
      refine Lw.br' (fun hb => ?_) fun hb => ?_
      · have hb := ind_eq.1 hb
        have hq' : q' = b0 := bin3_unique (k := k) (d := d) (ρ := ρ) (L := L) (by unfold IsBin3; omega) hbin
        subst hq'
        refine Lw.stR h hρ (n := B + 4) (o := 256) rfl (by simp) (by simp) (by simp) (Lw.stR h hρ (n := B + 3) (o := 128) rfl (by simp) (by simp) (by simp) (Lw.stR h hρ (n := B + 2) (o := 384) rfl (by simp) (by simp) (by simp) (.stop ⟨?_, rfl⟩ rfl)))
        simp only [lg, ite_true]
        have t1 := tot_le (k := k) (d := d) (ρ := ρ) (b := q') hL2.2
        simp [lgF, show List.range 4 = [0, 1, 2, 3] from rfl]
        omega
      · have hb := ind_ne.1 hb
        have hq' : q' ≠ b0 := fun e => by subst e; unfold IsBin3 at hbin; omega
        exact .stop ⟨by simp only [lg]; rw [ite_eq_right hq'], rfl⟩ rfl
  · rw [hP.1]; intro e he
    obtain ⟨o, ho, rfl⟩ := mem' (mem he).2; exact ⟨wd_nodup, fun l hl => hOw.wd (by omega) (by omega) hl⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨o, h1, rfl⟩ := mem' (mem hx).2; obtain ⟨o', h2, rfl⟩ := mem' (mem hy).2
      by_cases he : o = o'
      · subst he; exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · have get {o v : Nat} (hm : .put (wd (blk h hρ r) o) v ∈ lgF k d ρ (blk h hρ r) L b0) : Holds4 M' (blk h hρ r) o v := fun j hj => hput b0 hb0 (wd (blk h hρ r) o) v (by rw [(hP b0 hb0).1]; simp only [lg, ite_true]; exact hm) j (sr (blk h hρ r) (o + j)) (by simp [wd, hj])
    refine .inr ⟨⟨3829, fun q hq => by rw [(hP q hq).2]; exact ⟨_, rfl⟩⟩, fun Ts'' hT'' => next M' Ts'' hpl ⟨hM.nextO h hρ hOw hpl hO fun p hp j hj => hs _ fun ⟨q, hq, x, hx, hl⟩ => ?_, get (by simp [lgF]), get (by simp [lgF]), get (by simp [lgF]), get (by simp [lgF]), get (by simp [lgF]), get (by simp [lgF])⟩ fun q hq => by rw [hT'' q hq, (hP q hq).2]⟩
    rw [(hP q hq).1] at hx
    obtain ⟨o, ho, rfl⟩ := mem' (mem hx).2
    obtain ⟨_, _, e⟩ := wd_mem.1 hl; have := sr_inj e; omega
end
end Lachesis.TopK

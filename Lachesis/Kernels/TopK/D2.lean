import Kernels.TopK.D1

/-! # The cluster's sums -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- How many scores of block `R` fall in bin `b`; and how many of the row. -/
noncomputable def hb (k : KLaunch) (d : KDecoded) (ρ L R b : Nat) : Nat := num (ln L R) fun p => kb k d ρ L R p = b
noncomputable def tot (k : KLaunch) (d : KDecoded) (ρ L b : Nat) : Nat := ((List.range 8).map fun R => hb k d ρ L R b).sum
theorem hb_le (k : KLaunch) (d : KDecoded) {ρ L R b : Nat} (hL : L ≤ 2 ^ 19) : hb k d ρ L R b ≤ 65536 := (num_le _ _).trans (ln_le hL)
omit [Behind] in
theorem range8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
theorem tot_eq {ρ L b : Nat} : tot k d ρ L b = hb k d ρ L 0 b + hb k d ρ L 1 b + hb k d ρ L 2 b + hb k d ρ L 3 b + hb k d ρ L 4 b + hb k d ρ L 5 b + hb k d ρ L 6 b + hb k d ρ L 7 b := by
  unfold tot; simp [range8]; omega
theorem tot_le {ρ L b : Nat} (hL : L ≤ 2 ^ 19) : tot k d ρ L b ≤ 2 ^ 19 := by
  rw [tot_eq]
  have := fun R => hb_le k d (ρ := ρ) (R := R) (b := b) hL
  have := this 0; have := ‹∀ R, _› 1; have := ‹∀ R, _› 2; have := ‹∀ R, _› 3; have := ‹∀ R, _› 4; have := ‹∀ R, _› 5; have := ‹∀ R, _› 6; have := ‹∀ R, _› 7
  omega

omit [Behind] in
theorem xor_eight : ∀ q < 32, ∀ δ ∈ [4, 2, 1], (q ^^^ δ) < 32 ∧ (q ^^^ δ) / 8 = q / 8 ∧ (q ^^^ δ) % 8 = (q % 8) ^^^ δ := by decide +kernel

omit [Behind] in
/-- The exchange over four, two and one lanes adds up all eight. -/
theorem bfly_sum {f : Nat → Nat} {q : Nat} (hq : q < 8) :
    ((f q + f (q ^^^ 4)) + (f (q ^^^ 2) + f ((q ^^^ 2) ^^^ 4))) + ((f (q ^^^ 1) + f ((q ^^^ 1) ^^^ 4)) + (f ((q ^^^ 1) ^^^ 2) + f (((q ^^^ 1) ^^^ 2) ^^^ 4))) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  interval_cases q <;> simp <;> omega

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

omit [Behind] in
theorem blk_inj {r r' : Nat} (hr : r < 8) (hr' : r' < 8) (e : ((blk h hρ r : Fin _) : Nat) = blk h hρ r') : r = r' := by
  have h1 := blk_rk h hρ hr; have h2 := blk_rk h hρ hr'
  rw [e] at h1; omega
omit [Behind] in
/-- Words of two blocks, or two words of one. -/
theorem wd_apart {R R' o o' : Nat} (hR : R < 8) (hR' : R' < 8) (hne : R ≠ R' ∨ o + 4 ≤ o' ∨ o' + 4 ≤ o) : Disj (wd (blk h hρ R) o) (wd (blk h hρ R') o') := fun l h1 h2 => by
  obtain ⟨j, hj, rfl⟩ := wd_mem.1 h1; obtain ⟨j', hj', e⟩ := wd_mem.1 h2
  simp only [sr, Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq] at e
  have := blk_inj h hρ hR hR' e.2.1.1; omega

/-- What the threads of block `r` add up: the bins `128 r` to `128 r + 127`, in every block. -/
def Xs2 (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r : Nat) (l : Loc) : Prop := ∃ R < 8, ∃ b < 128, l ∈ wd (blk h hρ R) (528 + 4 * (128 * r + b))

/-- The cluster's memory before and after the sum. -/
structure Grp (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (L : Nat) (M : Mem) : Prop where
  given : ∀ l, Given k l → M l = mem0 k d l
  plain : ∀ R < 8, ∀ l, Shr (blk h hρ R) l → (∀ o < 32, l ≠ sr (blk h hρ R) o) → (M l).plain
  score : ∀ R < 8, ∀ p < 8 * ((ln L R + 7) / 8), ∀ j < 2, M (sr (blk h hρ R) (17024 + 2 * p + j)) = .num (val k d ρ L (st L R + p) / 256 ^ j % 256)
  mine : ∀ l, Mine k ρ l → (M l).plain

/-- One block's part of the sum. -/
theorem sum_blk {F L r B : Nat} {M : Mem} {Ts : Nat → Tree} {rd : Loc → Prop} {D : Loc → Prop} (hr : r < 8) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hM : Grp k d h hρ L M) (hh : ∀ R < 8, ∀ b < 1024, Holds4 M (blk h hρ R) (528 + 4 * b) (hb k d ρ L R b))
    (hrd : ∀ l, Xs2 k d h hρ r l → rd l)
    (hT : ∀ q < 1024, Ts q = ((T2083 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)).next []).next []) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd (Xs2 k d h hρ r) D false (B + 8) (fun M' Ts' => (∀ R < 8, ∀ b < 128, Holds4 M' (blk h hρ R) (528 + 4 * (128 * r + b)) (tot k d ρ L (128 * r + b))) ∧ ∀ q < 1024, Ts' q = T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)) 1 0 M Ts := by
  let W (q : Nat) : Fp := wd (blk h hρ (q % 8)) (528 + 4 * (128 * r + q / 8))
  have hWX {q : Nat} (hq : q < 1024) {l : Loc} (hl : l ∈ W q) : Xs2 k d h hρ r l := ⟨q % 8, by omega, q / 8, by omega, hl⟩
  have hWd {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) (hne : q ≠ q') : Disj (W q) (W q') := wd_apart h hρ (by omega) (by omega) (by omega)
  let Te (q : Nat) : Tree := T2123 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)
  have hw {q : Nat} : win k (tb h hρ r q) = r * 2 ^ 24 := win_r h hρ hr
  have hadr {q : Nat} (hq : q < 1024) : (eb h hρ r q).mapa (v1615 k (tb h hρ r q)) (v1613 k (tb h hρ r q)) = some (q % 8 * 2 ^ 24 + (1280 + (528 + 4 * (128 * r + q / 8)))) := by
    obtain ⟨e1, e2⟩ := s1615 h hρ hr hq
    rw [e1, e2, h.mapa, hw]
    have g1 : (r * 2 ^ 24 + (1280 + (528 + 4 * (128 * r + q / 8)))) / W24 = r := by change _ / 2 ^ 24 = _; omega
    have g2 : (r * 2 ^ 24 + (1280 + (528 + 4 * (128 * r + q / 8)))) % W24 = 1280 + (528 + 4 * (128 * r + q / 8)) := by change _ % 2 ^ 24 = _; omega
    rw [g1, g2, ite_eq_left ⟨hr, by omega⟩]
  have hTe {q : Nat} : (Te q).rests := by obtain ⟨K, _, e, _⟩ := T2123_arr (t := tb h hρ r q) (F := F) (L := L) (s := st L r) (n := ln L r) (g := sg L r); simp only [Te]; rw [e]; exact rfl
  have hTe' {q : Nat} : (Te q).halts := by obtain ⟨K, _, e, _⟩ := T2123_arr (t := tb h hρ r q) (F := F) (L := L) (s := st L r) (n := ln L r) (g := sg L r); simp only [Te]; rw [e]; exact rfl
  have hWS {q : Nat} (hq : q < 1024) : (Act.st .cluster 4 (q % 8 * 2 ^ 24 + (1280 + (528 + 4 * (128 * r + q / 8)))) [0]).into (eb h hρ r q) (fun l => l ∈ W q) := fun fps he fp hf l hl => by
    rw [show ([0] : List Nat).length = 1 from rfl, elems_cl h hρ (by omega) (by omega) (by omega)] at he
    cases he; rw [List.mem_singleton.1 hf] at hl; exact hl
  refine Cta.phase (B := B + 8) (R := fun q l => l ∈ W q) (A := fun _ => False) (fun q es T => es = [.put (W q) (tot k d ρ L (128 * r + q / 8))] ∧ T = Te q) (fun l ⟨R, hR, b, hb', hl⟩ => ?_) (fun _ _ h => by cases h) (fun _ h => h.elim) (fun q hq => ?_) (fun w hw' => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hpl hs hO hput htick => ?_
  · obtain ⟨j, hj, rfl⟩ := wd_mem.1 hl
    rw [hh R hR (128 * r + b) (by omega) j hj]; trivial
  · rw [hT q hq, T2083_next]
    refine Free.told (hadr hq) (by omega) ?_
    rw [dis0 (by omega)]
    refine .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨hWS hq, fun _ _ => ?_⟩)⟩)⟩)⟩)⟩)
    obtain ⟨K, _, e, _⟩ := T2123_arr (t := tb h hρ r q) (F := F) (L := L) (s := st L r) (n := ln L r) (g := sg L r); rw [e]; exact .inl rfl
  · let x0 (q : Nat) : Nat := hb k d ρ L (q % 8) (128 * r + (32 * w + q) / 8)
    let x1 (q : Nat) : Nat := x0 q + x0 (q ^^^ 4)
    let x2 (q : Nat) : Nat := x1 q + x1 (q ^^^ 2)
    have b0 (q : Nat) : x0 q ≤ 65536 := hb_le k d hL2.2
    have b1 (q : Nat) : x1 q ≤ 131072 := by have := b0 q; have := b0 (q ^^^ 4); simp only [x1]; omega
    have b2 (q : Nat) : x2 q ≤ 262144 := by have := b1 q; have := b1 (q ^^^ 2); simp only [x2]; omega
    have hsum {q : Nat} (hq : q < 32) : x2 q + x2 (q ^^^ 1) = tot k d ρ L (128 * r + (32 * w + q) / 8) := by
      rw [tot_eq, ← bfly_sum (f := fun R => hb k d ρ L R (128 * r + (32 * w + q) / 8)) (q := q % 8) (by omega)]
      obtain ⟨p1, p2, p3⟩ := xor_eight q hq 1 (by simp)
      obtain ⟨q1, q2, q3⟩ := xor_eight q hq 2 (by simp)
      obtain ⟨r1, r2, r3⟩ := xor_eight q hq 4 (by simp)
      obtain ⟨_, q5, q6⟩ := xor_eight _ q1 4 (by simp)
      obtain ⟨p4, p5, p6⟩ := xor_eight _ p1 2 (by simp)
      obtain ⟨_, p8, p9⟩ := xor_eight _ p1 4 (by simp)
      obtain ⟨_, p11, p12⟩ := xor_eight _ p4 4 (by simp)
      simp only [x2, x1, x0, p3, q3, r3, q6, p6, p9, p12]
      rw [show (32 * w + (q ^^^ 4)) / 8 = (32 * w + q) / 8 by omega, show (32 * w + (q ^^^ 2)) / 8 = (32 * w + q) / 8 by omega, show (32 * w + (q ^^^ 1)) / 8 = (32 * w + q) / 8 by omega, show (32 * w + ((q ^^^ 2) ^^^ 4)) / 8 = (32 * w + q) / 8 by omega, show (32 * w + ((q ^^^ 1) ^^^ 2)) / 8 = (32 * w + q) / 8 by omega, show (32 * w + ((q ^^^ 1) ^^^ 4)) / 8 = (32 * w + q) / 8 by omega, show (32 * w + (((q ^^^ 1) ^^^ 2) ^^^ 4)) / 8 = (32 * w + q) / 8 by omega]
    let ad' (q : Nat) : Nat := dis 32 ((32 * w + q) % 8 * 2 ^ 24 + (1280 + (528 + 4 * (128 * r + (32 * w + q) / 8)))) 0
    let K3 (q x : Nat) : Tree := .act (.st .cluster 4 (ad' q) [x]) fun _ => Te (32 * w + q)
    let K2 (q x : Nat) : Tree := bf 3777 1 q x (K3 q)
    let K1 (q x : Nat) : Tree := bf 3775 2 q x (K2 q)
    refine .run (n := B + 7) (fun q es T => es = [] ∧ T = bf 3773 4 q (x0 q) (K1 q)) (fun q hq => ?_) fun es' Ts' hP => ?_
    · have hq1 : 32 * w + q < 1024 := by omega
      rw [hT _ hq1, T2083_next]
      refine Lw.told (n := B + 5) (hadr hq1) (by omega) (.ld (n := B + 4) (fps := [W (32 * w + q)]) (vs := [x0 q]) ?_ ?_ (fun fp hf l hl => ⟨⟨?_, (fun h => by cases h), id, by simp, fun t' ht' hne hl' => hWd ht' hq1 hne l hl' (List.mem_singleton.1 hf ▸ hl)⟩, by simp⟩) ?_)
      · rw [dis0 (by omega)]; exact elems_cl h hρ (by omega) (by omega) (by omega)
      · have := (hh ((32 * w + q) % 8) (by omega) (128 * r + (32 * w + q) / 8) (by omega)).word (by have := hb_le k d (ρ := ρ) (R := (32 * w + q) % 8) (b := 128 * r + (32 * w + q) / 8) hL2.2; omega) (ps := polled [])
        simp only [List.mapM_cons, List.mapM_nil, W, this]
        simp only [x0, show (32 * w + q) % 8 = q % 8 by omega]; rfl
      · rw [List.mem_singleton.1 hf] at hl; exact hrd l (hWX hq1 hl)
      · refine .stop ⟨rfl, ?_⟩ rfl
        have hv : (tb h hρ r (32 * w + q)).2.val % 32 = q := by rw [show (tb h hρ r (32 * w + q)).2.val = 32 * w + q from th_val h hq1]; omega
        simp only [hv, List.getD_cons_zero]; rfl
    · refine Ww.bfly (n := B + 6) (δ := 4) (x := x0) (K := K1) (by simp) (fun q hq => (hP q hq).2) (fun q _ => by have := b1 q; simp only [x1] at this; omega) fun T1 h1 => ?_
      refine Ww.bfly (n := B + 5) (δ := 2) (x := x1) (K := K2) (by simp) h1 (fun q _ => by have := b2 q; simp only [x2] at this; omega) fun T2 h2 => ?_
      refine Ww.bfly (n := B + 4) (δ := 1) (x := x2) (K := K3) (by simp) h2 (fun q _ => by have := b2 q; have := b2 (q ^^^ 1); omega) fun T3 h3 => ?_
      refine Ww.lanes (P := fun q es T => es = [.put (W q) (tot k d ρ L (128 * r + q / 8))] ∧ T = Te q) (n := B + 3) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact hTe'
      have hq1 : 32 * w + q < 1024 := by omega
      rw [h3 q hq, hsum hq, (hP q hq).1]
      refine .st (n := B + 2) (fps := [W (32 * w + q)]) ?_ (List.pairwise_singleton _ _) (.stop ⟨?_, rfl⟩ hTe)
      · simp only [ad']; rw [dis0 (by omega)]; exact elems_cl h hρ (by omega) (by omega) (by omega)
      · have := tot_le (k := k) (d := d) (ρ := ρ) (b := 128 * r + (32 * w + q) / 8) hL2.2
        simp [Nat.mod_eq_of_lt (show tot k d ρ L (128 * r + (32 * w + q) / 8) < 4294967296 by omega)]
  · rw [hP.1]; intro e he; rw [List.mem_singleton.1 he]; exact ⟨wd_nodup, fun l hl => hWX hq hl⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy]
      by_cases he : q = q'
      · subst he; exact .inr ⟨rfl, rfl⟩
      · exact .inl (hWd hq hq' he)
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · refine .inl ⟨.inr ⟨3780, fun q hq => by rw [(hP q hq).2]; exact T2123_arr⟩, fun R hR b hb' j hj => ?_, fun q hq => (hP q hq).2⟩
    have := hput (8 * b + R) (by omega) (W (8 * b + R)) _ (by rw [(hP _ (by omega)).1]; exact .head _) j (sr (blk h hρ R) (528 + 4 * (128 * r + b) + j)) (by simp only [W, show (8 * b + R) % 8 = R by omega, show (8 * b + R) / 8 = b by omega]; simp [wd, hj])
    rwa [show (8 * b + R) / 8 = b by omega] at this
end
end Lachesis.TopK
#print axioms Lachesis.TopK.sum_blk

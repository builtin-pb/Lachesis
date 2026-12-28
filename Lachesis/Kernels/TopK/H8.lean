import Kernels.TopK.H5

/-! # The cluster's sum of a table of 2,048 words, through one another's memory -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}
variable [Behind]

/-- `T` goes on as `T'`, or does so once it is told where its place in another block lies. -/
def Mp (e : Env Reg Loc) (T T' : Tree) : Prop := T = T' ∨ ∃ a r K m, T = told a r K ∧ e.mapa a r = some m ∧ m < 2 ^ 27 ∧ K m = T'
omit [Behind] in
theorem Mp.free {e : Env Reg Loc} {M1 : Mem} {I1 R A : Loc → Prop} {x : Fp} {B r : Nat} {T T' : Tree} (h : Mp e T T') (hT : Free e M1 I1 R A x B r T') : Free e M1 I1 R A x B r T := by
  rcases h with rfl | ⟨a, r', K, y, rfl, h1, h2, rfl⟩
  · exact hT
  · exact Free.told h1 h2 hT
omit [Behind] in
theorem Mp.run {e : Nat → Env Reg Loc} {M : Mem} {rd : Nat → Loc → Prop} {q n : Nat} {Q : List Eff → Tree → Prop} {es : List Eff} {T T' : Tree} (h : Mp (e q) T T') (hT : Lw e M rd q Q n es T') : Lw e M rd q Q (n + 2) es T := by
  rcases h with rfl | ⟨a, r', K, y, rfl, h1, h2, rfl⟩
  · exact hT.mono (by omega)
  · exact Lw.told h1 h2 hT

/-- A word added up over eight lanes, in three exchanges from line `s` on, and stored where it was. -/
def sm1 (s ad q : Nat) (K : Tree) : Tree := .act (.ld .cluster 4 1 ad) fun a => bf s 4 q (a.getD 0 0) fun x => bf (s + 2) 2 q x fun x => bf (s + 4) 1 q x fun x => .act (.st .cluster 4 ad [x]) fun _ => K

omit [Behind] in
theorem sum_eight {f : Nat → Nat} {q : Nat} {x0 x1 x2 : Nat → Nat} (hq : q < 32) (h0 : ∀ q' < 32, q' / 8 = q / 8 → x0 q' = f (q' % 8)) (h1 : ∀ q, x1 q = x0 q + x0 (q ^^^ 4)) (h2 : ∀ q, x2 q = x1 q + x1 (q ^^^ 2)) :
    x2 q + x2 (q ^^^ 1) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [← bfly_sum (f := f) (q := q % 8) (by omega)]
  obtain ⟨p1, p2, p3⟩ := xor_eight q hq 1 (by simp)
  obtain ⟨q1, q2, q3⟩ := xor_eight q hq 2 (by simp)
  obtain ⟨r1, r2, r3⟩ := xor_eight q hq 4 (by simp)
  obtain ⟨q4, q5, q6⟩ := xor_eight _ q1 4 (by simp)
  obtain ⟨p4, p5, p6⟩ := xor_eight _ p1 2 (by simp)
  obtain ⟨p7, p8, p9⟩ := xor_eight _ p1 4 (by simp)
  obtain ⟨p10, p11, p12⟩ := xor_eight _ p4 4 (by simp)
  rw [h2, h2, h1, h1, h1, h1, h0 q hq rfl, h0 _ r1 (by omega), h0 _ q1 (by omega), h0 _ q4 (by omega), h0 _ p1 (by omega), h0 _ p7 (by omega), h0 _ p4 (by omega), h0 _ p10 (by omega)]
  simp only [p3, q3, r3, q6, p6, p9, p12]

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r : Nat}
include h hρ

/-- What the threads of block `r` add up of the tables from `o` on: 256 words, in every block. -/
def XsT (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (o r : Nat) (l : Loc) : Prop := ∃ R < 8, ∃ b < 256, l ∈ wd (blk h hρ R) (o + 4 * (256 * r + b))
/-- The sum over the blocks. -/
def sm8 (f : Nat → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

theorem sum2 {o s1 s2 B : Nat} {H : Nat → Nat → Nat} {M : Mem} {Ts U End : Nat → Tree} {rd D : Loc → Prop} (hr : r < 8) (ho : o + 8192 ≤ 156416) (h4 : o % 4 = 0) (hb : ∀ R b, H R b ≤ 65536) (hH : ∀ R < 8, ∀ b < 2048, Holds4 M (blk h hρ R) (o + 4 * b) (H R b))
    (hrd : ∀ l, XsT k d h hρ o r l → rd l) (hE : ∃ s, ∀ q < 1024, ∃ K K', End q = .act (.arr s) K ∧ K [] = .act (.await (s + 1)) K')
    (hT : ∀ q < 1024, Mp (eb h hρ r q) (Ts q) (sm1 s1 (q % 8 * 2 ^ 24 + (1280 + (o + 4 * (256 * r + q / 8)))) (q % 32) (U q)))
    (hU : ∀ q < 1024, Mp (eb h hρ r q) (U q) (sm1 s2 (q % 8 * 2 ^ 24 + (1280 + (o + 4 * (256 * r + 128 + q / 8)))) (q % 32) (End q))) :
    Cta (eb h hρ r) (mem0 k d) (Given k) rd (XsT k d h hρ o r) D false (B + 14) (fun M' Ts' => (∀ R < 8, ∀ b < 256, Holds4 M' (blk h hρ R) (o + 4 * (256 * r + b)) (sm8 fun R => H R (256 * r + b))) ∧ ∀ q < 1024, Ts' q = End q) 1 0 M Ts := by
  obtain ⟨se, hE⟩ := hE
  let V (b : Nat) : Nat := sm8 fun R => H R (256 * r + b)
  have hV (b : Nat) : V b ≤ 524288 := by simp only [V, sm8]; have := fun R => hb R (256 * r + b); have := this 0; have := hb 1 (256 * r + b); have := hb 2 (256 * r + b); have := hb 3 (256 * r + b); have := hb 4 (256 * r + b); have := hb 5 (256 * r + b); have := hb 6 (256 * r + b); have := hb 7 (256 * r + b); omega
  let W (q i : Nat) : Fp := wd (blk h hρ (q % 8)) (o + 4 * (256 * r + (128 * i + q / 8)))
  let ad (q i : Nat) : Nat := q % 8 * 2 ^ 24 + (1280 + (o + 4 * (256 * r + (128 * i + q / 8))))
  have had0 (q : Nat) : ad q 0 = q % 8 * 2 ^ 24 + (1280 + (o + 4 * (256 * r + q / 8))) := by simp only [ad]; omega
  have had1 (q : Nat) : ad q 1 = q % 8 * 2 ^ 24 + (1280 + (o + 4 * (256 * r + 128 + q / 8))) := by simp only [ad]; omega
  have hWX {q i : Nat} (hq : q < 1024) (hi : i < 2) {l : Loc} (hl : l ∈ W q i) : XsT k d h hρ o r l := ⟨q % 8, by omega, 128 * i + q / 8, by omega, hl⟩
  have hWd {q q' i i' : Nat} (hq : q < 1024) (hq' : q' < 1024) (hi : i < 2) (hi' : i' < 2) (hne : ¬(q = q' ∧ i = i')) : Disj (W q i) (W q' i') := wd_apart h hρ (by omega) (by omega) (by omega)
  have hel {q q' i : Nat} (hq : q < 1024) (hi : i < 2) : (eb h hρ r q').elems .cluster 4 1 (ad q i) = some [W q i] := elems_cl h hρ (by omega) (by omega) (by omega)
  have hs {q i v : Nat} (hq : q < 1024) (hi : i < 2) : (Act.st .cluster 4 (ad q i) [v]).into (eb h hρ r q) (fun l => ∃ i < 2, l ∈ W q i) := fun fps he fp hf l hl => by
    rw [show ([v] : List Nat).length = 1 from rfl, hel hq hi] at he
    cases he; rw [List.mem_singleton.1 hf] at hl; exact ⟨i, hi, hl⟩
  have hEr {q : Nat} (hq : q < 1024) : (End q).rests ∧ (End q).halts := by obtain ⟨K, _, e, _⟩ := hE q hq; rw [e]; exact ⟨rfl, rfl⟩
  let lg (q : Nat) : List Eff := [.put (W q 0) (V (q / 8)), .put (W q 1) (V (128 + q / 8))]
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : ∃ i < 2, e = .put (W q i) (V (128 * i + q / 8)) := by
    simp only [lg, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by simp⟩
  have hrd' {q i : Nat} (hq : q < 1024) (hi : i < 2) {l : Loc} (hl : l ∈ W q i) : rd l ∧ (false = true → 0 ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ q → ¬∃ i < 2, l ∈ W t' i :=
    ⟨hrd l (hWX hq hi hl), (fun h => by cases h), id, by simp, fun t' ht' hne ⟨i', hi', hl'⟩ => hWd ht' hq hi' hi (fun h => hne h.1) l hl' hl⟩
  refine Cta.phase (B := B + 14) (R := fun q l => ∃ i < 2, l ∈ W q i) (A := fun _ => False) (fun q es T => q < 1024 ∧ es = lg q ∧ T = End q) (fun l ⟨R, hR, b, hb', hl⟩ => ?_) (fun _ _ h => by cases h) (fun _ h => h.elim) (fun q hq => ?_) (fun w hw' => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hpl hs' hO hput htick => ?_
  · obtain ⟨j, hj, rfl⟩ := wd_mem.1 hl
    rw [hH R hR (256 * r + b) (by omega) j hj]; trivial
  · have fr {s i : Nat} (hi : i < 2) {K : Tree} (hK : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => ∃ i < 2, l ∈ W q i) (fun _ => False) [] (0 + 1024 * 0) 0 K) : Free (eb h hρ r q) (mem0 k d) (Given k) (fun l => ∃ i < 2, l ∈ W q i) (fun _ => False) [] (0 + 1024 * 0) 0 (sm1 s (ad q i) (q % 32) K) :=
      .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨hs hq hi, fun _ _ => hK⟩)⟩)⟩)⟩)⟩)
    refine (hT q hq).free ?_
    rw [← had0]
    refine fr (by omega) ((hU q hq).free ?_)
    rw [← had1]
    refine fr (by omega) ?_
    obtain ⟨K, _, e, _⟩ := hE q hq; rw [e]; exact .inl rfl
  · -- one of the two rounds, from its load to its store
    have rnd {s i n : Nat} (hi : i < 2) {Qf : (Nat → List Eff) → (Nat → Tree) → Prop} {lg0 : Nat → List Eff} {Ts0 X : Nat → Tree} (hlg : ∀ q < 32, ∀ x ∈ lg0 q, ∀ l ∈ x.locs, l ∉ W (32 * w + q) i) {es0 : Nat → List Eff} 
        (hT0 : ∀ q < 32, ∀ (Q : List Eff → Tree → Prop) (n' : Nat), Lw (eb h hρ r) M (fun t l => rd l ∧ (false = true → 0 ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬∃ i < 2, l ∈ W t' i) (32 * w + q) Q n' (lg0 q) (sm1 s (ad (32 * w + q) i) q (X q)) → Lw (eb h hρ r) M (fun t l => rd l ∧ (false = true → 0 ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬∃ i < 2, l ∈ W t' i) (32 * w + q) Q (n' + 3) (es0 (32 * w + q)) (Ts0 (32 * w + q)))
        (hX : ∀ es' Ts', (∀ q < 32, es' (32 * w + q) = lg0 q ∧ Ts' (32 * w + q) = .act (.st .cluster 4 (ad (32 * w + q) i) [V (128 * i + (32 * w + q) / 8)]) fun _ => X q) → Ww (eb h hρ r) M (fun t l => rd l ∧ (false = true → 0 ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬∃ i < 2, l ∈ W t' i) w Qf (n + 2) es' Ts') :
        Ww (eb h hρ r) M (fun t l => rd l ∧ (false = true → 0 ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬∃ i < 2, l ∈ W t' i) w Qf (n + 6) es0 Ts0 := by
      let c : Nat := 256 * r + 128 * i + (32 * w) / 8
      let x0 (q : Nat) : Nat := H (q % 8) (256 * r + (128 * i + (32 * w + q) / 8))
      let x1 (q : Nat) : Nat := x0 q + x0 (q ^^^ 4)
      let x2 (q : Nat) : Nat := x1 q + x1 (q ^^^ 2)
      have b0 (q : Nat) : x0 q ≤ 65536 := hb _ _
      have b1 (q : Nat) : x1 q ≤ 131072 := by have := b0 q; have := b0 (q ^^^ 4); simp only [x1]; omega
      have b2 (q : Nat) : x2 q ≤ 262144 := by have := b1 q; have := b1 (q ^^^ 2); simp only [x2]; omega
      have hsum {q : Nat} (hq : q < 32) : x2 q + x2 (q ^^^ 1) = V (128 * i + (32 * w + q) / 8) :=
        sum_eight (f := fun R => H R (256 * r + (128 * i + (32 * w + q) / 8))) hq (fun q' hq' he => by simp only [x0]; rw [show (32 * w + q') / 8 = (32 * w + q) / 8 by omega]) (fun _ => rfl) fun _ => rfl
      let K3 (q x : Nat) : Tree := .act (.st .cluster 4 (ad (32 * w + q) i) [x]) fun _ => X q
      let K2 (q x : Nat) : Tree := bf (s + 4) 1 q x (K3 q)
      let K1 (q x : Nat) : Tree := bf (s + 2) 2 q x (K2 q)
      refine .run (n := n + 5) (fun q es T => es = lg0 q ∧ T = bf s 4 q (x0 q) (K1 q)) (fun q hq => ?_) fun es' Ts' hP => ?_
      · have hq1 : 32 * w + q < 1024 := by omega
        refine (hT0 q hq _ 1 (.ld (n := 0) (fps := [W (32 * w + q) i]) (vs := [x0 q]) (hel hq1 hi) ?_ (fun fp hf l hl => ?_) (.stop ⟨rfl, rfl⟩ rfl))).mono (by omega)
        · have := (hH ((32 * w + q) % 8) (by omega) (256 * r + (128 * i + (32 * w + q) / 8)) (by omega)).word (by have := hb ((32 * w + q) % 8) (256 * r + (128 * i + (32 * w + q) / 8)); omega) (ps := polled (lg0 q))
          simp only [List.mapM_cons, List.mapM_nil, W, this]
          simp only [x0, show (32 * w + q) % 8 = q % 8 by omega]; rfl
        · rw [List.mem_singleton.1 hf] at hl
          exact ⟨hrd' hq1 hi hl, fun x hx h' => hlg q hq x hx l h' hl⟩
      · refine Ww.bfly (n := n + 4) (δ := 4) (x := x0) (K := K1) (by simp) (fun q hq => (hP q hq).2) (fun q _ => by have := b1 q; simp only [x1] at this; omega) fun T1 h1 => ?_
        refine Ww.bfly (n := n + 3) (δ := 2) (x := x1) (K := K2) (by simp) h1 (fun q _ => by have := b2 q; simp only [x2] at this; omega) fun T2 h2 => ?_
        refine Ww.bfly (n := n + 2) (δ := 1) (x := x2) (K := K3) (by simp) h2 (fun q _ => by have := b2 q; have := b2 (q ^^^ 1); omega) fun T3 h3 => hX _ _ fun q hq => ⟨(hP q hq).1, ?_⟩
        rw [h3 q hq, hsum hq]
    have hm32 {q : Nat} (hq : q < 32) : (32 * w + q) % 32 = q := by omega
    have hvm (b : Nat) : V b % 2 ^ 32 = V b := Nat.mod_eq_of_lt (by have := hV b; omega)
    have hst {q i n : Nat} {Q : List Eff → Tree → Prop} {es : List Eff} {X : Tree} (hq : q < 1024) (hi : i < 2) (hX : Lw (eb h hρ r) M (fun t l => rd l ∧ (false = true → 0 ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬∃ i < 2, l ∈ W t' i) q Q n (es ++ [.put (W q i) (V (128 * i + q / 8))]) X) :
        Lw (eb h hρ r) M (fun t l => rd l ∧ (false = true → 0 ≤ 1 → ¬D l) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬∃ i < 2, l ∈ W t' i) q Q (n + 1) es (.act (.st .cluster 4 (ad q i) [V (128 * i + q / 8)]) fun _ => X) := by
      refine .st (fps := [W q i]) (hel hq hi) (List.pairwise_singleton _ _) ?_
      simpa only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, show 2 ^ (8 * 4) = 2 ^ 32 from rfl, hvm] using hX
    refine rnd (s := s1) (i := 0) (n := B + 8) (lg0 := fun _ => []) (X := fun q => U (32 * w + q)) (by omega) (fun q _ x hx => by cases hx) (fun q hq Q n' hX => ?_) fun es1 T1 h1 => ?_
    · have := hT (32 * w + q) (by omega); rw [← had0, hm32 hq] at this
      exact (this.run hX).mono (by omega)
    refine rnd (s := s2) (i := 1) (n := B + 4) (lg0 := fun q => [.put (W (32 * w + q) 0) (V ((32 * w + q) / 8))]) (X := fun q => End (32 * w + q)) (by omega) (fun q hq x hx l hl hl' => ?_) (fun q hq Q n' hX => ?_) fun es3 T3 h3 => ?_
    · rw [List.mem_singleton.1 hx] at hl
      exact hWd (by omega) (by omega) (by omega) (by omega) (by omega) l hl hl'
    · have := hU (32 * w + q) (by omega); rw [← had1, hm32 hq] at this
      rw [(h1 q hq).1, (h1 q hq).2]
      exact hst (n := n' + 2) (by omega) (by omega) (this.run (by simpa using hX))
    refine Ww.lanes (P := fun q es T => q < 1024 ∧ es = lg q ∧ T = End q) (n := B + 5) (fun q hq => ?_) fun q es T hT => ?_
    · rw [(h3 q hq).1, (h3 q hq).2]
      exact (hst (n := 0) (by omega) (by omega) (.stop ⟨by omega, rfl, rfl⟩ (hEr (by omega)).1)).mono (by omega)
    · rw [hT.2.2]; exact (hEr hT.1).2
  · rw [hP.2.1]; intro e he; obtain ⟨i, hi, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => hWX hq hi hl⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).2.1] at hx; rw [(hP q' hq').2.1] at hy
      obtain ⟨i, hi, rfl⟩ := mem hx; obtain ⟨i', hi', rfl⟩ := mem hy
      by_cases he : q = q' ∧ i = i'
      · obtain ⟨rfl, rfl⟩ := he; exact .inr ⟨rfl, rfl⟩
      · exact .inl (hWd hq hq' hi hi' he)
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · refine .inl ⟨.inr ⟨se, fun q hq => by rw [(hP q hq).2.2]; exact hE q hq⟩, fun R hR b hb' j hj => ?_, fun q hq => (hP q hq).2.2⟩
    have := hput (8 * (b % 128) + R) (by omega) (W (8 * (b % 128) + R) (b / 128)) (V (128 * (b / 128) + (8 * (b % 128) + R) / 8)) (by
      rw [(hP _ (by omega)).2.1]
      obtain hb2 | hb2 : b / 128 = 0 ∨ b / 128 = 1 := by omega
      · rw [hb2]; simp [lg]
      · rw [hb2]; simp [lg]) j (sr (blk h hρ R) (o + 4 * (256 * r + b) + j)) (by simp only [W, show (8 * (b % 128) + R) % 8 = R by omega, show 128 * (b / 128) + (8 * (b % 128) + R) / 8 = b by omega]; simp [wd, hj])
    rwa [show 128 * (b / 128) + (8 * (b % 128) + R) / 8 = b by omega] at this
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.sum2

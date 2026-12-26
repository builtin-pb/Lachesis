import Kernels.TopK.M7g

/-! # More than 64 ties: the first and last bytes in question -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- The candidates at first: the ties. -/
def cand0 (hb : Nat) (I V : Nat → Nat) : Cand := ⟨fun j => if j < hb then I j else 0, fun j => if j < hb then tk (V j) else 0, fun j => if j < hb then 1 else 0⟩
theorem two_lt {n : Nat} (hn : n ≤ 2048) : allD ⟨fun _ => 0, fun _ => 0, fun j => if j < n then 1 else 0⟩ = n := by
  classical
  have e : allD ⟨fun _ => 0, fun _ => 0, fun j => if j < n then 1 else 0⟩ = (pairs fun j => j < n).card := by
    rw [pairs_card]; unfold allD; congr 1; funext j; by_cases h : j < n <;> simp [h]
  rw [e]
  have : (pairs fun j => j < n).image (fun p => p.1 + 1024 * p.2) = Finset.range n := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨q, i, h, rfl⟩; exact (mem_pairs.1 h).2.2
    · intro hx; exact ⟨x % 1024, x / 1024, mem_pairs.2 ⟨by omega, by omega, by omega⟩, by omega⟩
  have inj : Set.InjOn (fun p : Nat × Nat => p.1 + 1024 * p.2) (pairs fun j => j < n) := by
    rintro ⟨q, i⟩ h1 ⟨q', i'⟩ h2 h
    rw [Finset.mem_coe, mem_pairs] at h1 h2
    simp only at h
    ext <;> simp only <;> omega
  rw [← Finset.card_image_of_injOn inj, this, Finset.card_range]
theorem cand0_all {hb : Nat} {I V : Nat → Nat} (h : hb ≤ 2048) : allD (cand0 hb I V) = hb := by
  have := two_lt h; unfold allD at *; exact this

section
variable {t : Thread k}
/-- After the ties are loaded: `e` says where the thread's keys differ from the first. -/
noncomputable def t1497 (t : Thread k) (F ab : Nat) (C : Cand) (q : Nat) : Tree := T1497 (t := t) F ab (C.ac q) (C.id q) (C.ke q) (C.ac (q + 1024)) (C.id (q + 1024)) (C.ke (q + 1024))
noncomputable def t1492 (t : Thread k) (F ab : Nat) (C : Cand) (q e : Nat) : Tree := .act (.bar 3192) fun _ => .act (.coll 3194 (e % 2 ^ 32) (reduxF (.or 32) 0)) fun a =>
  br (v1009 k t) (.act (.st (.sp .shared) 4 (dis 32 (v418 k t) 1168) [a.getD 0 0]) fun _ => t1497 t F ab C q) (t1497 t F ab C q)
theorem T1490_eq (F ab : Nat) (C : Cand) (q e : Nat) : T1490 (t := t) F ab (C.ac q) (C.id q) (C.ke q) e (C.ac (q + 1024)) (C.id (q + 1024)) (C.ke (q + 1024)) = .act (.st (.sp .shared) 4 (win k t + 1280) [0]) fun _ => t1492 t F ab C q e := by
  unfold T1490; rfl

theorem T1473_eq (F ab n K0 ac id ke e : Nat) : T1473 (t := t) F ab n K0 ac id ke e = br (AluOp.apply (.setp .ge 32 false) [v1104 k t, n])
    (.act (.ld (.sp .shared) 8 1 (dis 32 (v1091 k t) 8480)) fun a => T1490 (t := t) F ab ac id ke (AluOp.apply (.or 32) [AluOp.apply (.xor 32) [tk (bits (a.getD 0 0) (1 * 32) 32), K0], e]) 1 (bits (a.getD 0 0) (0 * 32) 32) (tk (bits (a.getD 0 0) (1 * 32) 32)))
    (T1490 (t := t) F ab ac id ke e 0 0 0) := by
  unfold T1473; rfl

/-- The first byte where two keys differ, and the last. -/
def fbyte (x : Nat) : Nat := AluOp.apply (.shr 32 false) [AluOp.apply (.clz 32) [x], 3]
def lbyte (x : Nat) : Nat := AluOp.apply (.shr 32 true) [ad (sb 31 (AluOp.apply (.bfind 32 false true) [AluOp.apply (.brev 32) [x]])) (AluOp.apply (.shr 32 false) [AluOp.apply (.shr 32 true) [sb 31 (AluOp.apply (.bfind 32 false true) [AluOp.apply (.brev 32) [x]]), 31], 29]), 3]
def rou0 (ab f l : Nat) : Rou := ⟨ab, f, l, sb f l, AluOp.apply (.neg 32) [AluOp.apply (.shl 32) [f, 3]], sb 2048 ab⟩
theorem t1497_next (F ab : Nat) (C : Cand) (q : Nat) : (t1497 t F ab C q).next [] = .act (.ld (.sp .shared) 4 1 (dis 32 (v421 k t) 1168)) fun a => .act (.coll 3200 (a.getD 0 0 % 2 ^ 32) (reduxF (.or 32) 0)) fun a =>
    br (AluOp.apply (.setp .eq 32 false) [a.getD 0 0, 0]) (br (gtU (fbyte (a.getD 0 0)) (lbyte (a.getD 0 0))) (hd t F F C q (rou0 ab (fbyte (a.getD 0 0)) (lbyte (a.getD 0 0)))) .done) (br (gtU 0 0) (hd t F F C q (rou0 ab 0 0)) .done) := by
  unfold t1497 T1497; rfl
end

theorem or_lt {a b : Nat} : AluOp.apply (.or 32) [a, b] < 2 ^ 32 := by rw [a_or]; exact Nat.mod_lt _ (by decide)
/-- Where the or of a warp's words has no bit, none of them has. -/
theorem redux_or {s w : Nat} {arg : Nat → Nat} : ∃ x < 2 ^ 32, reduxF (.or 32) 0 (offers s w arg) = some x ∧ ∀ b < 32, x.testBit b = false → ∀ q < 32, (arg (32 * w + q)).testBit b = false := by
  have key : ∀ (l : List Nat) (e : Nat), e < 2 ^ 32 → l.foldl (fun a y => AluOp.apply (.or 32) [a, y]) e < 2 ^ 32 ∧ ∀ b < 32, (l.foldl (fun a y => AluOp.apply (.or 32) [a, y]) e).testBit b = false → e.testBit b = false ∧ ∀ y ∈ l, y.testBit b = false := by
    intro l
    induction l with
    | nil => exact fun _ h => ⟨h, fun _ _ h => ⟨h, nofun⟩⟩
    | cons y l ih =>
      refine fun e _ => ⟨(ih _ or_lt).1, fun b hb h => ?_⟩
      obtain ⟨h1, h2⟩ := (ih _ or_lt).2 b hb h
      rw [a_or, Nat.testBit_mod_two_pow, Nat.testBit_or, decide_eq_true hb, Bool.true_and, Bool.or_eq_false_iff] at h1
      exact ⟨h1.1, fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ h1.2) (h2 z)⟩
  refine ⟨_, (key _ 0 (by decide)).1, rfl, fun b hb h q hq => ((key _ 0 (by decide)).2 b hb h).2 _ ?_⟩
  exact List.mem_filterMap.2 ⟨⟨q, hq⟩, List.mem_finRange _, rfl⟩

/-- The scan finds the highest bit. -/
theorem msb_spec (x : Nat) : ∀ w, match msb? w x with | some i => i < w ∧ x.testBit i = true ∧ ∀ j < w, x.testBit j = true → j ≤ i | none => ∀ j < w, x.testBit j = false
  | 0 => by intro j hj; omega
  | w + 1 => by
    have e : msb? (w + 1) x = if x.testBit w then some w else msb? w x := by
      unfold msb?; rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]; cases x.testBit w <;> rfl
    have ih := msb_spec x w
    rw [e]
    by_cases h : x.testBit w = true
    · rw [ite_eq_left h]; exact ⟨by omega, h, fun j hj _ => by omega⟩
    · rw [ite_eq_right h]
      have h : x.testBit w = false := by simpa using h
      split at ih
      · exact ⟨by omega, ih.2.1, fun j hj hb => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (fun h' => ih.2.2 j h' hb) fun e => by rw [e, h] at hb; cases hb⟩
      · exact fun j hj => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (ih j) fun e => e ▸ h

theorem brev_bit {x i : Nat} (hi : i < 32) : (AluOp.apply (.brev 32) [x]).testBit i = x.testBit (31 - i) := by
  have e : AluOp.apply (.brev 32) [x] = bset (fun i => x.testBit (32 - 1 - i)) 32 := by
    change ofBits 32 _ = _; unfold ofBits bset; rw [List.foldl_filter]
  rw [e, (bset_spec _ 32).2, decide_eq_true hi, Bool.true_and]

/-- **The first and last bytes that are not zero.** -/
theorem byte_spec {y : Nat} (h0 : y ≠ 0) (hy : y < 2 ^ 32) : fbyte y ≤ lbyte y ∧ lbyte y ≤ 3 ∧ ∀ b < 32, 32 ≤ b + 8 * fbyte y ∨ b + 8 * lbyte y < 24 → y.testBit b = false := by
  obtain ⟨b0, hb0, hb1⟩ : ∃ b < 32, y.testBit b = true := by
    by_contra hn; push Not at hn
    refine h0 (Nat.eq_of_testBit_eq fun i => ?_)
    rw [Nat.zero_testBit]
    by_cases hi : i < 32
    · simpa using hn i hi
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
  have s1 := msb_spec y 32
  have s2 := msb_spec (AluOp.apply (.brev 32) [y]) 32
  cases e1 : msb? 32 y with
  | none => rw [e1] at s1; rw [s1 b0 hb0] at hb1; cases hb1
  | some hi =>
  cases e2 : msb? 32 (AluOp.apply (.brev 32) [y]) with
  | none => rw [e2] at s2; have := s2 (31 - b0) (by omega); rw [brev_bit (by omega), show 31 - (31 - b0) = b0 by omega, hb1] at this; cases this
  | some lo =>
    rw [e1] at s1; rw [e2] at s2
    obtain ⟨a1, a2, a3⟩ := s1; obtain ⟨c1, -, c3⟩ := s2
    have k1 : ∀ c < 32, AluOp.apply (.shr 32 false) [c, 3] = c / 8 := by decide +kernel
    have k2 : ∀ c < 32, AluOp.apply (.shr 32 true) [ad c (AluOp.apply (.shr 32 false) [AluOp.apply (.shr 32 true) [c, 31], 29]), 3] = c / 8 := by decide +kernel
    have f1 : fbyte y = (31 - hi) / 8 := by
      unfold fbyte
      rw [show AluOp.apply (.clz 32) [y] = 31 - hi by change ((msb? 32 y).map (32 - 1 - ·)).getD 32 = _; rw [e1]; rfl]; exact k1 _ (by omega)
    have f2 : lbyte y = lo / 8 := by
      unfold lbyte
      rw [show AluOp.apply (.bfind 32 false true) [AluOp.apply (.brev 32) [y]] = 31 - lo by change (match msb? 32 (AluOp.apply (.brev 32) [y]) with | some i => 32 - 1 - i | none => 2 ^ 32 - 1) = _; rw [e2], sb_eq (by omega) (by decide), show 31 - (31 - lo) = lo by omega]; exact k2 _ c1
    have up (b : Nat) (hb : b < 32) (h : y.testBit b = true) : b ≤ hi ∧ 31 - b ≤ lo := ⟨a3 b hb h, c3 _ (by omega) (by rw [brev_bit (by omega), show 31 - (31 - b) = b by omega]; exact h)⟩
    have := (up hi a1 a2).2
    rw [f1, f2]
    refine ⟨by omega, by omega, fun b hb h => ?_⟩
    by_contra hn
    have := up b hb (by simpa using hn); omega

theorem xor_bit {a c b : Nat} (hb : b < 32) (h : (AluOp.apply (.xor 32) [a, c]).testBit b = false) : a.testBit b = c.testBit b := by
  rw [show AluOp.apply (.xor 32) [a, c] = (a ^^^ c) % 2 ^ 32 by simp [AluOp.apply], Nat.testBit_mod_two_pow, Nat.testBit_xor, decide_eq_true hb, Bool.true_and] at h
  simpa using h

/-- Where thread `q`'s word `e` has no bit, the keys of its ties have the first tie's. -/
def Differ (hb : Nat) (V : Nat → Nat) (q e : Nat) : Prop := ∀ b < 32, e.testBit b = false → ∀ j, j = q ∨ j = q + 1024 → j < hb → (tk (V j)).testBit b = (tk (V 0)).testBit b

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- **More than 64 ties**, up to the loading of the ties. -/
theorem many0 {n F B ab hb : Nat} {M : Mem} {Ts : Nat → Tree} {I V : Nat → Nat} (hlo : 64 < hb) (hhb : hb ≤ 2048) (hM : Tied k d ρ (blk h hρ 0) ab hb I V M) (hT : ∀ q < 1024, Ts q = many (t := th h (blk h hρ 0) q) F ab hb)
    (next : ∀ (M' : Mem) (Ts : Nat → Tree) (e : Nat → Nat), Kept k d ρ (blk h hρ 0) M M' → Holds4 M' (blk h hρ 0) 0 0 → (∀ q < 1024, Differ hb V q (e q)) → (∀ q < 1024, Ts q = (t1492 (th h (blk h hρ 0) q) F ab (cand0 hb I V) q (e q)).next []) → Solo h hρ (B + 46) n 6 M' Ts) : Solo h hρ (B + 46) (n + 1) 5 M Ts := by
  classical
  have rest (q e : Nat) : (t1492 (th h (blk h hρ 0) q) F ab (cand0 hb I V) q e).halts ∧ (t1492 (th h (blk h hρ 0) q) F ab (cand0 hb I V) q e).rests := ⟨rfl, rfl⟩
  refine Solo.phaseK h hρ (R := fun _ l => l ∈ wd (blk h hρ 0) 0) (A := fun _ => False) (B := B + 46) (fun q es T => es = [.put (wd (blk h hρ 0) 0) 0] ∧ ∃ e, Differ hb V q e ∧ T = t1492 (th h (blk h hρ 0) q) F ab (cand0 hb I V) q e)
    ⟨hM.toMid, fun _ _ => rfl⟩ (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq]
    have f90 (ac id ke e ac' id' ke' : Nat) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => l ∈ wd (blk h hρ 0) 0) (fun _ => False) [] (0 + 1024 * 0) 0 (T1490 (t := th h (blk h hρ 0) q) F ab ac id ke e ac' id' ke') := by
      unfold T1490
      refine Free.st' (st_into h hρ (o := 0) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) fun i hi l hl => ?_) fun _ => .inl rfl
      obtain rfl : i = 0 := by simpa using hi
      exact hl
    have f73 (n K0 ac id ke e : Nat) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => l ∈ wd (blk h hρ 0) 0) (fun _ => False) [] (0 + 1024 * 0) 0 (T1473 (t := th h (blk h hρ 0) q) F ab n K0 ac id ke e) := by
      rw [T1473_eq]; exact Free.br' (fun _ => .inr (.inl ⟨trivial, fun _ _ => f90 _ _ _ _ _ _ _⟩)) fun _ => f90 _ _ _ _ _ _ _
    exact .inr (.inl ⟨trivial, fun _ _ => Free.br' (fun _ => .inr (.inl ⟨trivial, fun _ _ => f73 _ _ _ _ _ _⟩)) fun _ => f73 _ _ _ _ _ _⟩)
  · refine Ww.lanes (P := fun q es T => es = [.put (wd (blk h hρ 0) 0) 0] ∧ ∃ e, Differ hb V q e ∧ T = t1492 (th h (blk h hρ 0) q) F ab (cand0 hb I V) q e) (n := B + 45) (fun q hq => ?_) fun q es T hT => by obtain ⟨_, e, _, he⟩ := hT; rw [he]; exact rfl
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    have hv : v2 k (th h (blk h hρ 0) q') = q' := th_val h hq1
    have hmin : AluOp.apply (.min 32 false) [hb, 2048] = hb := by rw [min_eq h hρ (by omega) (by omega)]; omega
    have h91 : v1091 k (th h (blk h hρ 0) q') = 1280 + 8 * q' := by
      have e1 : v51 k (th h (blk h hρ 0) q') = 1280 + 16 * q' := by
        simp only [v51, v50, v49, hv, a_shl, a_add, win0 h _ (rk0 h hρ), show Nat.min (4 % 2 ^ 32) 32 = 4 from rfl]; omega
      have e2 : v1090 k (th h (blk h hρ 0) q') = 8 * q' := by simp only [v1090, a_shl, hv, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl]; omega
      rw [v1091, e1, e2]; exact (sb_eq (by omega) (by omega)).trans (by omega)
    have h104 : v1104 k (th h (blk h hρ 0) q') = q' + 1024 := by
      rw [v1104, hv, a_or, show 1024 = 2 ^ 10 * 1 from rfl, or_high (by omega)]; omega
    have rd_ {o : Nat} (ho : 4 ≤ o) (l : Loc) (hl : l ∈ wd (blk h hρ 0) o) : (Rd0 k ρ (blk h hρ 0) l ∧ (true = true → 5 ≤ 1 → ¬False) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ q' → ¬l ∈ wd (blk h hρ 0) 0) ∧ ∀ y ∈ ([] : List Eff), l ∉ y.locs :=
      ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, id, by simp, fun _ _ _ h0 => wd_disj (o := o) (o' := 0) (by omega) l hl h0⟩, by simp⟩
    let Q1 (es : List Eff) (T : Tree) : Prop := es = [.put (wd (blk h hρ 0) 0) 0] ∧ ∃ e, Differ hb V q' e ∧ T = t1492 (th h (blk h hρ 0) q') F ab (cand0 hb I V) q' e
    have go {n : Nat} {rd : Nat → Loc → Prop} {e : Nat} (he : Differ hb V q' e) {ac id ke ac' id' ke' : Nat} (h1 : ac = (cand0 hb I V).ac q' ∧ id = (cand0 hb I V).id q' ∧ ke = (cand0 hb I V).ke q') (h2 : ac' = (cand0 hb I V).ac (q' + 1024) ∧ id' = (cand0 hb I V).id (q' + 1024) ∧ ke' = (cand0 hb I V).ke (q' + 1024)) :
        Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q' Q1 (n + 1) [] (T1490 (t := th h (blk h hρ 0) q') F ab ac id ke e ac' id' ke') := by
      obtain ⟨rfl, rfl, rfl⟩ := h1; obtain ⟨rfl, rfl, rfl⟩ := h2
      rw [T1490_eq]
      exact Lw.stS h hρ (n := n) (o := 0) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) (.stop ⟨by simp, e, he, rfl⟩ rfl)
    have go73 {n e ac id ke : Nat} (he : ∀ b < 32, e.testBit b = false → q' < hb → (tk (V q')).testBit b = (tk (V 0)).testBit b) (h1 : ac = (cand0 hb I V).ac q' ∧ id = (cand0 hb I V).id q' ∧ ke = (cand0 hb I V).ke q') :
        Lw (fun q => env k d (th h (blk h hρ 0) q)) M (fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (true = true → 5 ≤ 1 → ¬False) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬l ∈ wd (blk h hρ 0) 0) q' Q1 (n + 2) [] (T1473 (t := th h (blk h hρ 0) q') F ab hb (tk (V 0)) ac id ke e) := by
      rw [T1473_eq, h104, c_geu h hρ (by omega) (by omega)]
      refine Lw.br' (fun hc => ?_) fun hc => (go (n := n) (e := e) ?_ h1 ?_).mono (by omega)
      · have hj : q' + 1024 < hb := by have := ind_eq.1 hc; omega
        have hs := hM.small _ hj
        refine Lw.ldS8 h hρ (n := n + 1) (o := 288 + 8 * (q' + 1024)) (by rw [h91]; exact (disp (j := 8480) (by omega)).trans (by omega)) (by omega) (by omega) (hM.idx _ hj).1 (hM.idx _ hj).2 (by omega) hs.2 (fun l hl => hl.elim (rd_ (by omega) l) (rd_ (by omega) l)) fun a e1 e2 => ?_
        rw [e1, e2]
        refine go (fun b hb e0 j hj1 hj2 => ?_) h1 ?_
        · rw [a_or, Nat.testBit_mod_two_pow, Nat.testBit_or, decide_eq_true hb, Bool.true_and, Bool.or_eq_false_iff] at e0
          rcases hj1 with rfl | rfl
          · exact he b hb e0.2 hj2
          · exact xor_bit hb e0.1
        simp only [cand0, hj, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
      · intro b hb e0 j hj1 hj2
        rcases hj1 with rfl | rfl
        · exact he b hb e0 hj2
        · have := ind_ne.1 hc; omega
      · have hj : ¬q' + 1024 < hb := by have := ind_ne.1 hc; omega
        simp only [cand0, hj, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
    rw [hT q' hq1]; unfold many
    have hs0 := hM.small 0 (by omega)
    refine Lw.ldS h hρ (n := B + 44) (o := 292) (x := fun _ => V 0) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) (fun i hi => ⟨?_, hs0.2⟩) (fun i hi l hl => rd_ (by omega) l hl) ?_
    · obtain rfl : i = 0 := by simpa using hi
      exact (hM.idx 0 (by omega)).2
    rw [hmin, hv, leU, c_leu h hρ (by omega) (by omega)]
    refine Lw.br' (fun hc => ?_) fun hc => (go73 (fun _ _ _ hj => by have := ind_ne.1 hc; omega) ?_).mono (show B + 2 ≤ _ by omega)
    · have hj : q' < hb := by have := ind_eq.1 hc; omega
      have hs := hM.small _ hj
      refine Lw.ldS8 h hρ (n := B + 43) (o := 288 + 8 * q') (by rw [h91]; exact (disp (j := 288) (by omega)).trans (by omega)) (by omega) (by omega) (hM.idx _ hj).1 (hM.idx _ hj).2 (by omega) hs.2 (fun l hl => hl.elim (rd_ (by omega) l) (rd_ (by omega) l)) fun a e1 e2 => ?_
      rw [e1, e2]
      refine (go73 (n := B) (fun b hb e0 _ => xor_bit hb e0) ?_).mono (by omega)
      simp only [cand0, hj, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
    · have hj : ¬q' < hb := by have := ind_ne.1 hc; omega
      simp only [cand0, hj, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
  · rw [hP.1]; intro e he; rw [List.mem_singleton.1 he]; exact ⟨wd_nodup, fun l hl => ⟨_, hl⟩⟩
  · refine ⟨fun q hq q' hq' _ x hx y hy => ?_, fun q hq => by rw [(hP q hq).1]; exact List.pairwise_singleton _ _⟩
    rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
    rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy]; exact .inr ⟨rfl, rfl⟩
  · right
    have : ∀ q, ∃ e, q < 1024 → Differ hb V q e ∧ Ts' q = t1492 (th h (blk h hρ 0) q) F ab (cand0 hb I V) q e := fun q => by
      by_cases hq : q < 1024
      · obtain ⟨-, e, he⟩ := hP q hq; exact ⟨e, fun _ => he⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose e he using this
    refine ⟨⟨3192, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' e hM' (fun j hj => hput 0 (by omega) (wd (blk h hρ 0) 0) 0 (by rw [(hP 0 (by omega)).1]; exact .head _) j _ (by simp [wd, hj])) (fun q hq => (he q hq).1) fun q hq => ?_⟩
    · rw [(he q hq).2]; exact ⟨_, rfl⟩
    · rw [hT'' q hq, (he q hq).2]
end
end Lachesis.TopK

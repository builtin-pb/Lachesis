import Kernels.TopK.X3

/-! # An exact round: the sums and the pivot's digit -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- The bin of the last score to be chosen, by the sums `CU` of the bins below. -/
def IsBin (CU : Nat → Nat) (rem x : Nat) : Prop := CU 2048 - CU (x + 1) < rem ∧ rem ≤ CU 2048 - CU x
instance (CU rem x) : Decidable (IsBin CU rem x) := by unfold IsBin; infer_instance
theorem bin_unique {CU : Nat → Nat} {rem x x' : Nat} (hm : ∀ a b, a ≤ b → CU a ≤ CU b) (h : IsBin CU rem x) (h' : IsBin CU rem x') : x = x' := by
  rcases Nat.lt_trichotomy x x' with hb | hb | hb
  · have := hm (x + 1) x' hb; have := h.1; have := h'.2; omega
  · exact hb
  · have := hm (x' + 1) x hb; have := h'.1; have := h.2; omega
theorem bin_exists {CU : Nat → Nat} {rem : Nat} (h0 : CU 0 = 0) (h1 : 0 < rem) (h2 : rem ≤ CU 2048) : ∃ x < 2048, IsBin CU rem x := by
  by_contra hn
  push Not at hn
  have : ∀ x ≤ 2048, rem ≤ CU 2048 - CU x := by
    intro x
    induction x with
    | zero => intro _; rw [h0]; omega
    | succ x ih =>
      intro hx
      have h3 := ih (by omega)
      by_contra h4
      exact hn x (by omega) ⟨by omega, h3⟩
  have := this 2048 le_rfl; omega

/-- The trees of the two phases. -/
noncomputable def sumT (t : Thread k) (s1 s2 s3 s4 s5 : Nat) (v1 v2 v3 v4 v5 v6 : Nat) (Nx : Nat → Nat → Nat → Nat → Tree) : Tree :=
  .act (.ld (.sp .shared) 4 2 (dis 32 (v8101 k t) 0)) fun a => .act (.ld (.sp .shared) 4 1 (win k t + 9604)) fun a_1 =>
    sc s1 1 (t.2.val % 32) v1 (ad (a.getD 1 0) (a.getD 0 0)) fun x1 => sc s2 2 (t.2.val % 32) v2 x1 fun x2 => sc s3 4 (t.2.val % 32) v3 x2 fun x3 => sc s4 8 (t.2.val % 32) v4 x3 fun x4 => sc s5 16 (t.2.val % 32) v5 x4 fun x5 =>
      br v6 (.act (.st (.sp .shared) 4 (dis 32 (v418 k t) 8192) [x5]) fun _ => Nx (a.getD 0 0) (a.getD 1 0) (a_1.getD 0 0) x5) (Nx (a.getD 0 0) (a.getD 1 0) (a_1.getD 0 0) x5)
noncomputable def pivT (t : Thread k) (c1 c2 v : Nat) (p1 p0 : Nat) (a0 a1 rem x5 : Nat) (En : Tree) : Tree :=
  .act (.ld (.sp .shared) 4 1 (dis 32 (v421 k t) 8192)) fun a => .act (.coll c1 (AluOp.apply .selp [a.getD 0 0, 0, v] % 2 ^ 32) (reduxF (.add 32) 0)) fun a => .act (.coll c2 (x5 % 2 ^ 32) (shflF .idx (t.2.val % 32) 31 31)) fun a_1 =>
    let y := ad (sb (a.getD 0 0) x5) (a_1.getD 0 0)
    let N : Tree := br (AluOp.apply (.or 1) [leU rem (ad a1 y), AluOp.apply (.setp .lt 32 false) [ad a0 (ad a1 y), rem]]) (.act (.st (.sp .shared) 4 (win k t + 9600) [p0, sb rem (ad a1 y)]) fun _ => En) En
    br (AluOp.apply (.or 1) [leU rem y, gtU rem (ad a1 y)]) (.act (.st (.sp .shared) 4 (win k t + 9600) [p1, sb rem y]) fun _ => N) N

theorem shfl_top {q s w : Nat} {arg : Nat → Nat} (hq : q < 32) : shflF .idx q 31 31 (offers s w arg) = some (arg (32 * w + 31)) := by
  have h1 : ∀ q < 32, (shflSrc .idx q 31 31).1 = 31 := by decide +kernel
  unfold shflF offers
  simp only [Option.map_some, h1 q hq]
theorem ind_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : ind p = ind q := by unfold ind; split <;> split <;> first | rfl | tauto
theorem ad_sb {x y z : Nat} (h1 : y ≤ x + z) (h2 : x + z < 2 ^ 32) (h3 : y < 2 ^ 32) : ad (sb x y) z = x + z - y := by
  unfold ad sb; rw [a_add, a_sub]; unfold ofInt; omega

theorem sum_above (D : Nat → Nat) (hm : ∀ i, D i ≤ D (i + 1)) (w : Nat) : ∀ n, ((List.range n).map fun i => if w < i then D (i + 1) - D i else 0).sum = D (max n (w + 1)) - D (w + 1)
  | 0 => by rw [show max 0 (w + 1) = w + 1 by omega]; simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_above D hm w n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases h : w < n
    · rw [ite_eq_left h, show max n (w + 1) = n by omega, show max (n + 1) (w + 1) = n + 1 by omega]
      have h1 := hm n
      have h2 : D (w + 1) ≤ D n := monotone_nat_of_le_succ hm h
      omega
    · rw [ite_eq_right h, show max n (w + 1) = w + 1 by omega, show max (n + 1) (w + 1) = w + 1 by omega]; omega

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem adr8069 {q : Nat} (hq : q < 1024) : dis 32 (v8101 k (th h (blk h hρ 0) q)) 0 = 1280 + 8 * q ∧ dis 32 (v418 k (th h (blk h hρ 0) q)) 8192 = 1280 + (8192 + 4 * (q / 32)) ∧ dis 32 (v421 k (th h (blk h hρ 0) q)) 8192 = 1280 + (8192 + 4 * (q % 32)) ∧ v47 k (th h (blk h hρ 0) q) = q % 32 ∧ v48 k (th h (blk h hρ 0) q) = q / 32 := by
  have hv : v2 k (th h (blk h hρ 0) q) = q := th_val h hq
  have e77 : v47 k (th h (blk h hρ 0) q) = q % 32 := by
    rw [v47, hv, a_and, show 31 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have e78 : v48 k (th h (blk h hρ 0) q) = q / 32 := by
    rw [v48, hv, a_shr, Nat.mod_eq_of_lt (by omega)]; change q >>> 5 = _; rw [Nat.shiftRight_eq_div_pow]
  have hw := win0 h _ (rk0 h hρ (q := q))
  refine ⟨?_, ?_, ?_, e77, e78⟩
  · have : v8101 k (th h (blk h hρ 0) q) = 1280 + 8 * q := by
      simp only [v8101, v8099, v50, v1342, hv, hw, a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, show Nat.min (1 % 2 ^ 32) 32 = 1 from rfl]; omega
    rw [this]; exact dis0 (by omega)
  · have : v418 k (th h (blk h hρ 0) q) = 1280 + 4 * (q / 32) := by
      simp only [v418, v50, v417, e78, hw, a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]; omega
    rw [this]; exact (disp (j := 8192) (by omega)).trans (by omega)
  · have : v421 k (th h (blk h hρ 0) q) = 1280 + 4 * (q % 32) := by
      simp only [v421, v50, v419, e77, hw, a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]; omega
    rw [this]; exact (disp (j := 8192) (by omega)).trans (by omega)

/-- The memory with the warps' sums. -/
structure Xs (k : KLaunch) (d : KDecoded) (ρ c : Nat) (CU : Nat → Nat) (rem : Nat) (M : Mem) : Prop extends Mid k d ρ c M where
  warp : ∀ w < 32, Holds4 M c (8192 + 4 * w) (CU (64 * w + 64) - CU (64 * w))
  rem_ : Holds4 M c 8324 rem

theorem sum_phase {n B b p rem : Nat} {M : Mem} {Ts : Nat → Tree} {CU : Nat → Nat} {s1 s2 s3 s4 s5 : Nat} {v1 v2 v3 v4 v5 v6 : Nat → Nat} {Nx : Nat → Nat → Nat → Nat → Nat → Tree} {site : Nat}
    (hm : ∀ a b, a ≤ b → CU a ≤ CU b) (hlt : ∀ n, CU n ≤ 16384) (hrem : rem < 2 ^ 32) (hM : Xh k d ρ (blk h hρ 0) (fun x => CU (x + 1) - CU x) p rem M)
    (hT : ∀ q < 1024, Ts q = sumT (th h (blk h hρ 0) q) s1 s2 s3 s4 s5 (v1 q) (v2 q) (v3 q) (v4 q) (v5 q) (v6 q) (Nx q))
    (hv : ∀ q < 1024, v1 q = ind (q % 32 < 1) ∧ v2 q = ind (q % 32 < 2) ∧ v3 q = ind (q % 32 < 4) ∧ v4 q = ind (q % 32 < 8) ∧ v5 q = ind (q % 32 < 16) ∧ v6 q = ind (¬q % 32 = 31)) (hNx : ∀ q a b c d, ∃ K, Nx q a b c d = .act (.bar site) K)
    (next : ∀ M Ts, Xs k d ρ (blk h hρ 0) CU rem M → (∀ q < 1024, Ts q = (Nx q (CU (2 * q + 1) - CU (2 * q)) (CU (2 * q + 2) - CU (2 * q + 1)) rem (CU (2 * q + 2) - CU (64 * (q / 32)))).next []) → Solo h hρ (B + 46) n (b + 1) M Ts) :
    Solo h hρ (B + 46) (n + 1) b M Ts := by
  classical
  let Te (q : Nat) : Tree := Nx q (CU (2 * q + 1) - CU (2 * q)) (CU (2 * q + 2) - CU (2 * q + 1)) rem (CU (2 * q + 2) - CU (64 * (q / 32)))
  have hTe (q : Nat) : (Te q).halts ∧ (Te q).rests := by obtain ⟨K, e⟩ := hNx q (CU (2 * q + 1) - CU (2 * q)) (CU (2 * q + 2) - CU (2 * q + 1)) rem (CU (2 * q + 2) - CU (64 * (q / 32))); simp only [Te]; rw [e]; exact ⟨rfl, rfl⟩
  let lg (q : Nat) : List Eff := if q % 32 = 31 then [.put (wd (blk h hρ 0) (8192 + 4 * (q / 32))) (CU (2 * q + 2) - CU (64 * (q / 32)))] else []
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : q % 32 = 31 ∧ e = .put (wd (blk h hρ 0) (8192 + 4 * (q / 32))) (CU (2 * q + 2) - CU (64 * (q / 32))) := by
    simp only [lg] at he; split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  refine Solo.phase h hρ (R := fun q l => q % 32 = 31 ∧ l ∈ wd (blk h hρ 0) (8192 + 4 * (q / 32))) (A := fun _ => False) (B := B + 46) (fun q es T => es = lg q ∧ T = Te q)
    hM.toMid (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq]
    have fX (a b c e : Nat) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => q % 32 = 31 ∧ l ∈ wd (blk h hρ 0) (8192 + 4 * (q / 32))) (fun _ => False) [] (0 + 1024 * 0) 0 (Nx q a b c e) := by obtain ⟨K, e⟩ := hNx q a b c e; rw [e]; exact .inl rfl
    refine .inr (.inl ⟨trivial, fun a _ => .inr (.inl ⟨trivial, fun a_1 _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.br' (fun hb => ?_) fun _ => fX _ _ _ _⟩)⟩)
    rw [(hv q hq).2.2.2.2.2, ind_eq, not_not] at hb
    refine Free.st' (st_into h hρ (adr8069 h hρ hq).2.1 (by simp <;> omega) (by simp) (by simp <;> omega) fun i hi l hl => ⟨hb, ?_⟩) fun _ => fX _ _ _ _
    obtain rfl : i = 0 := by simpa using hi
    exact hl
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    have hvl {q : Nat} (hq : q < 32) : (th h (blk h hρ 0) (32 * w + q)).2.val % 32 = q := by rw [show (th h (blk h hρ 0) (32 * w + q)).2.val = 32 * w + q from th_val h (hq0 hq)]; omega
    let K5 (q x5 : Nat) : Tree := br (v6 (32 * w + q)) (.act (.st (.sp .shared) 4 (dis 32 (v418 k (th h (blk h hρ 0) (32 * w + q))) 8192) [x5]) fun _ => Nx (32 * w + q) (CU (2 * (32 * w + q) + 1) - CU (2 * (32 * w + q))) (CU (2 * (32 * w + q) + 2) - CU (2 * (32 * w + q) + 1)) rem x5)
      (Nx (32 * w + q) (CU (2 * (32 * w + q) + 1) - CU (2 * (32 * w + q))) (CU (2 * (32 * w + q) + 2) - CU (2 * (32 * w + q) + 1)) rem x5)
    refine .run (n := B + 45) (fun q es T => es = [] ∧ T = sc s1 1 q (v1 (32 * w + q)) (CU (2 * (32 * w + q) + 2) - CU (2 * (32 * w + q))) fun x1 => sc s2 2 q (v2 (32 * w + q)) x1 fun x2 => sc s3 4 q (v3 (32 * w + q)) x2 fun x3 => sc s4 8 q (v4 (32 * w + q)) x3 fun x4 => sc s5 16 q (v5 (32 * w + q)) x4 (K5 q)) (fun q hq => ?_) fun es Ts' hP => ?_
    · rw [hT _ (hq0 hq)]; unfold sumT
      rw [hvl hq]
      have hq1 := hq0 hq
      simp only [K5]
      generalize 32 * w + q = q' at *
      have m1 := hm (2 * q') (2 * q' + 1) (by omega); have m2 := hm (2 * q' + 1) (2 * q' + 2) (by omega); have m3 := hlt (2 * q' + 2)
      refine Lw.ldS h hρ (n := B + 44) (o := 8 * q') (x := fun i => CU (2 * q' + i + 1) - CU (2 * q' + i)) (adr8069 h hρ hq1).1 (by omega) (by omega) (by omega) (fun i hi => ⟨?_, by have := hlt (2 * q' + i + 1); omega⟩) (fun i hi l hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, id, by simp, fun t' ht' _ hr => ?_⟩, by simp⟩) ?_
      · have := hM.hist (2 * q' + i) (by omega); rwa [show 4 * (2 * q' + i) = 8 * q' + 4 * i by omega] at this
      · exact wd_disj (o := 8 * q' + 4 * i) (o' := 8192 + 4 * (t' / 32)) (by omega) l hl hr.2
      refine Lw.ldS h hρ (n := B + 43) (o := 8324) (x := fun _ => rem) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) (fun i hi => ⟨?_, hrem⟩) (fun i hi l hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, id, by simp, fun t' ht' _ hr => ?_⟩, by simp⟩) (.stop ⟨rfl, ?_⟩ rfl)
      · obtain rfl : i = 0 := by simpa using hi
        exact hM.rem_
      · exact wd_disj (o := 8324 + 4 * i) (o' := 8192 + 4 * (t' / 32)) (by omega) l hl hr.2
      · have e : ad (CU (2 * q' + 1 + 1) - CU (2 * q' + 1)) (CU (2 * q' + 1) - CU (2 * q')) = CU (2 * q' + 2) - CU (2 * q') := by
          rw [show 2 * q' + 1 + 1 = 2 * q' + 2 by omega, ad_eq (by omega)]; omega
        simp only [show List.range 1 = [0] from rfl, show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, e]
    · have h64 : 64 * w = 2 * (32 * w) := by omega
      refine Ww.scan5 (n := B + 40) (D := fun n => CU (2 * n)) (fun a b hab => hm _ _ (by omega)) (fun n => (hlt _).trans_lt (by decide)) (fun q hq => (hP q hq).2) (fun q hq => by beta_reduce; rw [show 2 * (32 * w + q + 1) = 2 * (32 * w + q) + 2 by omega]) (fun q hq => ?_) fun T1 h1 => ?_
      · have := hv _ (hq0 hq); rw [show (32 * w + q) % 32 = q by omega] at this
        exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩
      refine Ww.lanes (P := fun q es T => es = lg q ∧ T = Te q) (n := B + 39) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (hTe _).1
      rw [h1 q hq, (hP q hq).1]
      beta_reduce
      have hq1 := hq0 hq
      have hqw : 2 * (32 * w) = 64 * ((32 * w + q) / 32) := by omega
      simp only [K5]
      rw [hqw, show 2 * (32 * w + q + 1) = 2 * (32 * w + q) + 2 by omega]
      generalize 32 * w + q = q' at *
      rw [(hv q' hq1).2.2.2.2.2]
      have m3 := hlt (2 * q' + 2)
      refine Lw.br' (fun hb => ?_) fun hb => ?_
      · have hb := not_not.1 (ind_eq.1 hb)
        refine Lw.stS h hρ (n := B + 38) (adr8069 h hρ hq1).2.1 (by simp <;> omega) (by simp) (by simp <;> omega) (.stop ⟨?_, rfl⟩ (hTe _).2)
        simp only [lg, hb, ↓reduceIte, List.length_cons, List.length_nil, show List.range (0 + 1) = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero, List.nil_append]
        rw [Nat.mod_eq_of_lt (by omega)]
      · have hb := ind_ne.1 hb
        exact .stop ⟨by simp only [lg]; rw [ite_eq_right hb], rfl⟩ (hTe _).2
  · rw [hP.1]; intro e he
    obtain ⟨_, rfl⟩ := mem he; exact ⟨wd_nodup, fun l hl => wd_own hl⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨h1, rfl⟩ := mem hx; obtain ⟨h2, rfl⟩ := mem hy
      by_cases he : q = q'
      · subst he; exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    refine ⟨⟨site, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' ⟨hM', fun w hw => ?_, hM.rem_.same fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_⟩ fun q hq => ?_⟩
    · rw [(hP q hq).2]; exact hNx _ _ _ _ _
    · have hx : .put (wd (blk h hρ 0) (8192 + 4 * w)) (CU (64 * w + 64) - CU (64 * w)) ∈ es (32 * w + 31) := by
        rw [(hP _ (by omega)).1]; simp only [lg]
        rw [ite_eq_left (by omega), List.mem_singleton, show (32 * w + 31) / 32 = w by omega, show 2 * (32 * w + 31) + 2 = 64 * w + 64 by omega]
      exact fun j hj => hput _ (by omega) _ _ hx j _ (by simp [wd, hj])
    · rw [(hP q hq).1] at hx
      obtain ⟨_, rfl⟩ := mem hx
      exact wd_disj (o := 8324) (o' := 8192 + 4 * (q / 32)) (by omega) l hl hl'
    · rw [hT'' q hq, (hP q hq).2]

/-- What the finder of a round writes. -/
def lgp (c : Nat) (CU : Nat → Nat) (rem : Nat) (pv : Nat → Nat) (x : Nat) : List Eff := if IsBin CU rem x then [.put (wd c 8320) (pv x), .put (wd c 8324) (rem - (CU 2048 - CU (x + 1)))] else []

theorem piv_phase {n B b rem : Nat} {M : Mem} {Ts : Nat → Tree} {CU : Nat → Nat} {c1 c2 : Nat} {v pv : Nat → Nat} {En : Nat → Tree} {site : Nat}
    (hm : ∀ a b, a ≤ b → CU a ≤ CU b) (hlt : ∀ n, CU n ≤ 16384) (h0 : CU 0 = 0) (hr1 : 0 < rem) (hr2 : rem ≤ CU 2048) (hpv : ∀ x < 2048, pv x < 2 ^ 32) (hM : Xs k d ρ (blk h hρ 0) CU rem M)
    (hT : ∀ q < 1024, Ts q = pivT (th h (blk h hρ 0) q) c1 c2 (v q) (pv (2 * q + 1)) (pv (2 * q)) (CU (2 * q + 1) - CU (2 * q)) (CU (2 * q + 2) - CU (2 * q + 1)) rem (CU (2 * q + 2) - CU (64 * (q / 32))) (En q))
    (hv : ∀ q < 1024, v q = ind (q / 32 < q % 32)) (hEn : ∀ q, ∃ K, En q = .act (.bar site) K)
    (next : ∀ M Ts x, Mid k d ρ (blk h hρ 0) M → x < 2048 → IsBin CU rem x → Holds4 M (blk h hρ 0) 8320 (pv x) → Holds4 M (blk h hρ 0) 8324 (rem - (CU 2048 - CU (x + 1))) → (∀ q < 1024, Ts q = (En q).next []) → Solo h hρ (B + 46) n (b + 1) M Ts) :
    Solo h hρ (B + 46) (n + 1) b M Ts := by
  classical
  obtain ⟨x0, hx0, hbin⟩ := bin_exists h0 hr1 hr2
  have hrem : rem < 2 ^ 32 := by have := hlt 2048; omega
  have hEr (q : Nat) : (En q).halts ∧ (En q).rests := by obtain ⟨K, e⟩ := hEn q; rw [e]; exact ⟨rfl, rfl⟩
  let c : Nat := blk h hρ 0
  let lg (q : Nat) : List Eff := lgp c CU rem pv (2 * q + 1) ++ lgp c CU rem pv (2 * q)
  have memp {x : Nat} {e : Eff} (he : e ∈ lgp c CU rem pv x) : x = x0 ∧ (e = .put (wd c 8320) (pv x0) ∨ e = .put (wd c 8324) (rem - (CU 2048 - CU (x0 + 1)))) := by
    unfold lgp at he; split at he
    · obtain rfl := bin_unique hm ‹_› hbin
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      exact ⟨rfl, he⟩
    · cases he
  have mem {q : Nat} {e : Eff} (he : e ∈ lg q) : e = .put (wd c 8320) (pv x0) ∨ e = .put (wd c 8324) (rem - (CU 2048 - CU (x0 + 1))) :=
    (List.mem_append.1 he).elim (fun h => (memp h).2) fun h => (memp h).2
  refine Solo.phase h hρ (R := fun _ l => l ∈ wd (blk h hρ 0) 8320 ∨ l ∈ wd (blk h hρ 0) 8324) (A := fun _ => False) (B := B + 46) (fun q es T => es = lg q ∧ T = En q)
    hM.toMid (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq]
    have fE : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => l ∈ wd (blk h hρ 0) 8320 ∨ l ∈ wd (blk h hρ 0) 8324) (fun _ => False) [] (0 + 1024 * 0) 0 (En q) := by obtain ⟨K, e⟩ := hEn q; rw [e]; exact .inl rfl
    have fS {a b : Nat} {X : Tree} (hX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => l ∈ wd (blk h hρ 0) 8320 ∨ l ∈ wd (blk h hρ 0) 8324) (fun _ => False) [] (0 + 1024 * 0) 0 X) :
        Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => l ∈ wd (blk h hρ 0) 8320 ∨ l ∈ wd (blk h hρ 0) 8324) (fun _ => False) [] (0 + 1024 * 0) 0 (.act (.st (.sp .shared) 4 (win k (th h (blk h hρ 0) q) + 9600) [a, b]) fun _ => X) := by
      refine Free.st' (st_into h hρ (o := 8320) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) fun i hi l hl => ?_) fun _ => hX
      have : i < 2 := hi
      interval_cases i
      · exact .inl hl
      · exact .inr hl
    exact .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => Free.br' (fun _ => fS (Free.br' (fun _ => fS fE) fun _ => fE)) fun _ => Free.br' (fun _ => fS fE) fun _ => fE⟩)⟩)⟩)
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    have hvl {q : Nat} (hq : q < 32) : (th h (blk h hρ 0) (32 * w + q)).2.val % 32 = q := by rw [show (th h (blk h hρ 0) (32 * w + q)).2.val = 32 * w + q from th_val h (hq0 hq)]; omega
    let x5 (q' : Nat) : Nat := CU (2 * q' + 2) - CU (64 * (q' / 32))
    let D (i : Nat) : Nat := CU (64 * i)
    let N2 (q' y : Nat) : Tree := br (AluOp.apply (.or 1) [leU rem (ad (CU (2 * q' + 2) - CU (2 * q' + 1)) y), AluOp.apply (.setp .lt 32 false) [ad (CU (2 * q' + 1) - CU (2 * q')) (ad (CU (2 * q' + 2) - CU (2 * q' + 1)) y), rem]])
      (.act (.st (.sp .shared) 4 (win k (th h (blk h hρ 0) q') + 9600) [pv (2 * q'), sb rem (ad (CU (2 * q' + 2) - CU (2 * q' + 1)) y)]) fun _ => En q') (En q')
    let K2 (q' : Nat) (a a_1 : List Nat) : Tree := (fun y => br (AluOp.apply (.or 1) [leU rem y, gtU rem (ad (CU (2 * q' + 2) - CU (2 * q' + 1)) y)]) (.act (.st (.sp .shared) 4 (win k (th h (blk h hρ 0) q') + 9600) [pv (2 * q' + 1), sb rem y]) fun _ => N2 q' y) (N2 q' y)) (ad (sb (a.getD 0 0) (x5 q')) (a_1.getD 0 0))
    let K1 (q' : Nat) (a : List Nat) : Tree := .act (.coll c2 (x5 q') (shflF .idx (q' % 32) 31 31)) (K2 q' a)
    let ar (t : Nat) : Nat := if w < t % 32 then D (t % 32 + 1) - D (t % 32) else 0
    have hD (n : Nat) : D n ≤ 16384 := hlt _
    refine .run (n := B + 45) (fun q es T => es = [] ∧ T = .act (.coll c1 (ar (32 * w + q)) (reduxF (.add 32) 0)) (K1 (32 * w + q))) (fun q hq => ?_) fun es Ts' hP => ?_
    · rw [hT _ (hq0 hq)]; unfold pivT
      have hq1 := hq0 hq
      have hqw : (32 * w + q) / 32 = w := by omega
      generalize 32 * w + q = q' at *
      rw [hv q' hq1, show (th h (blk h hρ 0) q').2.val = q' from th_val h hq1]
      refine Lw.ldS h hρ (n := B + 44) (x := fun _ => D (q' % 32 + 1) - D (q' % 32)) (adr8069 h hρ hq1).2.2.1 (by simp; omega) (by simp) (by simp <;> omega) (fun i hi => ⟨?_, by have := hD (q' % 32 + 1); omega⟩) (fun i hi l hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, id, by simp, fun t' ht' _ hr => ?_⟩, by simp⟩) (.stop ⟨rfl, ?_⟩ rfl)
      · obtain rfl : i = 0 := by simpa using hi
        have := hM.warp (q' % 32) (by omega)
        simp only [D]; rwa [show 64 * (q' % 32 + 1) = 64 * (q' % 32) + 64 by omega]
      · obtain rfl : i = 0 := by simpa using hi
        rcases hr with hr | hr
        · exact wd_disj (o := 8192 + 4 * (q' % 32) + 4 * 0) (o' := 8320) (by omega) l hl hr
        · exact wd_disj (o := 8192 + 4 * (q' % 32) + 4 * 0) (o' := 8324) (by omega) l hl hr
      · simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero]
        rw [a_sel_ind, hqw]
        have e1 : (if w < q' % 32 then D (q' % 32 + 1) - D (q' % 32) else 0) % 2 ^ 32 = ar q' := Nat.mod_eq_of_lt (by have := hD (q' % 32 + 1); split <;> omega)
        have e2 : (CU (2 * q' + 2) - CU (64 * w)) % 2 ^ 32 = x5 q' := by simp only [x5]; rw [hqw]; exact Nat.mod_eq_of_lt (by have := hlt (2 * q' + 2); omega)
        rw [e1, e2]
        simp only [K1, K2, N2, x5]; rw [hqw]
    refine .coll (n := B + 44) (s := c1) (arg := ar) (f := fun _ => reduxF (.add 32) 0) (K := K1) (x := fun _ => D 32 - D (w + 1)) (fun q hq => (hP q hq).2) (fun q hq => ?_) fun T1 h1 => ?_
    · rw [redux_add]
      have e : ((List.range 32).map fun q => ar (32 * w + q)) = (List.range 32).map fun i => if w < i then D (i + 1) - D i else 0 := List.map_congr_left fun i hi => by
        have := List.mem_range.1 hi; simp only [ar]; rw [show (32 * w + i) % 32 = i by omega]
      rw [e, sum_above D (fun i => hm _ _ (by omega)) w 32, show max 32 (w + 1) = 32 by omega, Nat.mod_eq_of_lt (by have := hD 32; omega)]
    refine .coll (n := B + 43) (s := c2) (arg := x5) (f := fun q => shflF .idx q 31 31) (K := fun q' => K2 q' [D 32 - D (w + 1)]) (x := fun _ => D (w + 1) - D w) (fun q hq => ?_) (fun q hq => ?_) fun T2 h2 => ?_
    · rw [h1 q hq]; simp only [K1]; rw [show (32 * w + q) % 32 = q by omega]
    · rw [shfl_top hq]; simp only [x5, D]; rw [show (32 * w + 31) / 32 = w by omega, show 2 * (32 * w + 31) + 2 = 64 * (w + 1) by omega]
    refine Ww.lanes (P := fun q es T => es = lg q ∧ T = En q) (n := B + 42) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (hEr _).1
    rw [h2 q hq, (hP q hq).1]
    have hq1 := hq0 hq
    have hqw : (32 * w + q) / 32 = w := by omega
    have b1 : 2 * (32 * w + q) + 2 ≤ 64 * (w + 1) := by omega
    have b2 : 64 * w ≤ 2 * (32 * w + q) := by omega
    generalize 32 * w + q = q' at *
    have d1 := hm (64 * w) (2 * q') (by omega); have d2 := hm (2 * q') (2 * q' + 1) (by omega); have d3 := hm (2 * q' + 1) (2 * q' + 2) (by omega); have d4 := hm (2 * q' + 2) (64 * (w + 1)) b1; have d5 := hm (64 * (w + 1)) 2048 (by omega); have d6 := hlt 2048
    have ey : ad (sb (D 32 - D (w + 1)) (x5 q')) (D (w + 1) - D w) = CU 2048 - CU (2 * q' + 2) := by
      simp only [D, x5]; rw [hqw, show 64 * 32 = 2048 by omega, ad_sb (by omega) (by omega) (by omega)]; omega
    have ey2 : ad (CU (2 * q' + 2) - CU (2 * q' + 1)) (CU 2048 - CU (2 * q' + 2)) = CU 2048 - CU (2 * q' + 1) := (ad_eq (by omega)).trans (by omega)
    have ey3 : ad (CU (2 * q' + 1) - CU (2 * q')) (CU 2048 - CU (2 * q' + 1)) = CU 2048 - CU (2 * q') := (ad_eq (by omega)).trans (by omega)
    have ec1 : AluOp.apply (.or 1) [leU rem (CU 2048 - CU (2 * q' + 2)), gtU rem (CU 2048 - CU (2 * q' + 1))] = ind (¬IsBin CU rem (2 * q' + 1)) := by
      rw [leU, c_leu h hρ hrem (by omega), gtU, a_gtu, Nat.mod_eq_of_lt hrem, Nat.mod_eq_of_lt (by omega), c_or1]
      refine ind_iff ?_
      have : IsBin CU rem (2 * q' + 1) ↔ CU 2048 - CU (2 * q' + 2) < rem ∧ rem ≤ CU 2048 - CU (2 * q' + 1) := Iff.rfl
      rw [this]; omega
    have ec2 : AluOp.apply (.or 1) [leU rem (CU 2048 - CU (2 * q' + 1)), AluOp.apply (.setp .lt 32 false) [CU 2048 - CU (2 * q'), rem]] = ind (¬IsBin CU rem (2 * q')) := by
      rw [leU, c_leu h hρ hrem (by omega), c_ltu h hρ (by omega) hrem, c_or1]
      refine ind_iff ?_
      unfold IsBin; omega
    let st1 (x y : Nat) (X : Tree) : Tree := br (ind (¬IsBin CU rem x)) (.act (.st (.sp .shared) 4 (win k (th h (blk h hρ 0) q') + 9600) [pv x, sb rem y]) fun _ => X) X
    have eK : K2 q' [D 32 - D (w + 1)] [D (w + 1) - D w] = st1 (2 * q' + 1) (CU 2048 - CU (2 * q' + 2)) (st1 (2 * q') (CU 2048 - CU (2 * q' + 1)) (En q')) := by
      simp only [K2, N2, st1, List.getD_cons_zero]
      rw [ey, ey2, ey3, ec1, ec2]
    rw [eK]
    have st {es : List Eff} {X : Tree} {n x y : Nat} (hx : x < 2048) (hy : y = CU 2048 - CU (x + 1)) (hX : Lw (fun q => env k d (th h (blk h hρ 0) q)) M (fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (true = true → b ≤ 1 → ¬False) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬(l ∈ wd (blk h hρ 0) 8320 ∨ l ∈ wd (blk h hρ 0) 8324)) q' (fun es T => es = lg q' ∧ T = En q') n (es ++ lgp c CU rem pv x) X) :
        Lw (fun q => env k d (th h (blk h hρ 0) q)) M (fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (true = true → b ≤ 1 → ¬False) ∧ ¬False ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬(l ∈ wd (blk h hρ 0) 8320 ∨ l ∈ wd (blk h hρ 0) 8324)) q' (fun es T => es = lg q' ∧ T = En q') (n + 1) es (br (ind (¬IsBin CU rem x)) (.act (.st (.sp .shared) 4 (win k (th h (blk h hρ 0) q') + 9600) [pv x, sb rem y]) fun _ => X) X) := by
      refine Lw.br' (fun hc => ?_) fun hc => ?_
      · have hc := not_not.1 (ind_eq.1 hc)
        have hsb : sb rem y = rem - (CU 2048 - CU (x + 1)) := by rw [hy]; exact sb_eq (by have := hc.1; omega) hrem
        refine Lw.stS h hρ (o := 8320) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) ?_
        unfold lgp at hX; rw [ite_eq_left hc] at hX
        simpa only [List.length_cons, List.length_nil, show List.range (0 + 1 + 1) = [0, 1] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, Nat.mul_one, Nat.add_zero, hsb, Nat.mod_eq_of_lt (hpv x hx), Nat.mod_eq_of_lt (show rem - (CU 2048 - CU (x + 1)) < 2 ^ 32 by omega)] using hX
      · have hc := ind_ne.1 hc
        unfold lgp at hX; rw [ite_eq_right hc, List.append_nil] at hX
        exact hX.mono (by omega)
    refine st (n := B + 41) (x := 2 * q' + 1) (by omega) rfl (st (n := B + 40) (x := 2 * q') (by omega) rfl (.stop ⟨?_, rfl⟩ (hEr _).2))
    simp only [lg, List.nil_append]
  · rw [hP.1]; intro e he
    rcases mem he with rfl | rfl <;> exact ⟨wd_nodup, fun l hl => wd_own hl⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      rcases mem hx with rfl | rfl <;> rcases mem hy with rfl | rfl
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl (wd_disj (by omega))
      · exact .inl (wd_disj (by omega))
      · exact .inr ⟨rfl, rfl⟩
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    have here {e : Eff} (he : e ∈ lgp c CU rem pv x0) : e ∈ es (x0 / 2) := by
      rw [(hP _ (by omega)).1]
      rcases (by omega : x0 = 2 * (x0 / 2) + 1 ∨ x0 = 2 * (x0 / 2)) with h | h
      · refine List.mem_append_left _ ?_; rwa [← h]
      · refine List.mem_append_right _ ?_; rwa [← h]
    have hl0 : lgp c CU rem pv x0 = [.put (wd c 8320) (pv x0), .put (wd c 8324) (rem - (CU 2048 - CU (x0 + 1)))] := by unfold lgp; rw [ite_eq_left hbin]
    refine ⟨⟨site, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' x0 hM' hx0 hbin (fun j hj => ?_) (fun j hj => ?_) fun q hq => ?_⟩
    · rw [(hP q hq).2]; exact hEn q
    · exact hput _ (by omega) _ _ (here (by rw [hl0]; exact .head _)) j _ (by simp [c, wd, hj])
    · exact hput _ (by omega) _ _ (here (by rw [hl0]; exact .tail _ (.head _))) j _ (by simp [c, wd, hj])
    · rw [hT'' q hq, (hP q hq).2]
end
end Lachesis.TopK

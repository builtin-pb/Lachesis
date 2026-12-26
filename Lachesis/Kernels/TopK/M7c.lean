import Kernels.TopK.M7b

/-! # A radix round: prefix sums and the threshold's digit -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- **A warp's scan**: each lane comes to hold the sum of its own and all lower lanes' numbers, given as differences of `D`. -/
theorem Ww.scan5 {e : Nat → Env Reg Loc} {M : Mem} {rd : Nat → Loc → Prop} {w n s1 s2 s3 s4 s5 : Nat} {Q : (Nat → List Eff) → (Nat → Tree) → Prop} {es : Nat → List Eff} {Ts : Nat → Tree} {v1 v2 v3 v4 v5 x0 : Nat → Nat} {K : Nat → Nat → Tree} {D : Nat → Nat}
    (hD : ∀ m n, m ≤ n → D m ≤ D n) (hlt : ∀ n, D n < 2 ^ 32)
    (hT : ∀ q < 32, Ts (32 * w + q) = sc s1 1 q (v1 q) (x0 q) fun x1 => sc s2 2 q (v2 q) x1 fun x2 => sc s3 4 q (v3 q) x2 fun x3 => sc s4 8 q (v4 q) x3 fun x4 => sc s5 16 q (v5 q) x4 (K q))
    (h0 : ∀ q < 32, x0 q = D (32 * w + q + 1) - D (32 * w + q))
    (hv : ∀ q < 32, v1 q = ind (q < 1) ∧ v2 q = ind (q < 2) ∧ v3 q = ind (q < 4) ∧ v4 q = ind (q < 8) ∧ v5 q = ind (q < 16))
    (h : ∀ Ts', (∀ q < 32, Ts' (32 * w + q) = K q (D (32 * w + q + 1) - D (32 * w))) → Ww e M rd w Q n es Ts') : Ww e M rd w Q (n + 5) es Ts := by
  let P (δ q : Nat) := D (32 * w + q + 1) - D (32 * w + (q + 1 - δ))
  have hP (δ q : Nat) : P δ q < 2 ^ 32 := by have := hlt (32 * w + q + 1); simp only [P]; omega
  have step {δ q : Nat} (hq : q < 32) (hδ : 0 < δ) : (P δ q + if q < δ then 0 else P δ (q - δ)) % 2 ^ 32 = P (2 * δ) q := by
    have a1 := hlt (32 * w + q + 1)
    simp only [P]
    split
    · rw [show q + 1 - δ = 0 by omega, show q + 1 - 2 * δ = 0 by omega]; omega
    · rw [show 32 * w + (q - δ) + 1 = 32 * w + (q + 1 - δ) by omega, show q - δ + 1 - δ = q + 1 - 2 * δ by omega]
      have a2 := hD (32 * w + (q + 1 - δ)) (32 * w + q + 1) (by omega)
      have a3 := hD (32 * w + (q + 1 - 2 * δ)) (32 * w + (q + 1 - δ)) (by omega)
      omega
  have h0' : ∀ q < 32, x0 q = P 1 q := fun q hq => by rw [h0 q hq]; simp only [P]; rw [show q + 1 - 1 = q by omega]
  refine Ww.scan (n := n + 4) (δ := 1) (x := P 1) (by decide) (fun q hq => by rw [hT q hq, h0' q hq]) (fun q hq => (hv q hq).1) (fun q _ => hP _ _) fun T1 h1 => ?_
  refine Ww.scan (n := n + 3) (δ := 2) (x := P 2) (by decide) (fun q hq => by rw [h1 q hq, step hq (by omega)]) (fun q hq => (hv q hq).2.1) (fun q _ => hP _ _) fun T2 h2 => ?_
  refine Ww.scan (n := n + 2) (δ := 4) (x := P 4) (by decide) (fun q hq => by rw [h2 q hq, step hq (by omega)]) (fun q hq => (hv q hq).2.2.1) (fun q _ => hP _ _) fun T3 h3 => ?_
  refine Ww.scan (n := n + 1) (δ := 8) (x := P 8) (by decide) (fun q hq => by rw [h3 q hq, step hq (by omega)]) (fun q hq => (hv q hq).2.2.2.1) (fun q _ => hP _ _) fun T4 h4 => ?_
  refine Ww.scan (n := n) (δ := 16) (x := P 16) (by decide) (fun q hq => by rw [h4 q hq, step hq (by omega)]) (fun q hq => (hv q hq).2.2.2.2) (fun q _ => hP _ _) fun T5 h5 => h T5 fun q hq => ?_
  rw [h5 q hq, step hq (by omega)]; simp only [P, show q + 1 - 2 * 16 = 0 by omega, Nat.add_zero]

attribute [local irreducible] cntD cumD allD
section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

theorem adr1135 {q : Nat} (hq : q < 1024) : dis 32 (v1135 k (th h (blk h hρ 0) q)) 144 = 1280 + (144 + 4 * q) := by
  have hv : (th h (blk h hρ 0) q).2.val = q := th_val h hq
  have e1 : v51 k (th h (blk h hρ 0) q) = 1280 + 16 * q := by
    simp only [v51, v50, v49, v2, a_shl, a_add, win0 h _ (rk0 h hρ), hv, show Nat.min (4 % 2 ^ 32) 32 = 4 from rfl]; omega
  have e2 : v1090 k (th h (blk h hρ 0) q) = 8 * q := by simp only [v1090, v2, a_shl, hv, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl]; omega
  have e3 : v1091 k (th h (blk h hρ 0) q) = 1280 + 8 * q := by rw [v1091, e1, e2]; exact (sb_eq (by omega) (by omega)).trans (by omega)
  have e4 : v1135 k (th h (blk h hρ 0) q) = 1280 + 4 * q := by rw [v1135, e3, s54 h, hv]; exact (sb_eq (by omega) (by omega)).trans (by omega)
  rw [e4]; exact (disp (j := 144) (by omega)).trans (by omega)
theorem adr418' {q : Nat} (hq : q < 1024) : dis 32 (v418 k (th h (blk h hρ 0) q)) 1168 = 1280 + (1168 + 4 * (q / 32)) := by
  simp only [v418, v50, v417, warp48 h hρ hq, win0 h _ (rk0 h hρ), a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]
  rw [show (0 + 1280 + q / 32 * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 = 1280 + 4 * (q / 32) by omega]
  exact (disp (j := 1168) (by omega)).trans (by omega)
theorem adr421' {q : Nat} (hq : q < 1024) : dis 32 (v421 k (th h (blk h hρ 0) q)) 1168 = 1280 + (1168 + 4 * (q % 32)) := by
  simp only [v421, v50, v419, lane47 h hρ hq, win0 h _ (rk0 h hρ), a_shl, a_add, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl]
  rw [show (0 + 1280 + q % 32 * 2 ^ 2 % 2 ^ 32) % 2 ^ 32 = 1280 + 4 * (q % 32) by omega]
  exact (disp (j := 1168) (by omega)).trans (by omega)
theorem v1158_ {q : Nat} (hq : q < 1024) : v1140 k (th h (blk h hρ 0) q) = ind (255 < q) ∧ v1140 k (th h (blk h hρ 0) q) = ind (255 < q) ∧ v1140 k (th h (blk h hρ 0) q) = ind (255 < q) := by
  have hv : (th h (blk h hρ 0) q).2.val = q := th_val h hq
  rw [v1140, v2, hv, a_gtu, Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega)]; exact ⟨rfl, rfl, rfl⟩

noncomputable def log7 (c : Nat) (C : Cand) (s q : Nat) : List Eff := if q % 32 = 31 ∧ q < 256 then [.put (wd c (1168 + 4 * (q / 32))) (cumD C s (q + 1) - cumD C s (32 * (q / 32)))] else []
def dcnt (C : Cand) (s q : Nat) : Nat := if q < 256 then cntD C s q else 0

theorem radix3 {n F N B : Nat} {C : Cand} {S : Rou} {W M : Mem} {Ts : Nat → Tree} (hM : DCount k d ρ (blk h hρ 0) W C (ad S.s 24) M)
    {b : Nat} (hT : ∀ q < 1024, Ts q = (t1544 (th h (blk h hρ 0) q) F N C q S).next [])
    (next : ∀ M Ts, DSum k d ρ (blk h hρ 0) W C (ad S.s 24) M → (∀ q < 1024, Ts q = (t1572 (th h (blk h hρ 0) q) F N C q S (dcnt C (ad S.s 24) q)).next []) → Solo h hρ (B + 46) n (b + 1) M Ts) :
    Solo h hρ (B + 46) (n + 1) b M Ts := by
  classical
  generalize ad S.s 24 = s at *
  have hcl (n : Nat) : cumD C s n < 2 ^ 32 := ((cumD_le C s n).trans (allD_le C)).trans_lt (by decide)
  have rest (q c : Nat) : (t1572 (th h (blk h hρ 0) q) F N C q S c).halts ∧ (t1572 (th h (blk h hρ 0) q) F N C q S c).rests := by unfold t1572 T1572; exact ⟨rfl, rfl⟩
  refine Solo.phaseK h hρ (R := fun q l => q % 32 = 31 ∧ q < 256 ∧ l ∈ wd (blk h hρ 0) (1168 + 4 * (q / 32))) (A := fun _ => False) (B := B + 46)
    (fun q es T => es = log7 (blk h hρ 0) C s q ∧ T = t1572 (th h (blk h hρ 0) q) F N C q S (dcnt C s q)) hM.toKept (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq, t1544_next, (v1158_ h hρ hq).1]
    have fX (c : Nat) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => q % 32 = 31 ∧ q < 256 ∧ l ∈ wd (blk h hρ 0) (1168 + 4 * (q / 32))) (fun _ => False) [] (0 + 1024 * 0) 0 (t1572 (th h (blk h hρ 0) q) F N C q S c) := by
      unfold t1572 T1572; exact .inl rfl
    refine Free.br' (fun h1 => .inr (.inl ⟨trivial, fun a _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.br' (fun hb => ?_) fun _ => fX _⟩)) fun _ => fX _
    have h1160 : v416 k (th h (blk h hρ 0) q) = ind (¬q % 32 = 31) := (lanes_v h hρ hq).2.2.2.2.2
    rw [h1160, ind_eq, not_not] at hb
    refine Free.st' (st_into h hρ (adr418' h hρ hq) (by simp <;> omega) (by simp) (by simp <;> omega) fun i hi l hl => ⟨hb, by have := ind_eq.1 h1; omega, ?_⟩) fun _ => fX _
    obtain rfl : i = 0 := by simpa using hi
    exact hl
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    have hv {q : Nat} (hq : q < 32) : (th h (blk h hρ 0) (32 * w + q)).2.val % 32 = q := by rw [show (th h (blk h hρ 0) (32 * w + q)).2.val = 32 * w + q from th_val h (hq0 hq)]; omega
    by_cases hw8 : 8 ≤ w
    · refine Ww.lanes (P := fun q es T => es = log7 (blk h hρ 0) C s q ∧ T = t1572 (th h (blk h hρ 0) q) F N C q S (dcnt C s q)) (n := B + 45) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (rest _ _).1
      rw [hT _ (hq0 hq), t1544_next, (v1158_ h hρ (hq0 hq)).1, br_pos (ind_ne.2 (by omega))]
      have e : dcnt C s (32 * w + q) = 0 := by unfold dcnt; rw [ite_eq_right (by omega)]
      exact .stop ⟨by unfold log7; rw [ite_eq_right (by omega)], by rw [e]⟩ (rest _ _).2
    · refine .run (n := B + 45) (fun q es T => es = [] ∧ T = sc 3255 1 q (v393 k (th h (blk h hρ 0) (32 * w + q))) (cntD C s (32 * w + q)) fun x1 => sc 3258 2 q (v398 k (th h (blk h hρ 0) (32 * w + q))) x1 fun x2 => sc 3261 4 q (v403 k (th h (blk h hρ 0) (32 * w + q))) x2 fun x3 => sc 3264 8 q (v408 k (th h (blk h hρ 0) (32 * w + q))) x3 fun x4 => sc 3267 16 q (v413 k (th h (blk h hρ 0) (32 * w + q))) x4 fun x5 =>
        br (v416 k (th h (blk h hρ 0) (32 * w + q))) (.act (.st (.sp .shared) 4 (dis 32 (v418 k (th h (blk h hρ 0) (32 * w + q))) 1168) [x5]) fun _ => t1572 (th h (blk h hρ 0) (32 * w + q)) F N C (32 * w + q) S (cntD C s (32 * w + q))) (t1572 (th h (blk h hρ 0) (32 * w + q)) F N C (32 * w + q) S (cntD C s (32 * w + q)))) (fun q hq => ?_) fun es Ts' hP => ?_
      · rw [hT _ (hq0 hq), t1544_next, (v1158_ h hρ (hq0 hq)).1, br_zero (ind_eq.2 (by omega)), hv hq]
        have hq1 := hq0 hq
        have hlt : 32 * w + q < 256 := by omega
        generalize 32 * w + q = q' at *
        refine Lw.ldS h hρ (n := B + 44) (x := fun _ => cntD C s q') (adr1135 h hρ hq1) (by simp; omega) (by simp) (by simp <;> omega) (fun i hi => ⟨?_, by have := cumD_succ C s q'; have := hcl (q' + 1); omega⟩) (fun i hi l hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, id, by simp, fun t' ht' _ hr => ?_⟩, by simp⟩) (.stop ⟨rfl, by simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero]⟩ rfl)
        · obtain rfl : i = 0 := by simpa using hi
          exact hM.hist q' hlt
        · obtain rfl : i = 0 := by simpa using hi
          exact wd_disj (o := 144 + 4 * q' + 4 * 0) (o' := 1168 + 4 * (t' / 32)) (by omega) l hl hr.2.2
      · have hl {q : Nat} (hq : q < 32) := lanes_v h hρ (hq0 hq)
        refine Ww.scan5 (n := B + 40) (D := cumD C s) (x0 := fun q => cntD C s (32 * w + q)) (fun _ _ => cumD_mono C s) hcl (fun q hq => (hP q hq).2) (fun q hq => by have := cumD_succ C s (32 * w + q); omega) (fun q hq => ?_) fun T1 h1 => ?_
        · have := hl hq; rw [show (32 * w + q) % 32 = q by omega] at this
          exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩
        refine Ww.lanes (P := fun q es T => es = log7 (blk h hρ 0) C s q ∧ T = t1572 (th h (blk h hρ 0) q) F N C q S (dcnt C s q)) (n := B + 39) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (rest _ _).1
        rw [h1 q hq, (hP q hq).1]
        have h1160 : v416 k (th h (blk h hρ 0) (32 * w + q)) = ind (¬(32 * w + q) % 32 = 31) := (hl hq).2.2.2.2.2
        have hq1 := hq0 hq
        have hlt : 32 * w + q < 256 := by omega
        have hqw : 32 * w = 32 * ((32 * w + q) / 32) := by omega
        rw [h1160, hqw]
        rw [← hqw]
        have e : dcnt C s (32 * w + q) = cntD C s (32 * w + q) := by unfold dcnt; rw [ite_eq_left hlt]
        have hv5 := hcl (32 * w + q + 1)
        refine Lw.br' (fun hb => ?_) fun hb => ?_
        · have hb := ind_eq.1 hb
          refine Lw.stS h hρ (n := B + 38) (adr418' h hρ hq1) (by simp <;> omega) (by simp) (by simp <;> omega) (.stop ⟨?_, by rw [e]⟩ (rest _ _).2)
          unfold log7
          rw [ite_eq_left ⟨by omega, hlt⟩, ← hqw]
          simp only [List.length_cons, List.length_nil, show List.range (0 + 1) = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero, List.nil_append]
          rw [Nat.mod_eq_of_lt (by omega)]
        · have hb := ind_ne.1 hb
          exact .stop ⟨by unfold log7; rw [ite_eq_right (by omega)], by rw [e]⟩ (rest _ _).2
  · rw [hP.1]; intro e he
    unfold log7 at he; split at he
    · rw [List.mem_singleton.1 he]; exact ⟨wd_nodup, fun l hl => ⟨_, hl⟩⟩
    · cases he
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1, log7] at hx; rw [(hP q' hq').1, log7] at hy
      split at hx
      · split at hy
        · obtain rfl := List.mem_singleton.1 hx; obtain rfl := List.mem_singleton.1 hy
          by_cases he : q = q'
          · subst he; exact .inr ⟨rfl, rfl⟩
          · exact .inl (wd_disj (by omega))
        · cases hy
      · cases hx
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    refine ⟨⟨3273, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' ⟨hM', fun w hw => ?_, hM.zero.same fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_⟩ fun q hq => ?_⟩
    · rw [(hP q hq).2]; unfold t1572 T1572; exact ⟨_, rfl⟩
    · have hx : .put (wd (blk h hρ 0) (1168 + 4 * w)) (cumD C s (32 * w + 32) - cumD C s (32 * w)) ∈ es (32 * w + 31) := by
        rw [(hP _ (by omega)).1, log7, ite_eq_left (by omega), List.mem_singleton, show (32 * w + 31) / 32 = w by omega]
      exact fun j hj => hput _ (by omega) _ _ hx j _ (by simp [wd, hj])
    · rw [(hP q hq).1, log7] at hx
      split at hx
      · rw [List.mem_singleton.1 hx] at hl'
        exact wd_disj (o := 0) (o' := 1168 + 4 * (q / 32)) (by omega) l hl hl'
      · cases hx
    · rw [hT'' q hq, (hP q hq).2]
end
end Lachesis.TopK

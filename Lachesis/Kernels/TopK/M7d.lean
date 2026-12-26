import Kernels.TopK.M7c

/-! # A radix round: the threshold's digit -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- `b` is the digit where the last candidate to be chosen lies. -/
def IsDg (C : Cand) (s m b : Nat) : Prop := allD C - cumD C s (b + 1) < m ∧ m ≤ allD C - cumD C s b
instance (C s m b) : Decidable (IsDg C s m b) := by unfold IsDg; infer_instance
theorem dg_unique {C : Cand} {s m b b' : Nat} (h : IsDg C s m b) (h' : IsDg C s m b') : b = b' := by
  rcases Nat.lt_trichotomy b b' with hb | hb | hb
  · have := cumD_mono C s (show b + 1 ≤ b' from hb); have := h.1; have := h'.2; omega
  · exact hb
  · have := cumD_mono C s (show b' + 1 ≤ b from hb); have := h'.1; have := h.2; omega
theorem dg_exists {C : Cand} {s m : Nat} (h1 : 0 < m) (h2 : m ≤ allD C) : ∃ b < 256, IsDg C s m b := by
  by_contra hn
  push Not at hn
  have : ∀ b ≤ 256, m ≤ allD C - cumD C s b := by
    intro b
    induction b with
    | zero => intro _; rw [cumD_zero]; omega
    | succ b ih =>
      intro hb
      have h3 := ih (by omega)
      by_contra h4
      exact hn b (by omega) ⟨by omega, h3⟩
  have := this 256 le_rfl
  rw [cumD_all C s le_rfl] at this; omega

attribute [local irreducible] cntD cumD allD
section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- The digit found, how many lie above it, how many of its own are still to be chosen. -/
structure DFound (k : KLaunch) (d : KDecoded) (ρ c : Nat) (W : Mem) (C : Cand) (s m b : Nat) (M : Mem) : Prop extends Kept k d ρ c W M where
  dg : b < 256 ∧ IsDg C s m b
  zero : Holds4 M c 0 0
  w0 : Holds4 M c 128 b
  w1 : Holds4 M c 132 (allD C - cumD C s (b + 1))
  w2 : Holds4 M c 136 (m - (allD C - cumD C s (b + 1)))

noncomputable def log8 (c : Nat) (C : Cand) (s m q : Nat) : List Eff :=
  if q < 256 ∧ IsDg C s m q then [.put (wd c 128) q, .put (wd c 132) (allD C - cumD C s (q + 1)), .put (wd c 136) (m - (allD C - cumD C s (q + 1))), .put (wd c 140) 0] else []

theorem redux_lt {s w n : Nat} {D : Nat → Nat} (hD : ∀ i, D i ≤ D (i + 1)) (h0 : D 0 = 0) (hlt : ∀ n, D n < 2 ^ 32) (hn : n ≤ 32) {arg : Nat → Nat} (ha : ∀ q < 32, arg (32 * w + q) = if q < n then D (q + 1) - D q else 0) :
    reduxF (.add 32) 0 (offers s w arg) = some (D n) := by
  rw [redux_add]
  have e : ((List.range 32).map fun q => arg (32 * w + q)) = (List.range 32).map fun i => if i < n then D (i + 1) - D i else 0 := List.map_congr_left fun i hi => ha i (List.mem_range.1 hi)
  rw [e, sum_warps D hD h0 n 32, show min 32 n = n by omega, Nat.mod_eq_of_lt (hlt n)]

theorem radix4 {n F N B : Nat} {C : Cand} {S : Rou} {W M : Mem} {Ts : Nat → Tree} (hR : Rok C S) (hM : DSum k d ρ (blk h hρ 0) W C (ad S.s 24) M)
    {b : Nat} (hT : ∀ q < 1024, Ts q = (t1572 (th h (blk h hρ 0) q) F N C q S (dcnt C (ad S.s 24) q)).next [])
    (next : ∀ M Ts b', DFound k d ρ (blk h hρ 0) W C (ad S.s 24) S.m b' M → (∀ q < 1024, Ts q = (t1612 (th h (blk h hρ 0) q) F N C q S).next []) → Solo h hρ (B + 46) n (b + 1) M Ts) :
    Solo h hρ (B + 46) (n + 1) b M Ts := by
  classical
  generalize ad S.s 24 = s at *
  obtain ⟨dg, hdg, hdg'⟩ := dg_exists (s := s) hR.some hR.left
  have hal := allD_le C
  have hcl' (n : Nat) : cumD C s n ≤ allD C := cumD_le C s n
  have hcl (n : Nat) : cumD C s n < 2 ^ 32 := (hcl' n).trans_lt (by omega)
  have hm := hR.left
  have rest (q : Nat) : (t1612 (th h (blk h hρ 0) q) F N C q S).halts ∧ (t1612 (th h (blk h hρ 0) q) F N C q S).rests := by unfold t1612 T1612; exact ⟨rfl, rfl⟩
  have hmem {q : Nat} {e : Eff} (he : e ∈ log8 (blk h hρ 0) C s S.m q) : q = dg ∧ ∃ i < 4, ∃ v, e = .put (wd (blk h hρ 0) (128 + 4 * i)) v ∧ v = [dg, allD C - cumD C s (dg + 1), S.m - (allD C - cumD C s (dg + 1)), 0].getD i 0 := by
    unfold log8 at he; split at he
    · rename_i hc
      obtain rfl := dg_unique hc.2 hdg'
      refine ⟨rfl, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      exacts [⟨0, by omega, _, rfl, by simp⟩, ⟨1, by omega, _, rfl, by simp⟩, ⟨2, by omega, _, rfl, by simp⟩, ⟨3, by omega, _, rfl, by simp⟩]
    · cases he
  refine Solo.phaseK h hρ (R := fun _ l => ∃ i < 4, l ∈ wd (blk h hρ 0) (128 + 4 * i)) (A := fun _ => False) (B := B + 46)
    (fun q es T => es = log8 (blk h hρ 0) C s S.m q ∧ T = t1612 (th h (blk h hρ 0) q) F N C q S) hM.toKept (fun _ h => h.elim) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq, t1572_next]
    have fX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => ∃ i < 4, l ∈ wd (blk h hρ 0) (128 + 4 * i)) (fun _ => False) [] (0 + 1024 * 0) 0 (t1612 (th h (blk h hρ 0) q) F N C q S) := by
      unfold t1612 T1612; exact .inl rfl
    have fY (c x : Nat) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun l => ∃ i < 4, l ∈ wd (blk h hρ 0) (128 + 4 * i)) (fun _ => False) [] (0 + 1024 * 0) 0 (t1579 (th h (blk h hρ 0) q) F N C q S c x) :=
      .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.sc fun _ => Free.br' (fun _ => Free.st' (st_into h hρ (o := 128) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) fun i hi l hl => ⟨i, hi, hl⟩) fun _ => fX) fun _ => fX⟩)⟩)
    exact Free.br' (fun _ => Free.br' (fun _ => .inr (.inl ⟨trivial, fun _ _ => fY _ _⟩)) fun _ => fY _ _) fun _ => fX
  · have hq0 {q : Nat} (hq : q < 32) : 32 * w + q < 1024 := by omega
    have hv {q : Nat} (hq : q < 32) : (th h (blk h hρ 0) (32 * w + q)).2.val % 32 = q := by rw [show (th h (blk h hρ 0) (32 * w + q)).2.val = 32 * w + q from th_val h (hq0 hq)]; omega
    by_cases hw8 : 8 ≤ w
    · refine Ww.lanes (P := fun q es T => es = log8 (blk h hρ 0) C s S.m q ∧ T = t1612 (th h (blk h hρ 0) q) F N C q S) (n := B + 45) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (rest _).1
      rw [hT _ (hq0 hq), t1572_next, (v1158_ h hρ (hq0 hq)).2.1, br_pos (ind_ne.2 (by omega))]
      exact .stop ⟨by unfold log8; rw [ite_eq_right (by omega)], rfl⟩ (rest _).2
    · let x (t : Nat) : Nat := if t % 32 < 8 then cumD C s (32 * (t % 32) + 32) - cumD C s (32 * (t % 32)) else 0
      have hx (t : Nat) : x t < 2 ^ 32 := by have := hcl (32 * (t % 32) + 32); simp only [x]; split <;> omega
      let D8 (n : Nat) : Nat := cumD C s (32 * n)
      have hD8 (i : Nat) : D8 i ≤ D8 (i + 1) := cumD_mono C s (by omega)
      have h80 : D8 0 = 0 := cumD_zero C s
      let K2 (q' : Nat) (a a_1 : List Nat) : Tree := sc 3288 1 (q' % 32) (v393 k (th h (blk h hρ 0) q')) (dcnt C s q') fun x1 => sc 3291 2 (q' % 32) (v398 k (th h (blk h hρ 0) q')) x1 fun x2 => sc 3294 4 (q' % 32) (v403 k (th h (blk h hρ 0) q')) x2 fun x3 => sc 3297 8 (q' % 32) (v408 k (th h (blk h hρ 0) q')) x3 fun x4 => sc 3300 16 (q' % 32) (v413 k (th h (blk h hρ 0) q')) x4 fun x5 =>
        br (AluOp.apply (.or 1) [leU S.m (sb (a.getD 0 0) (ad (a_1.getD 0 0) x5)), AluOp.apply (.setp .lt 32 false) [ad (sb (a.getD 0 0) (ad (a_1.getD 0 0) x5)) (dcnt C s q'), S.m]])
          (.act (.st (.sp .shared) 4 (win k (th h (blk h hρ 0) q') + 1408) [v2 k (th h (blk h hρ 0) q'), sb (a.getD 0 0) (ad (a_1.getD 0 0) x5), sb S.m (sb (a.getD 0 0) (ad (a_1.getD 0 0) x5)), 0]) fun _ => t1612 (th h (blk h hρ 0) q') F N C q' S) (t1612 (th h (blk h hρ 0) q') F N C q' S)
      let K1 (q' : Nat) (a : List Nat) : Tree := .act (.coll 3287 (if q' % 32 < w then x q' else 0) (reduxF (.add 32) 0)) (K2 q' a)
      refine .run (n := B + 45) (fun q es T => es = [] ∧ T = .act (.coll 3285 (x (32 * w + q)) (reduxF (.add 32) 0)) (K1 (32 * w + q))) (fun q hq => ?_) fun es Ts' hP => ?_
      · rw [hT _ (hq0 hq), t1572_next, (v1158_ h hρ (hq0 hq)).2.1, br_zero (ind_eq.2 (by omega))]
        have hq1 := hq0 hq
        have hqw : (32 * w + q) / 32 = w := by omega
        generalize 32 * w + q = q' at *
        have h1187 : v1187 k (th h (blk h hρ 0) q') = ind (7 < q' % 32) := by rw [v1187, lane47 h hρ hq1, a_gtu, Nat.mod_eq_of_lt (show q' % 32 < 2 ^ 32 by omega)]; rfl
        have h1189 : v423 k (th h (blk h hρ 0) q') = ind (q' % 32 < w) := by rw [v423, lane47 h hρ hq1, warp48 h hρ hq1, hqw]; exact c_ltu h hρ (by omega) (by omega)
        have e (y : Nat) (hy : y = x q') : t1579 (th h (blk h hρ 0) q') F N C q' S (dcnt C s q') y = .act (.coll 3285 (x q') (reduxF (.add 32) 0)) (K1 q') := by
          subst hy
          unfold t1579
          rw [h1189, a_sel_ind, Nat.mod_eq_of_lt (hx q')]
          have : (if q' % 32 < w then x q' else 0) % 2 ^ 32 = if q' % 32 < w then x q' else 0 := Nat.mod_eq_of_lt (by split; exacts [hx q', by omega])
          rw [this, show (th h (blk h hρ 0) q').2.val = q' from th_val h hq1]
        rw [h1187]
        refine Lw.br' (fun hc => ?_) fun hc => ?_
        · have hc := ind_eq.1 hc
          refine Lw.ldS h hρ (n := B + 44) (x := fun _ => cumD C s (32 * (q' % 32) + 32) - cumD C s (32 * (q' % 32))) (adr421' h hρ hq1) (by simp; omega) (by simp) (by simp <;> omega) (fun i hi => ⟨?_, by have := hcl (32 * (q' % 32) + 32); omega⟩) (fun i hi l hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, id, by simp, fun t' ht' _ ⟨j, hj, hr⟩ => ?_⟩, by simp⟩) (.stop ⟨rfl, ?_⟩ rfl)
          · obtain rfl : i = 0 := by simpa using hi
            exact hM.warp (q' % 32) (by omega)
          · obtain rfl : i = 0 := by simpa using hi
            exact wd_disj (o := 1168 + 4 * (q' % 32) + 4 * 0) (o' := 128 + 4 * j) (by omega) l hl hr
          · exact e _ (by simp only [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, x]; rw [ite_eq_left (by omega)])
        · have hc := ind_ne.1 hc
          exact .stop ⟨rfl, e _ (by simp only [x]; rw [ite_eq_right (by omega)])⟩ rfl
      refine .coll (n := B + 44) (s := 3285) (arg := x) (f := fun _ => reduxF (.add 32) 0) (K := K1) (x := fun _ => allD C) (fun q hq => (hP q hq).2) (fun q hq => ?_) fun T1 h1 => ?_
      · rw [redux_lt h hρ (n := 8) hD8 h80 (fun n => hcl _) (by omega) fun q hq => ?_]
        · simp only [D8]; rw [cumD_all C s (by omega)]
        · simp only [x, D8]; rw [show (32 * w + q) % 32 = q by omega]; rfl
      refine .coll (n := B + 43) (s := 3287) (arg := fun t => if t % 32 < w then x t else 0) (f := fun _ => reduxF (.add 32) 0) (K := fun t => K2 t [allD C]) (x := fun _ => cumD C s (32 * w)) (fun q hq => h1 q hq) (fun q hq => ?_) fun T2 h2 => ?_
      · refine redux_lt h hρ (n := w) (D := D8) hD8 h80 (fun n => hcl _) (by omega) fun q hq => ?_
        simp only [x, D8]; rw [show (32 * w + q) % 32 = q by omega]
        split
        · rw [ite_eq_left (by omega)]; rfl
        · rfl
      have hl {q : Nat} (hq : q < 32) := lanes_v h hρ (hq0 hq)
      have hdc {q : Nat} (hq : q < 32) : dcnt C s (32 * w + q) = cntD C s (32 * w + q) := by unfold dcnt; rw [ite_eq_left (by omega)]
      let K3 (q x5 : Nat) : Tree := br (AluOp.apply (.or 1) [leU S.m (sb (allD C) (ad (cumD C s (32 * w)) x5)), AluOp.apply (.setp .lt 32 false) [ad (sb (allD C) (ad (cumD C s (32 * w)) x5)) (dcnt C s (32 * w + q)), S.m]])
          (.act (.st (.sp .shared) 4 (win k (th h (blk h hρ 0) (32 * w + q)) + 1408) [v2 k (th h (blk h hρ 0) (32 * w + q)), sb (allD C) (ad (cumD C s (32 * w)) x5), sb S.m (sb (allD C) (ad (cumD C s (32 * w)) x5)), 0]) fun _ => t1612 (th h (blk h hρ 0) (32 * w + q)) F N C (32 * w + q) S) (t1612 (th h (blk h hρ 0) (32 * w + q)) F N C (32 * w + q) S)
      refine Ww.scan5 (n := B + 38) (s1 := 3288) (s2 := 3291) (s3 := 3294) (s4 := 3297) (s5 := 3300) (D := cumD C s) (K := K3) (x0 := fun q => dcnt C s (32 * w + q)) (v1 := fun q => v393 k (th h (blk h hρ 0) (32 * w + q))) (v2 := fun q => v398 k (th h (blk h hρ 0) (32 * w + q))) (v3 := fun q => v403 k (th h (blk h hρ 0) (32 * w + q))) (v4 := fun q => v408 k (th h (blk h hρ 0) (32 * w + q))) (v5 := fun q => v413 k (th h (blk h hρ 0) (32 * w + q)))
        (fun _ _ => cumD_mono C s) hcl (fun q hq => ?_) (fun q hq => by have := cumD_succ C s (32 * w + q); rw [hdc hq]; omega) (fun q hq => ?_) fun T3 h3 => ?_
      · rw [h2 q hq]; simp only [K2, show (32 * w + q) % 32 = q by omega]; rfl
      · have := hl hq; rw [show (32 * w + q) % 32 = q by omega] at this
        exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩
      refine Ww.lanes (P := fun q es T => es = log8 (blk h hρ 0) C s S.m q ∧ T = t1612 (th h (blk h hρ 0) q) F N C q S) (n := B + 37) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; exact (rest _).1
      rw [h3 q hq, (hP q hq).1]
      simp only [K3]
      have hq1 := hq0 hq
      have hlt : 32 * w + q < 256 := by omega
      have a1 := cumD_succ C s (32 * w + q)
      have a2 := cumD_mono C s (show 32 * w ≤ 32 * w + q + 1 by omega)
      have a3 := hcl' (32 * w + q + 1)
      rw [hdc hq, ad_eq (by omega), show cumD C s (32 * w) + (cumD C s (32 * w + q + 1) - cumD C s (32 * w)) = cumD C s (32 * w + q + 1) by omega, sb_eq (by omega) (by omega), ad_eq (by omega)]
      generalize 32 * w + q = q' at *
      have ec : AluOp.apply (.or 1) [leU S.m (allD C - cumD C s (q' + 1)), AluOp.apply (.setp .lt 32 false) [allD C - cumD C s (q' + 1) + cntD C s q', S.m]] = ind (¬IsDg C s S.m q') := by
        rw [leU, c_leu h hρ (by omega) (by omega), c_ltu h hρ (by omega) (by omega), c_or1]
        unfold ind IsDg; split <;> split <;> first | rfl | omega
      rw [ec]
      refine Lw.br' (fun hb => ?_) fun hb => ?_
      · have hb := not_not.1 (ind_eq.1 hb)
        rw [show v2 k (th h (blk h hρ 0) q') = q' from th_val h hq1, sb_eq (by have := hb.1; omega) (by omega)]
        refine Lw.stS h hρ (n := B + 36) (o := 128) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) (.stop ⟨?_, rfl⟩ (rest _).2)
        unfold log8; rw [ite_eq_left ⟨hlt, hb⟩]
        simp only [List.length_cons, List.length_nil, show List.range (0 + 1 + 1 + 1 + 1) = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, Nat.add_zero, List.nil_append, Nat.zero_mod]
        rw [Nat.mod_eq_of_lt (show q' < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show allD C - cumD C s (q' + 1) < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show S.m - (allD C - cumD C s (q' + 1)) < 2 ^ 32 by omega)]
      · have hb := ind_ne.1 hb
        exact .stop ⟨by unfold log8; rw [ite_eq_right fun h => hb h.2], rfl⟩ (rest _).2
  · rw [hP.1]; intro e he
    obtain ⟨-, i, hi, v, rfl, -⟩ := hmem he
    exact ⟨wd_nodup, fun l hl => ⟨_, hl⟩⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      rw [(hP q hq).1] at hx; rw [(hP q' hq').1] at hy
      obtain ⟨-, i, hi, v, rfl, hv⟩ := hmem hx
      obtain ⟨-, i', hi', v', rfl, hv'⟩ := hmem hy
      by_cases he : i = i'
      · subst he; exact .inr ⟨rfl, hv.trans hv'.symm⟩
      · exact .inl (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    have here {o v : Nat} (hx : .put (wd (blk h hρ 0) o) v ∈ log8 (blk h hρ 0) C s S.m dg) : Holds4 M' (blk h hρ 0) o v := by
      rw [← (hP dg (by omega)).1] at hx
      exact fun j hj => hput _ (by omega) _ _ hx j _ (by simp [wd, hj])
    have hl8 : log8 (blk h hρ 0) C s S.m dg = [.put (wd (blk h hρ 0) 128) dg, .put (wd (blk h hρ 0) 132) (allD C - cumD C s (dg + 1)), .put (wd (blk h hρ 0) 136) (S.m - (allD C - cumD C s (dg + 1))), .put (wd (blk h hρ 0) 140) 0] := by unfold log8; rw [ite_eq_left ⟨hdg, hdg'⟩]
    refine ⟨⟨3313, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' dg ⟨hM', ⟨hdg, hdg'⟩, hM.zero.same fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => ?_, here (by rw [hl8]; simp), here (by rw [hl8]; simp), here (by rw [hl8]; simp)⟩ fun q hq => ?_⟩
    · rw [(hP q hq).2]; unfold t1612 T1612; exact ⟨_, rfl⟩
    · rw [(hP q hq).1] at hx
      obtain ⟨-, i, hi, v, rfl, -⟩ := hmem hx
      exact wd_disj (o := 0) (o' := 128 + 4 * i) (by omega) l hl hl'
    · rw [hT'' q hq, (hP q hq).2]
end
end Lachesis.TopK

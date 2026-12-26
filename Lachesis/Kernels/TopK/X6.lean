import Kernels.TopK.X5

/-! # An exact round, whole -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- The sums of a round's bins. -/
def csum (L : Nat) (Iq : Nat → Prop) [DecidablePred Iq] (dg : Nat → Nat) (n : Nat) : Nat := num L fun i => Iq i ∧ dg i < n
theorem num_mono {L : Nat} {P P' : Nat → Prop} [DecidablePred P] [DecidablePred P'] (h : ∀ i, P i → P' i) : num L P ≤ num L P' := by
  unfold num
  induction List.range L with
  | nil => simp
  | cons i l ih =>
    have := h i
    by_cases h1 : P i <;> by_cases h2 : P' i <;> simp_all [List.filter_cons] <;> omega
section
variable {L : Nat} {Iq : Nat → Prop} [DecidablePred Iq] {dg : Nat → Nat}
theorem csum_mono {a b : Nat} (h : a ≤ b) : csum L Iq dg a ≤ csum L Iq dg b := num_mono fun i ⟨h1, h2⟩ => ⟨h1, by omega⟩
theorem csum_zero : csum L Iq dg 0 = 0 := by
  unfold csum num; rw [List.filter_eq_nil_iff.2 fun i _ => by simp]; rfl
theorem csum_succ (x : Nat) : csum L Iq dg (x + 1) = csum L Iq dg x + num L fun i => Iq i ∧ dg i = x := num_add (fun i => by by_cases hI : Iq i <;> simp only [hI, true_and, false_and, or_self] <;> omega) fun i => by omega
theorem csum_all (h : ∀ i < L, Iq i → dg i < 2048) : csum L Iq dg 2048 = num L Iq := num_congr fun i hi => ⟨fun h => h.1, fun h' => ⟨h', h i hi h'⟩⟩
end

theorem and_mid (r s m : Nat) : r &&& (2 ^ m - 1) * 2 ^ s = r / 2 ^ s % 2 ^ m * 2 ^ s := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : s ≤ i
  · rw [show i - s + s = i by omega]; by_cases h2 : i - s < m <;> simp [h, h2]
  · simp [h]

theorem dis_back {x : Nat} (h : x + 8192 < 2 ^ 64) : dis 64 (x + 8192) (-8192) = x := by
  unfold dis; rw [show ((x + 8192 : Nat) : Int) + -8192 = (x : Int) by push_cast; omega]; exact ofInt_nat (by omega)

/-- Whatever a thread is told on its way. -/
theorem Free.quadA {e : Env Reg Loc} {M0 : Mem} {Inp R' A : Loc → Prop} {E : Nat → Nat → Tree → Tree} (hE : ∀ i K X, Free e M0 Inp R' A [] (0 + 1024 * 0) 0 X → Free e M0 Inp R' A [] (0 + 1024 * 0) 0 (E i K X)) {a i : Nat} {X : Tree}
    (hX : Free e M0 Inp R' A [] (0 + 1024 * 0) 0 X) : Free e M0 Inp R' A [] (0 + 1024 * 0) 0 (TopK.quadA E a i X) :=
  .inr (.inl ⟨trivial, fun _ _ => hE _ _ _ (hE _ _ _ (hE _ _ _ (hE _ _ _ hX)))⟩)
theorem Free.runT {e : Env Reg Loc} {M0 : Mem} {Inp R' A : Loc → Prop} {t : Thread k} {E : Nat → Nat → Tree → Tree} (hE : ∀ i K X, Free e M0 Inp R' A [] (0 + 1024 * 0) 0 X → Free e M0 Inp R' A [] (0 + 1024 * 0) 0 (E i K X)) {c : Ck} {R : Nat → Nat → Nat → Tree} {X : Tree} {w : Nat → Nat}
    (h0 : ∀ i b, R 0 i b = .more) (hR : ∀ m i b, R (m + 1) i b = .tau (TopK.quadA E (dis 64 b (-8192)) i (TopK.quadA E (dis 64 b 0) (i + 4096) (br (w i) X (R m (ad i 8192) (AluOp.apply (.add 64) [b, 16384]))))))
    (hX : Free e M0 Inp R' A [] (0 + 1024 * 0) 0 X) (F : Nat) : Free e M0 Inp R' A [] (0 + 1024 * 0) 0 (TopK.runT t E c (R F) X) := by
  have hL : ∀ m i b, Free e M0 Inp R' A [] (0 + 1024 * 0) 0 (R m i b) := fun m => by
    induction m with
    | zero => intro i b; rw [h0]; trivial
    | succ m ih => intro i b; rw [hR]; exact Free.quadA hE (Free.quadA hE (Free.br' (fun _ => hX) fun _ => ih _ _))
  exact Free.br' (fun _ => Free.br' (fun _ => Free.quadA hE (Free.br' (fun _ => hL _ _ _) fun _ => hX)) fun _ => Free.br' (fun _ => hL _ _ _) fun _ => hX) fun _ => hX

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ
variable {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q L : Nat} {E : Nat → Nat → Tree → Tree} {g : Nat → Nat → List Eff}

/-- **One vector**: a load, four turns. -/
theorem Lw.quadA {c n : Nat} (hM : ∀ l, Given k l → M l = mem0 k d l) (hrd : ∀ l, Given k l → rd q l) (hoff : Off k g) (hL : L = len k ρ)
    (hE : ∀ i < L, ∀ n es X, (∀ x < 2 ^ 32, Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n (es ++ g i x) X) → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + c) es (E i (ske k d ρ i) X))
    {i A : Nat} {l : List Nat} {es : List Eff} {X : Tree} (hi : i + 3 < L) (h4 : i % 4 = 0) (hA : A = sbase k ρ + 2 * i) (hs : Vs g l es) (hl : ∀ j ∈ l, j < i)
    (hX : ∀ es, Vs g (l ++ [i, i + 1, i + 2, i + 3]) es → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es X) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + (4 * c + 1)) es (TopK.quadA E A i X) := by
  rw [show n + (4 * c + 1) = n + c + c + c + c + 1 by ring]
  refine Lw.sco4 h hρ hM (fun l' hl' => ⟨hrd l' hl', fun e he hc => hs.off h hρ hoff e he l' hc hl'⟩) (i := i) (by omega) h4 hA ?_
  have s0 := sco_lt k d ρ i; have s1 := sco_lt k d ρ (i + 1); have s2 := sco_lt k d ρ (i + 2); have s3 := sco_lt k d ρ (i + 3)
  simp only [List.getD_cons_zero, List.getD_cons_succ, (halves s0 s1).1, (halves s0 s1).2, (halves s2 s3).1, (halves s2 s3).2]
  change Lw _ _ _ _ _ _ _ (E i (ske k d ρ i) (E (i + 1) (ske k d ρ (i + 1)) (E (i + 2) (ske k d ρ (i + 2)) (E (i + 3) (ske k d ρ (i + 3)) _))))
  have fr {i' : Nat} (h' : i ≤ i') : i' ∉ l := fun hc => by have := hl i' hc; omega
  refine hE i (by omega) _ _ _ fun x0 hx0 => hE (i + 1) (by omega) _ _ _ fun x1 hx1 => hE (i + 2) (by omega) _ _ _ fun x2 hx2 => hE (i + 3) (by omega) _ _ _ fun x3 hx3 => ?_
  have t0 := hs.step (fr le_rfl) hx0
  have t1 := t0.step (i := i + 1) (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fr (by omega), by omega⟩) hx1
  have t2 := t1.step (i := i + 2) (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨⟨fr (by omega), by omega⟩, by omega⟩) hx2
  have t3 := t2.step (i := i + 3) (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨⟨⟨fr (by omega), by omega⟩, by omega⟩, by omega⟩) hx3
  exact hX _ (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using t3)

theorem ptr2_eq {i : Nat} (hs0 : 0 < stride k) (hi : i < 2 ^ 30) : ptr2 (th h (blk h hρ 0) q) i = (sbase k ρ + 2 * i + 8192) % 2 ^ 64 := by
  have e := (s43 h (th h (blk h hρ 0) q) hs0).1
  rw [show rw_ k (th h (blk h hρ 0) q).1 = ρ from blk_row h hρ 0, v43, a_add64] at e
  unfold ptr2; rw [a_add64, a_add64, a_add64, a_mulWide]; omega

/-- **A thread's way over its vectors**: there are one to four, or none. -/
theorem Lw.runT {c0 n0 F : Nat} (hF : 2 ≤ F) (hq : q < 1024) (hs0 : 0 < stride k) (hM : ∀ l, Given k l → M l = mem0 k d l) (hrd : ∀ l, Given k l → rd q l) (hoff : Off k g) (hL : L = len k ρ) (hL2 : L ≤ 16384)
    (hE : ∀ i < L, ∀ n es X, (∀ x < 2 ^ 32, Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n (es ++ g i x) X) → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + c0) es (E i (ske k d ρ i) X))
    {c : Ck} (hc : c.mm = m4 L ∧ (4 * q < m4 L → c.e = m4 L - 4 * q - 1) ∧ c.f = c.e / 4096) {R : Nat → Nat → Nat → Tree} {X : Tree}
    (hR : ∀ m i b, R (m + 1) i b = .tau (TopK.quadA E (dis 64 b (-8192)) i (TopK.quadA E (dis 64 b 0) (i + 4096) (br (AluOp.apply (.setp .lt 32 false) [ad i 8192, m4 L]) X (R m (ad i 8192) (AluOp.apply (.add 64) [b, 16384]))))))
    (hX : ∀ es, Vs g (vecs L q 0) es → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n0 es X) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n0 + 4 * (4 * c0 + 1) + 2) [] (TopK.runT (th h (blk h hρ 0) q) E c (R F) X) := by
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 + 1 := ⟨F - 2, by omega⟩
  obtain ⟨hmm, he, hf⟩ := hc
  have hv : (th h (blk h hρ 0) q).2.val = q := th_val h hq
  have hb := (h.row57 (th h (blk h hρ 0) q)).1
  rw [show rw_ k (th h (blk h hρ 0) q).1 = ρ from blk_row h hρ 0] at hb
  have hst := (len_le h hρ).1
  have e57 := s57 h (th h (blk h hρ 0) q) hs0
  rw [show rw_ k (th h (blk h hρ 0) q).1 = ρ from blk_row h hρ 0, hv] at e57
  -- a round of the loop
  have pair {n m i : Nat} {l : List Nat} {es : List Eff} (hi : i + 4096 < m4 L) (h4 : i % 4 = 0) (hs : Vs g l es) (hl : ∀ j ∈ l, j < i)
      (hY : ∀ es, Vs g (l ++ [i, i + 1, i + 2, i + 3] ++ [i + 4096, i + 4096 + 1, i + 4096 + 2, i + 4096 + 3]) es → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es (br (ind (i + 8192 < m4 L)) X (R m (i + 8192) ((sbase k ρ + 2 * (i + 8192) + 8192) % 2 ^ 64)))) :
      Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + (4 * c0 + 1) + (4 * c0 + 1) + 1) es (R (m + 1) i ((sbase k ρ + 2 * i + 8192) % 2 ^ 64)) := by
    rw [hR, ad_eq (show i + 8192 < 2 ^ 32 by omega), a_ltu, Nat.mod_eq_of_lt (show i + 8192 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show m4 L < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show sbase k ρ + 2 * i + 8192 < 2 ^ 64 by omega),
      show AluOp.apply (.add 64) [sbase k ρ + 2 * i + 8192, 16384] = (sbase k ρ + 2 * (i + 8192) + 8192) % 2 ^ 64 by rw [a_add64]; omega]
    exact .tau (Lw.quadA h hρ hM hrd hoff hL hE (by omega) h4 (dis_back (by omega)) hs hl fun es' hs' => Lw.quadA h hρ hM hrd hoff hL hE (by omega) (by omega) ((dis0 (by omega)).trans (by omega)) hs' (fun j hj => by
      rcases List.mem_append.1 hj with h' | h'
      · have := hl j h'; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'; omega) hY)
  unfold TopK.runT
  simp only [s54 h, s76 h, hv, hmm, e57]
  rw [a_geu, Nat.mod_eq_of_lt (show 4 * q < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show m4 L < 2 ^ 32 by omega), ptr2_eq h hρ hs0 (by omega), ptr2_eq h hρ hs0 (by omega)]
  by_cases h0 : 4 * q < m4 L
  swap
  · rw [br_pos (w := ind _) (by rw [ind_ne]; omega)]
    exact (hX [] (by rw [vecs_end (by omega)]; exact Vs.nil)).mono (by omega)
  rw [br_zero (w := ind _) (by rw [ind_eq]; omega)]
  have he := he h0
  have ep : AluOp.apply (.and 32) [c.e, 4096] = c.e / 4096 % 2 * 4096 := by rw [a_and, show 4096 = (2 ^ 1 - 1) * 2 ^ 12 from rfl, and_mid]; omega
  have hv0 := vecs_step (L := L) (q := q) (j := 0) (by decide) (by omega)
  rw [show 4 * q + 4096 * 0 = 4 * q by omega] at hv0
  have v1 (hj : 4 * q + 4096 < m4 L) := vecs_step (L := L) (q := q) (j := 1) (by decide) (by omega)
  have v2 (hj : 4 * q + 8192 < m4 L) := vecs_step (L := L) (q := q) (j := 2) (by decide) (by omega)
  have v3 (hj : 4 * q + 12288 < m4 L) := vecs_step (L := L) (q := q) (j := 3) (by decide) (by omega)
  have ve (j : Nat) (hj : ¬4 * q + 4096 * j < m4 L) := vecs_end (L := L) (q := q) (j := j) hj
  have w0 : 4 * q + 3 < L := by omega
  rw [neU, a_ne, ep, a_eq, hf, he]
  have ej : (m4 L - 4 * q - 1) / 4096 < 4 := by omega
  have z : dis 64 ((sbase k ρ + 8 * q) % 2 ^ 64) 0 = sbase k ρ + 2 * (4 * q) := by rw [Nat.mod_eq_of_lt (by omega), dis0 (by omega)]; omega
  have one {n : Nat} {Y : Tree} (hY : ∀ es, Vs g ([] ++ [4 * q, 4 * q + 1, 4 * q + 2, 4 * q + 3]) es → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es Y) := Lw.quadA h hρ hM hrd hoff hL hE (i := 4 * q) (by omega) (by omega) z Vs.nil (by simp) hY
  have after {i : Nat} : ∀ j ∈ [i, i + 1, i + 2, i + 3], j < i + 4096 := by simp
  have after2 {i : Nat} : ∀ j ∈ [i, i + 1, i + 2, i + 3] ++ [i + 4096, i + 4096 + 1, i + 4096 + 2, i + 4096 + 3], j < i + 8192 := by simp
  generalize hj : (m4 L - 4 * q - 1) / 4096 = j at ej ⊢
  rcases j with _ | _ | _ | _ | j
  · rw [br_zero (w := ind _) (by decide)]
    refine (one fun es hs => ?_).mono (n := n0 + (4 * c0 + 1)) (by omega)
    rw [br_pos (w := ind _) (by decide)]
    exact hX es (by rw [hv0, ve 1 (by omega), List.append_nil]; exact hs)
  · rw [br_pos (w := ind _) (by decide), br_zero (w := ind _) (by decide)]
    refine (pair (n := n0) (by omega) (by omega) Vs.nil (by simp) fun es hs => ?_).mono (by omega)
    rw [br_zero (by rw [ind_eq]; omega)]
    exact hX es (by rw [hv0, v1 (by omega), ve 2 (by omega), List.append_nil]; exact hs)
  · rw [br_zero (w := ind _) (by decide)]
    refine (one fun es hs => ?_).mono (n := n0 + (4 * c0 + 1) + (4 * c0 + 1) + 1 + (4 * c0 + 1)) (by omega)
    rw [br_zero (w := ind _) (by decide), Nat.add_comm 4096]
    refine pair (n := n0) (by omega) (by omega) hs after fun es hs => ?_
    rw [br_zero (by rw [ind_eq]; omega)]
    exact hX es (by rw [hv0, v1 (by omega), v2 (by omega), ve 3 (by omega), List.append_nil]; simpa [Nat.add_assoc] using hs)
  · rw [br_pos (w := ind _) (by decide), br_zero (w := ind _) (by decide)]
    refine (pair (n := n0 + (4 * c0 + 1) + (4 * c0 + 1) + 1) (by omega) (by omega) Vs.nil (by simp) fun es hs => ?_).mono (by omega)
    rw [br_pos (by rw [ind_ne]; omega)]
    refine pair (n := n0) (by omega) (by omega) hs after2 fun es hs => ?_
    rw [br_zero (by rw [ind_eq]; omega)]
    exact hX es (by rw [hv0, v1 (by omega), v2 (by omega), v3 (by omega), ve 4 (by omega), List.append_nil]; simpa [Nat.add_assoc] using hs)
  · omega
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- **The scores in question are counted by their digits.** -/
theorem tally_phase {n F B b L p rem : Nat} {M : Mem} {Ts : Nat → Tree} {Iq : Nat → Prop} [DecidablePred Iq] {dg : Nat → Nat} {co ad_ : Nat → Nat → Nat} {R : Nat → Nat → Nat → Nat → Nat → Tree} {Tl En : Nat → Nat → Tree} {site : Nat}
    (hF : 2 ≤ F) (hL : L = len k ρ) (hL2 : L ≤ 16384) (hM : Xh k d ρ (blk h hρ 0) (fun _ => 0) p rem M) (hp : p < 2 ^ 32)
    (hs0 : 0 < stride k) {c : Nat → Ck} (hc : ∀ q < 1024, (c q).mm = m4 L ∧ (4 * q < m4 L → (c q).e = m4 L - 4 * q - 1) ∧ (c q).f = (c q).e / 4096)
    (hT : ∀ q < 1024, Ts q = .act (.ld (.sp .shared) 4 1 (win k (th h (blk h hρ 0) q) + 9600)) fun a => runT (th h (blk h hρ 0) q) (cntT (co (a.getD 0 0)) (ad_ q)) (c q) (R q (a.getD 0 0) F) (Tl q (a.getD 0 0)))
    (hR0 : ∀ q p i b, R q p 0 i b = .more) (hR : ∀ q < 1024, ∀ p m i b, R q p (m + 1) i b = .tau (quadA (cntT (co p) (ad_ q)) (dis 64 b (-8192)) i (quadA (cntT (co p) (ad_ q)) (dis 64 b 0) (i + 4096)
      (br (AluOp.apply (.setp .lt 32 false) [ad i 8192, m4 L]) (Tl q p) (R q p m (ad i 8192) (AluOp.apply (.add 64) [b, 16384]))))))
    (hTl : ∀ q < 1024, ∀ p, Tl q p = if m4 L + q < L then .act (.ld (.sp .global) 2 1 (sbase k ρ + 2 * (m4 L + q))) fun a => cntT (co p) (ad_ q) (m4 L + q) (tk (AluOp.apply (.shl 32) [a.getD 0 0, 16])) (En q p) else En q p)
    (hEn : ∀ q p, ∃ K, En q p = .act (.bar site) K) (had : ∀ q < 1024, ∀ K, ∃ x < 2048, ad_ q K = binA x)
    (hco : ∀ i < L, co p (ske k d ρ i) = ind (¬Iq i)) (hdg : ∀ i < L, ∀ q < 1024, Iq i → ad_ q (ske k d ρ i) = binA (dg i) ∧ dg i < 2048)
    (next : ∀ M Ts, Xh k d ρ (blk h hρ 0) (fun x => num L fun i => Iq i ∧ dg i = x) p rem M → (∀ q < 1024, Ts q = (En q p).next []) → Solo h hρ (B + 46) n (b + 1) M Ts) :
    Solo h hρ (B + 46) (n + 1) b M Ts := by
  classical
  let g := gcnt (blk h hρ 0) Iq dg
  have memg {i x : Nat} {e : Eff} (he : e ∈ g i x) : Iq i ∧ e = .tick (wd (blk h hρ 0) (4 * dg i)) (.alu (.add 32)) 1 x := by
    simp only [g, gcnt] at he; split at he
    · exact ⟨‹_›, List.mem_singleton.1 he⟩
    · cases he
  have hoff : Off k g := fun i x e he l hl => by
    obtain ⟨_, rfl⟩ := memg he
    exact not_given h (ρ := ρ) (wd_own hl)
  have hdg2 : ∀ i < L, Iq i → dg i < 2048 := fun i hi hI => (hdg i hi 0 (by omega) hI).2
  have mem {q : Nat} {es : List Eff} (hq : q < 1024) (hs : Vs g (vis L q) es) {e : Eff} (he : e ∈ es) : ∃ x < 2048, ∃ y, e = .tick (wd (blk h hρ 0) (4 * x)) (.alu (.add 32)) 1 y := by
    obtain ⟨y, _, rfl⟩ := hs
    obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
    obtain ⟨hI, rfl⟩ := memg he
    exact ⟨dg i, hdg2 i ((vis_mem hL2 hq).1 hi).1 hI, _, rfl⟩
  refine Solo.phase h hρ (R := fun _ _ => False) (A := fun l => ∃ x < 2048, l ∈ wd (blk h hρ 0) (4 * x)) (B := B + 46) (fun q es T => (q < 1024 ∧ Vs g (vis L q) es) ∧ T = En q p)
    hM.toMid (fun l ⟨x, _, hl⟩ => ⟨wd_own hl, fun _ _ => id⟩) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP _ => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rw [hT q hq]
    have fE (p : Nat) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ x < 2048, l ∈ wd (blk h hρ 0) (4 * x)) [] (0 + 1024 * 0) 0 (En q p) := by obtain ⟨K, e⟩ := hEn q p; rw [e]; exact .inl rfl
    have fT (p i K : Nat) (X : Tree) (hX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ x < 2048, l ∈ wd (blk h hρ 0) (4 * x)) [] (0 + 1024 * 0) 0 X) :
        Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ x < 2048, l ∈ wd (blk h hρ 0) (4 * x)) [] (0 + 1024 * 0) 0 (cntT (co p) (ad_ q) i K X) := by
      obtain ⟨x, hx, e⟩ := had q hq K
      refine Free.br' (fun _ => .inr (.inl ⟨atom_into h hρ (o := 4 * x) (by rw [e]; unfold binA; omega) (by omega) (by omega) fun l hl => ⟨⟨x, hx, hl⟩, by simp⟩, fun _ _ => hX⟩)) fun _ => hX
    have fTl (p : Nat) : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (fun _ => False) (fun l => ∃ x < 2048, l ∈ wd (blk h hρ 0) (4 * x)) [] (0 + 1024 * 0) 0 (Tl q p) := by
      rw [hTl q hq]; split
      · exact .inr (.inl ⟨trivial, fun _ _ => fT _ _ _ _ (fE p)⟩)
      · exact fE p
    exact .inr (.inl ⟨trivial, fun a _ => Free.runT (E := cntT (co (a.getD 0 0)) (ad_ q)) (fT _) (hR0 q _) (fun m i b => hR q hq _ m i b) (fTl _) F⟩)
  · refine Ww.lanes (P := fun q es T => (q < 1024 ∧ Vs g (vis L q) es) ∧ T = En q p) (n := B + 45) (fun q hq => ?_) fun q es T hT => by rw [hT.2]; obtain ⟨K, e⟩ := hEn q p; rw [e]; exact rfl
    have hq1 : 32 * w + q < 1024 := by omega
    generalize 32 * w + q = q' at *
    rw [hT q' hq1]
    let rd' : Nat → Loc → Prop := fun t l => Rd0 k ρ (blk h hρ 0) l ∧ (true = true → b ≤ 1 → ¬False) ∧ (¬∃ x < 2048, l ∈ wd (blk h hρ 0) (4 * x)) ∧ l ∉ ([] : Fp) ∧ ∀ t' < 1024, t' ≠ t → ¬False
    have hrd (l : Loc) (hl : Given k l) : rd' q' l := ⟨rd0_given h hl, fun _ _ => id, fun ⟨x, _, hl'⟩ => not_given h (ρ := ρ) (wd_own hl') hl, by simp, fun _ _ _ => id⟩
    have hE : ∀ i < L, ∀ n es X, (∀ x < 2 ^ 32, Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd' q' (fun es T => (q' < 1024 ∧ Vs g (vis L q') es) ∧ T = En q' p) n (es ++ g i x) X) →
        Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd' q' (fun es T => (q' < 1024 ∧ Vs g (vis L q') es) ∧ T = En q' p) (n + 1) es (cntT (co p) (ad_ q') i (ske k d ρ i) X) := by
      intro i hi n es X hX
      unfold cntT
      rw [hco i hi]
      refine Lw.br' (fun hc => ?_) fun hc => ?_
      · have hc := not_not.1 (ind_eq.1 hc)
        obtain ⟨e1, e2⟩ := hdg i hi q' hq1 hc
        refine Lw.atomS h hρ (n := n) (o := 4 * dg i) (by rw [e1]; unfold binA; omega) (by omega) (by omega) ⟨0, by decide, hM.hist _ e2⟩ fun x hx => ?_
        have := hX x hx
        simp only [g, gcnt] at this; rwa [ite_eq_left hc] at this
      · have hc := ind_ne.1 hc
        have := hX 0 (by decide)
        simp only [g, gcnt] at this; rw [ite_eq_right hc, List.append_nil] at this
        exact this.mono (by omega)
    have tail (es : List Eff) (hs : Vs g (vecs L q' 0) es) : Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd' q' (fun es T => (q' < 1024 ∧ Vs g (vis L q') es) ∧ T = En q' p) 2 es (Tl q' p) := by
      have hrest : (En q' p).rests := by obtain ⟨K, e⟩ := hEn q' p; rw [e]; exact rfl
      rw [hTl q' hq1]
      by_cases ht : m4 L + q' < L
      · have hv : vis L q' = vecs L q' 0 ++ [m4 L + q'] := by unfold vis; rw [ite_eq_left ht]
        rw [ite_eq_left ht]
        refine Lw.sco1 h hρ (n := 1) hM.given (fun l hl => ⟨hrd l hl, fun e he hc => hs.off h hρ hoff e he l hc hl⟩) (i := m4 L + q') (by omega) rfl ?_
        rw [List.getD_cons_zero, half1 (sco_lt _ _ _ _)]
        refine hE _ ht 0 es _ fun x hx => .stop ⟨⟨hq1, ?_⟩, rfl⟩ hrest
        rw [hv]
        exact hs.step (i := m4 L + q') (fun hm => by obtain ⟨e, _, h1, r, hr, h2⟩ := vecs_mem.1 hm; omega) hx
      · have hv : vis L q' = vecs L q' 0 := by unfold vis; rw [ite_eq_right ht, List.append_nil]
        rw [ite_eq_right ht]
        exact .stop ⟨⟨hq1, by rw [hv]; exact hs⟩, rfl⟩ hrest
    refine Lw.ldS h hρ (n := B + 44) (o := 8320) (x := fun _ => p) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) (fun i hi => ⟨?_, hp⟩) (fun i hi l hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, fun ⟨x, hx, hl'⟩ => ?_, by simp, fun _ _ _ => id⟩, by simp⟩) ?_
    · obtain rfl : i = 0 := by simpa using hi
      exact hM.piv
    · exact wd_disj (o := 8320 + 4 * i) (o' := 4 * x) (by omega) l hl hl'
    · change Lw _ _ rd' _ _ _ _ (runT _ (cntT (co p) (ad_ q')) (c q') (R q' p F) (Tl q' p))
      exact (Lw.runT h hρ (c0 := 1) (n0 := 2) (g := g) (E := cntT (co p) (ad_ q')) hF hq1 hs0 hM.given hrd hoff hL hL2 hE (hc q' hq1) (fun m i b => hR q' hq1 p m i b) fun es hs => tail es hs).mono (m := B + 44) (by omega)
  · intro e he
    obtain ⟨x, _, y, rfl⟩ := mem hP.1.1 hP.1.2 he
    exact ⟨wd_nodup, fun l hl => wd_own hl⟩
  · have ag {q q' : Nat} (hq : q < 1024) (hq' : q' < 1024) {x y} (hx : x ∈ es q) (hy : y ∈ es q') : Agree x y := by
      obtain ⟨b, hb, x, rfl⟩ := mem hq (hP q hq).1.2 hx
      obtain ⟨b', hb', x', rfl⟩ := mem hq' (hP q' hq').1.2 hy
      by_cases he : b = b'
      · exact .inl (by rw [he])
      · exact .inr (wd_disj (by omega))
    exact ⟨fun q hq q' hq' _ x hx y hy => ag hq hq' hx hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => ag hq hq hx hy⟩
  · right
    have keep {o v : Nat} (ho : 8192 ≤ o) (hv : Holds4 M (blk h hρ 0) o v) : Holds4 M' (blk h hρ 0) o v := hv.same fun l hl => hs l fun ⟨q, hq, x, hx, hl'⟩ => by
      obtain ⟨b', hb', x', rfl⟩ := mem hq (hP q hq).1.2 hx
      exact wd_disj (o := o) (o' := 4 * b') (by omega) l hl hl'
    refine ⟨⟨site, fun q hq => ?_⟩, fun Ts'' hT'' => next M' Ts'' ⟨hM', fun x hx => ?_, keep (by omega) hM.piv, keep (by omega) hM.rem_⟩ fun q hq => ?_⟩
    · rw [(hP q hq).2]; exact hEn q p
    · have hle := num_le L fun i => Iq i ∧ dg i = x
      have := settled_ones (n := fun q => ((vis L q).filter fun i => Iq i ∧ dg i = x).length) hf (hM.hist x hx) (fun q hq => ?_) (by rw [num_vis hL2]; omega) (fun q hq y hy => ?_) hs htick
      · rw [num_vis hL2, Nat.zero_add] at this; exact this
      · obtain ⟨y, _, e⟩ := (hP q hq).1.2; rw [e]; exact ticks_cn h hρ
      · obtain ⟨b', hb', x', rfl⟩ := mem hq (hP q hq).1.2 hy
        by_cases he : b' = x
        · exact .inl ⟨_, _, _, by rw [he]⟩
        · exact .inr (wd_disj (by omega))
    · rw [hT'' q hq, (hP q hq).2]

theorem xround {n F B b L p rem : Nat} {M : Mem} {Ts : Nat → Tree} {Iq : Nat → Prop} [DecidablePred Iq] {dg : Nat → Nat} {co : Nat → Nat → Nat} {ha : Nat → Nat} {R : Nat → Nat → Nat → Nat → Nat → Tree} {Tl E1 : Nat → Nat → Tree}
    {N1 : Nat → Nat → Nat → Nat → Nat → Tree} {En : Nat → Tree} {sZ sH sS sF s1 s2 s3 s4 s5 c1 c2 : Nat} {v1 v2 v3 v4 v5 v6 v7 pv : Nat → Nat}
    (hF : 2 ≤ F) (hL : L = len k ρ) (hL2 : L ≤ 16384) (hM : Mid k d ρ (blk h hρ 0) M) (hp : p < 2 ^ 32) (hMp : Holds4 M (blk h hρ 0) 8320 p) (hMr : Holds4 M (blk h hρ 0) 8324 rem)
    (hr1 : 0 < rem) (hr2 : rem ≤ num L Iq) (hdlt : ∀ i < L, Iq i → dg i < 2048)
    (hs0 : 0 < stride k) {c : Nat → Ck} (hc : ∀ q < 1024, (c q).mm = m4 L ∧ (4 * q < m4 L → (c q).e = m4 L - 4 * q - 1) ∧ (c q).f = (c q).e / 4096)
    (hT : ∀ q < 1024, Ts q = .tau (.act (.st (.sp .shared) 4 (1280 + 4 * q) [0]) fun _ => .tau (.act (.st (.sp .shared) 4 (1280 + (4 * q + 4096)) [0]) fun _ => .act (.bar sZ) fun _ =>
      .act (.ld (.sp .shared) 4 1 (win k (th h (blk h hρ 0) q) + 9600)) fun a => runT (th h (blk h hρ 0) q) (cntT (co (a.getD 0 0)) fun K => adr0 (win k (th h (blk h hρ 0) q) + 1280) (ha K)) (c q) (R q (a.getD 0 0) F) (Tl q (a.getD 0 0)))))
    (hR0 : ∀ q p i b, R q p 0 i b = .more) (hR : ∀ q < 1024, ∀ p m i b, R q p (m + 1) i b = .tau (quadA (cntT (co p) fun K => adr0 (win k (th h (blk h hρ 0) q) + 1280) (ha K)) (dis 64 b (-8192)) i (quadA (cntT (co p) fun K => adr0 (win k (th h (blk h hρ 0) q) + 1280) (ha K)) (dis 64 b 0) (i + 4096)
      (br (AluOp.apply (.setp .lt 32 false) [ad i 8192, m4 L]) (Tl q p) (R q p m (ad i 8192) (AluOp.apply (.add 64) [b, 16384]))))))
    (hTl : ∀ q < 1024, ∀ p, Tl q p = if m4 L + q < L then .act (.ld (.sp .global) 2 1 (sbase k ρ + 2 * (m4 L + q))) fun a => cntT (co p) (fun K => adr0 (win k (th h (blk h hρ 0) q) + 1280) (ha K)) (m4 L + q) (tk (AluOp.apply (.shl 32) [a.getD 0 0, 16])) (E1 q p) else E1 q p)
    (hE1 : ∀ q p, ∃ K, E1 q p = .act (.bar sH) K) (hha : ∀ K, ∃ x < 2048, ha K = 4 * x)
    (hco : ∀ i < L, co p (ske k d ρ i) = ind (¬Iq i)) (hdg : ∀ i < L, Iq i → ha (ske k d ρ i) = 4 * dg i)
    (hE1n : ∀ q < 1024, (E1 q p).next [] = sumT (th h (blk h hρ 0) q) s1 s2 s3 s4 s5 (v1 q) (v2 q) (v3 q) (v4 q) (v5 q) (v6 q) (N1 q))
    (hv : ∀ q < 1024, v1 q = ind (q % 32 < 1) ∧ v2 q = ind (q % 32 < 2) ∧ v3 q = ind (q % 32 < 4) ∧ v4 q = ind (q % 32 < 8) ∧ v5 q = ind (q % 32 < 16) ∧ v6 q = ind (¬q % 32 = 31)) (hN1 : ∀ q a b c d, ∃ K, N1 q a b c d = .act (.bar sS) K)
    (hN1n : ∀ q < 1024, ∀ a0 a1 r x5, (N1 q a0 a1 r x5).next [] = pivT (th h (blk h hρ 0) q) c1 c2 (v7 q) (pv (2 * q + 1)) (pv (2 * q)) a0 a1 r x5 (En q)) (hpv : ∀ x < 2048, pv x < 2 ^ 32)
    (hv7 : ∀ q < 1024, v7 q = ind (q / 32 < q % 32)) (hEn : ∀ q, ∃ K, En q = .act (.bar sF) K)
    (next : ∀ M Ts x, Mid k d ρ (blk h hρ 0) M → x < 2048 → IsBin (csum L Iq dg) rem x → Holds4 M (blk h hρ 0) 8320 (pv x) → Holds4 M (blk h hρ 0) 8324 (rem - (num L Iq - csum L Iq dg (x + 1))) → (∀ q < 1024, Ts q = (En q).next []) → Solo h hρ (B + 46) n (b + 4) M Ts) :
    Solo h hρ (B + 46) (n + 4) b M Ts := by
  have hall := csum_all hdlt
  have hlt (n : Nat) : csum L Iq dg n ≤ 16384 := (num_le _ _).trans hL2
  have hr : rem < 2 ^ 32 := by have := num_le L Iq; omega
  have had (q x : Nat) (hx : x < 2048) : adr0 (win k (th h (blk h hρ 0) q) + 1280) (4 * x) = binA x := by
    unfold adr0 binA; rw [win0 h _ (rk0 h hρ), a_add, Nat.mod_eq_of_lt (by omega), dis0 (by omega)]; omega
  refine clear2 h hρ (n := n + 3) (Tn := fun q => .act (.bar sZ) fun _ => _) hM hT (fun q _ => ⟨_, rfl⟩) fun M1 T1 hM1 hz1 hk1 hT1 => ?_
  refine tally_phase h hρ (n := n + 2) (F := F) (Iq := Iq) (dg := dg) (co := co) (ad_ := fun q K => adr0 (win k (th h (blk h hρ 0) q) + 1280) (ha K)) (R := R) (Tl := Tl) (En := E1) hF hL hL2 ⟨hM1, hz1, hk1 _ _ (by omega) hMp, hk1 _ _ (by omega) hMr⟩ hp hs0 hc (fun q hq => hT1 q hq) hR0 hR hTl hE1
    (fun q _ K => by obtain ⟨x, hx, e⟩ := hha K; exact ⟨x, hx, by beta_reduce; rw [e]; exact had q x hx⟩) hco (fun i hi q _ hI => ⟨by beta_reduce; rw [hdg i hi hI]; exact had q _ (hdlt i hi hI), hdlt i hi hI⟩) fun M2 T2 hM2 hT2 => ?_
  refine sum_phase h hρ (n := n + 1) (CU := csum L Iq dg) (Nx := N1) (site := sS) (fun _ _ => csum_mono) hlt hr ⟨hM2.toMid, fun x hx => ?_, hM2.piv, hM2.rem_⟩ (fun q hq => (hT2 q hq).trans (hE1n q hq)) hv hN1 fun M3 T3 hM3 hT3 => ?_
  · have := hM2.hist x hx
    rw [csum_succ, Nat.add_sub_cancel_left]; exact this
  refine piv_phase h hρ (n := n) (CU := csum L Iq dg) (pv := pv) (En := En) (site := sF) (fun _ _ => csum_mono) hlt csum_zero hr1 (by rw [hall]; exact hr2) hpv hM3 (fun q hq => (hT3 q hq).trans (hN1n q hq _ _ _ _)) hv7 hEn fun M4 T4 x hM4 hx hbin h8320 h8324 hT4 => ?_
  rw [hall] at h8324
  exact next M4 T4 x hM4 hx hbin h8320 h8324 hT4
end
end Lachesis.TopK

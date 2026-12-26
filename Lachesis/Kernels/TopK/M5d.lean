import Kernels.TopK.M5c
import Kernels.TopK.Flt

/-! # The scatter's phase -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ
variable {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {q n : Nat} {es : List Eff}

theorem Lw.four {b z L ab thr c0 c1 c2 c3 bt0 bt1 bt2 bt3 u w b0 b1 b2 b3 g : Nat} {tie : Bool} {R : Nat → Nat} {X D : Tree} (hq : q < 1024) (hL : L ≤ 16384) (hg : g < 4) (hb : b = v41 k (th h (blk h hρ 0) q)) (hz : z = win k (th h (blk h hρ 0) q))
    (hbt : tie = true → bt0 = win k (th h (blk h hρ 0) q) + 1280 ∧ bt1 = win k (th h (blk h hρ 0) q) + 1280 ∧ bt2 = win k (th h (blk h hρ 0) q) + 1280 ∧ bt3 = win k (th h (blk h hρ 0) q) + 1280)
    (hc : c0 = ix q (4 * g) ∧ c1 = ix q (4 * g + 1) ∧ c2 = ix q (4 * g + 2) ∧ c3 = ix q (4 * g + 3)) (hu : u = R (2 * g)) (hw : w = R (2 * g + 1))
    (hbn : b0 = loB (key u) ∧ b1 = hiB (key u) ∧ b2 = loB (key w) ∧ b3 = hiB (key w)) (hthr : thr < 4096) (hab : ab ≤ 16384)
    (h0 : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) 0 x) (h1 : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) 128 x) (hes : Sc k ρ (blk h hρ 0) L thr ab tie R q (4 * g) es)
    (hX : ∀ es, Sc k ρ (blk h hρ 0) L thr ab tie R q (4 * g + 4) es → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es X)
    (hD : ∀ m < 16, L ≤ ix q m → ∀ es, Sc k ρ (blk h hρ 0) L thr ab tie R q m es → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es D) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 8) es (four tie b z L ab thr c0 c1 c2 c3 bt0 bt1 bt2 bt3 u w b0 b1 b2 b3 X D) := by
  have kl := key_lt u; have kw := key_lt w
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hbn
  have e0 : loB (key u) = bn R (4 * g) := by rw [loB_eq kl]; unfold bn; rw [ite_eq_left (by omega), hu, show 4 * g / 2 = 2 * g by omega]
  have e1 : hiB (key u) = bn R (4 * g + 1) := by rw [hiB_eq kl]; unfold bn; rw [ite_eq_right (by omega), hu, show (4 * g + 1) / 2 = 2 * g by omega]
  have e2 : loB (key w) = bn R (4 * g + 2) := by rw [loB_eq kw]; unfold bn; rw [ite_eq_left (by omega), hw, show (4 * g + 2) / 2 = 2 * g + 1 by omega]
  have e3 : hiB (key w) = bn R (4 * g + 3) := by rw [hiB_eq kw]; unfold bn; rw [ite_eq_right (by omega), hw, show (4 * g + 3) / 2 = 2 * g + 1 by omega]
  have s0 : AluOp.apply (.shl 32) [u, 16] = sv R (4 * g) := by unfold sv; rw [ite_eq_left (by omega), hu, show 4 * g / 2 = 2 * g by omega]
  have s1 : AluOp.apply (.and 32) [u, 4294901760] = sv R (4 * g + 1) := by unfold sv; rw [ite_eq_right (by omega), hu, show (4 * g + 1) / 2 = 2 * g by omega]
  have s2 : AluOp.apply (.shl 32) [w, 16] = sv R (4 * g + 2) := by unfold sv; rw [ite_eq_left (by omega), hw, show (4 * g + 2) / 2 = 2 * g + 1 by omega]
  have s3 : AluOp.apply (.and 32) [w, 4294901760] = sv R (4 * g + 3) := by unfold sv; rw [ite_eq_right (by omega), hw, show (4 * g + 3) / 2 = 2 * g + 1 by omega]
  unfold TopK.four
  refine Lw.slot h hρ (n := n + 6) hq (by omega) hL hb (fun ht => (hbt ht).1) hz rfl e0 s0 hthr hab h0 h1 hes (fun es hes => ?_) fun hl => (hD _ (by omega) hl _ hes).mono (by omega)
  refine Lw.slot h hρ (n := n + 4) hq (by omega) hL hb (fun ht => (hbt ht).2.1) hz rfl e1 s1 hthr hab h0 h1 hes (fun es hes => ?_) fun hl => (hD _ (by omega) hl _ hes).mono (by omega)
  refine Lw.slot h hρ (n := n + 2) hq (by omega) hL hb (fun ht => (hbt ht).2.2.1) hz rfl e2 s2 hthr hab h0 h1 hes (fun es hes => ?_) fun hl => (hD _ (by omega) hl _ hes).mono (by omega)
  exact Lw.slot h hρ (n := n) hq (by omega) hL hb (fun ht => (hbt ht).2.2.2) hz rfl e3 s3 hthr hab h0 h1 hes hX fun hl => hD _ (by omega) hl _ hes

/-- Another vector's turn. -/
theorem Lw.grp {md u w : Nat} {tie : Bool} {F2 T2 : Nat → Nat → Tree} (hmd : md = 0 ↔ tie = false)
    (hX : Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es (if tie then T2 (key u) (key w) else F2 (key u) (key w))) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 2) es (grp md F2 T2 u w) := by
  refine .pick (cv_some u) fun a ha => .pick (cv_some w) fun b hb => ?_
  simp only [List.getD_cons_zero, key_eq ha, key_eq hb]
  cases tie
  · rw [br_zero (hmd.2 rfl)]; exact hX
  · rw [br_pos fun h => by simpa using hmd.1 h]; exact hX

theorem ixs {q : Nat} (hq : q < 1024) : (v54 k (th h (blk h hρ 0) q) = ix q (4 * 0) ∧ v178 k (th h (blk h hρ 0) q) = ix q (4 * 0 + 1) ∧ v184 k (th h (blk h hρ 0) q) = ix q (4 * 0 + 2) ∧ v190 k (th h (blk h hρ 0) q) = ix q (4 * 0 + 3)) ∧
    (v76 k (th h (blk h hρ 0) q) = ix q (4 * 1) ∧ v85 k (th h (blk h hρ 0) q) = ix q (4 * 1 + 1) ∧ v89 k (th h (blk h hρ 0) q) = ix q (4 * 1 + 2) ∧ v81 k (th h (blk h hρ 0) q) = ix q (4 * 1 + 3)) ∧
    (v96 k (th h (blk h hρ 0) q) = ix q (4 * 2) ∧ v105 k (th h (blk h hρ 0) q) = ix q (4 * 2 + 1) ∧ v109 k (th h (blk h hρ 0) q) = ix q (4 * 2 + 2) ∧ v101 k (th h (blk h hρ 0) q) = ix q (4 * 2 + 3)) ∧
    (v116 k (th h (blk h hρ 0) q) = ix q (4 * 3) ∧ v125 k (th h (blk h hρ 0) q) = ix q (4 * 3 + 1) ∧ v129 k (th h (blk h hρ 0) q) = ix q (4 * 3 + 2) ∧ v121 k (th h (blk h hρ 0) q) = ix q (4 * 3 + 3)) := by
  have hv : (th h (blk h hρ 0) q).2.val = q := th_val h hq
  obtain ⟨a1, a2, a3, a0⟩ := s385 h hρ hq
  have b1 : v76 k (th h (blk h hρ 0) q) = 4096 + 4 * q := by rw [s76 h, hv]
  have b2 : v96 k (th h (blk h hρ 0) q) = 4 * q + 8192 := by rw [s96 h, hv]
  have b3 : v116 k (th h (blk h hρ 0) q) = 12288 + 4 * q := by rw [s116 h, hv]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [a0]; unfold ix; omega
  · rw [a1]; unfold ix; omega
  · rw [a2]; unfold ix; omega
  · rw [a3]; unfold ix; omega
  · rw [b1]; unfold ix; omega
  · rw [v85, a_add, b1]; unfold ix; omega
  · rw [v89, a_add, b1]; unfold ix; omega
  · rw [v81, a_add, b1]; unfold ix; omega
  · rw [b2]; unfold ix; omega
  · rw [v105, a_add, b1]; unfold ix; omega
  · rw [v109, a_add, b1]; unfold ix; omega
  · rw [v101, a_add, b1]; unfold ix; omega
  · rw [b3]; unfold ix; omega
  · rw [v125, a_add, b1]; unfold ix; omega
  · rw [v129, a_add, b1]; unfold ix; omega
  · rw [v121, a_add, b1]; unfold ix; omega

/-- **A thread's scatter**, from its first score to its last. -/
theorem Lw.scat {tie : Bool} {F L thr ab hb tot : Nat} {R : Nat → Nat} (hq : q < 1024) (hL : L ≤ 16384) (hthr : thr < 4096) (hab : ab ≤ 16384) (htot : gtU tot 2048 = 0 ↔ tie = false)
    (h0 : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) 0 x) (h1 : ∃ x < 2 ^ 32, Holds4 M (blk h hρ 0) 128 x)
    (hQ : ∀ m ≤ 16, (m = 16 ∨ L ≤ ix q m) → ∀ es, Sc k ρ (blk h hρ 0) L thr ab tie R q m es → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n es (T1327 (t := th h (blk h hρ 0) q) F ab hb tot)) :
    Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q (n + 38) [] (scat (t := th h (blk h hρ 0) q) tie ⟨F, L, R⟩ thr ab hb tot) := by
  have hD {n'} (hn : n ≤ n') : ∀ m < 16, L ≤ ix q m → ∀ es, Sc k ρ (blk h hρ 0) L thr ab tie R q m es → Lw (fun q => env k d (th h (blk h hρ 0) q)) M rd q Q n' es (T1327 (t := th h (blk h hρ 0) q) F ab hb tot) := fun m hm hl es hes => (hQ m (by omega) (.inr hl) es hes).mono hn
  obtain ⟨i0, i1, i2, i3⟩ := ixs h hρ hq
  refine Lw.four h hρ (g := 0) (n := n + 30) (R := R) hq hL (by omega) rfl rfl (fun ht => by subst ht; exact ⟨rfl, rfl, rfl, rfl⟩) i0 rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hthr hab h0 h1 ⟨fun i hi => by omega, fun _ => 0, fun _ => Nat.two_pow_pos 32, rfl⟩ (fun es hes => ?_) (hD (by omega))
  rw [T706_eq]
  refine Lw.grp h hρ (n := n + 28) htot ?_
  cases tie
  · rw [ite_eq_right (by decide)]
    refine Lw.four h hρ (g := 1) (n := n + 20) (R := R) hq hL (by omega) rfl rfl (fun ht => by cases ht) i1 rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hthr hab h0 h1 hes (fun es hes => ?_) (hD (by omega))
    rw [T913_eq]
    refine Lw.grp h hρ (n := n + 18) htot ?_
    rw [ite_eq_right (by decide)]
    refine Lw.four h hρ (g := 2) (n := n + 10) (R := R) hq hL (by omega) rfl rfl (fun ht => by cases ht) i2 rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hthr hab h0 h1 hes (fun es hes => ?_) (hD (by omega))
    rw [T1120_eq]
    refine Lw.grp h hρ (n := n + 8) htot ?_
    rw [ite_eq_right (by decide)]
    exact Lw.four h hρ (g := 3) (n := n) (R := R) hq hL (by omega) rfl rfl (fun ht => by cases ht) i3 rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hthr hab h0 h1 hes (fun es hes => hQ 16 (by omega) (.inl rfl) es hes) (hD (by omega))
  · rw [ite_eq_left rfl]
    refine Lw.four h hρ (g := 1) (n := n + 20) (R := R) hq hL (by omega) rfl rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) i1 rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hthr hab h0 h1 hes (fun es hes => ?_) (hD (by omega))
    rw [T913_eq]
    refine Lw.grp h hρ (n := n + 18) htot ?_
    rw [ite_eq_left rfl]
    refine Lw.four h hρ (g := 2) (n := n + 10) (R := R) hq hL (by omega) rfl rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) i2 rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hthr hab h0 h1 hes (fun es hes => ?_) (hD (by omega))
    rw [T1120_eq]
    refine Lw.grp h hρ (n := n + 8) htot ?_
    rw [ite_eq_left rfl]
    exact Lw.four h hρ (g := 3) (n := n) (R := R) hq hL (by omega) rfl rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) i3 rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hthr hab h0 h1 hes (fun es hes => hQ 16 (by omega) (.inl rfl) es hes) (hD (by omega))

/-! ## Whatever a thread is told -/

/-- Where the scatter stores: the row's output, the ties. -/
def Sct (k : KLaunch) (ρ c : Nat) (l : Loc) : Prop := Mine k ρ l ∨ ∃ o, 288 ≤ o ∧ o + 4 ≤ 16672 ∧ l ∈ wd c o
/-- The two counters. -/
def Two (c : Nat) (l : Loc) : Prop := l ∈ wd c 0 ∨ l ∈ wd c 128

theorem Free.outS {q b c g : Nat} {X : Tree} (hb : b = v41 k (th h (blk h hρ 0) q)) (hX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 X) :
    Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 (TopK.outS b c g X) := by
  refine Free.br' (fun hg => Free.st' ?_ fun _ => hX) fun _ => hX
  rw [gtU, a_gtu, show 2047 % 2 ^ 32 = 2047 from rfl, ind_eq] at hg
  have e : AluOp.apply (.mulWide 32 false) [g, 4] = AluOp.apply (.mulWide 32 false) [g % 2 ^ 32, 4] := by rw [a_mulWide, a_mulWide, Nat.mod_mod]
  intro fps he fp hf l hl
  rw [e, out_adr h hρ hb (by omega), show [c].length = 1 from rfl, out_elems h _ hρ (show g % 2 ^ 32 < 2048 by omega) rfl] at he
  cases he
  rw [List.mem_singleton.1 hf] at hl
  exact .inl (outw_mine h hρ (by omega) l hl)

theorem Free.tieS {q b c v x : Nat} {X : Tree} (hb : b = win k (th h (blk h hρ 0) q) + 1280) (hX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 X) :
    Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 (TopK.tieS b c v x X) := by
  refine Free.br' (fun hg => Free.st' ?_ fun _ => hX) fun _ => hX
  rw [gtU, a_gtu, show 2047 % 2 ^ 32 = 2047 from rfl, ind_eq] at hg
  have e : AluOp.apply (.shl 32) [x, 3] = AluOp.apply (.shl 32) [x % 2 ^ 32, 3] := by rw [a_shl, a_shl, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl]; omega
  rw [e]
  refine st_into h hρ (o := 288 + 8 * (x % 2 ^ 32)) (tie_adr h hρ hb (by omega)) (by simp; omega) (by simp) (by simp <;> omega) fun i hi l hl => .inr ⟨_, ?_, ?_, hl⟩
  · omega
  · have : i < 2 := hi
    omega

theorem Free.slot {q b bt z L c bn' v thr ab : Nat} {tie : Bool} {X D : Tree} (hb : b = v41 k (th h (blk h hρ 0) q)) (hbt : tie = true → bt = win k (th h (blk h hρ 0) q) + 1280) (hz : z = win k (th h (blk h hρ 0) q))
    (hX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 X) (hD : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 D) :
    Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 (slotT (tied tie b bt c v ab) b z L c bn' thr X D) := by
  have hz' : z = 0 := by rw [hz, win0 h _ (rk0 h hρ)]
  subst hz'
  refine Free.br' (fun _ => Free.br' (fun _ => Free.br' (fun _ => ?_) fun _ => hX) fun _ => ?_) fun _ => hD
  · refine .inr (.inl ⟨atom_into h hρ (o := 128) (by omega) (by omega) (by omega) fun l hl => ⟨.inr hl, by simp⟩, fun _ _ => ?_⟩)
    cases tie
    · exact Free.outS h hρ hb hX
    · exact Free.tieS h hρ (hbt rfl) hX
  · exact .inr (.inl ⟨atom_into h hρ (o := 0) (by omega) (by omega) (by omega) fun l hl => ⟨.inl hl, by simp⟩, fun _ _ => Free.outS h hρ hb hX⟩)

theorem Free.four {q b z L ab thr c0 c1 c2 c3 bt0 bt1 bt2 bt3 u w b0 b1 b2 b3 : Nat} {tie : Bool} {X D : Tree} (hb : b = v41 k (th h (blk h hρ 0) q)) (hz : z = win k (th h (blk h hρ 0) q))
    (hbt : tie = true → bt0 = win k (th h (blk h hρ 0) q) + 1280 ∧ bt1 = win k (th h (blk h hρ 0) q) + 1280 ∧ bt2 = win k (th h (blk h hρ 0) q) + 1280 ∧ bt3 = win k (th h (blk h hρ 0) q) + 1280)
    (hX : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 X) (hD : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 D) :
    Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 (TopK.four tie b z L ab thr c0 c1 c2 c3 bt0 bt1 bt2 bt3 u w b0 b1 b2 b3 X D) :=
  Free.slot h hρ hb (fun ht => (hbt ht).1) hz (Free.slot h hρ hb (fun ht => (hbt ht).2.1) hz (Free.slot h hρ hb (fun ht => (hbt ht).2.2.1) hz (Free.slot h hρ hb (fun ht => (hbt ht).2.2.2) hz hX hD) hD) hD) hD

theorem Free.grp {q md u w : Nat} {F2 T2 : Nat → Nat → Tree} (h1 : ∀ K K', Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 (F2 K K')) (h2 : ∀ K K', Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 (T2 K K')) :
    Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 (TopK.grp md F2 T2 u w) :=
  .inr (.inl ⟨trivial, fun _ _ => .inr (.inl ⟨trivial, fun _ _ => Free.br' (fun _ => h1 _ _) fun _ => h2 _ _⟩)⟩)

attribute [local irreducible] Free in
theorem Free.scat {q F L thr ab hb tot : Nat} {tie : Bool} {R : Nat → Nat} :
    Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 (scat (t := th h (blk h hρ 0) q) tie ⟨F, L, R⟩ thr ab hb tot) := by
  have hD : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 (T1327 (t := th h (blk h hρ 0) q) F ab hb tot) := by
    have := id1327 (k := k) (t := th h (blk h hρ 0) q) (e := env k d (th h (blk h hρ 0) q)) F ab hb tot
    exact this (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0
  have f1120 : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 (T1120 (t := th h (blk h hρ 0) q) F L (R 7) (R 6) thr ab hb tot) := by
    rw [T1120_eq]
    exact Free.grp h hρ (fun _ _ => Free.four h hρ rfl rfl (fun ht => by cases ht) hD hD) fun _ _ => Free.four h hρ rfl rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) hD hD
  have f913 : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 (T913 (t := th h (blk h hρ 0) q) F L (R 5) (R 4) (R 7) (R 6) thr ab hb tot) := by
    rw [T913_eq]
    exact Free.grp h hρ (fun _ _ => Free.four h hρ rfl rfl (fun ht => by cases ht) f1120 hD) fun _ _ => Free.four h hρ rfl rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) f1120 hD
  have f706 : Free (env k d (th h (blk h hρ 0) q)) (mem0 k d) (Given k) (Sct k ρ (blk h hρ 0)) (Two (blk h hρ 0)) [] (0 + 1024 * 0) 0 (T706 (t := th h (blk h hρ 0) q) F L (R 3) (R 2) (R 5) (R 4) (R 7) (R 6) thr ab hb tot) := by
    rw [T706_eq]
    exact Free.grp h hρ (fun _ _ => Free.four h hρ rfl rfl (fun ht => by cases ht) f913 hD) fun _ _ => Free.four h hρ rfl rfl (fun _ => ⟨rfl, rfl, rfl, rfl⟩) f913 hD
  exact Free.four h hρ rfl rfl (fun ht => by subst ht; exact ⟨rfl, rfl, rfl, rfl⟩) f706 hD

/-- The ties, with their indices, in shared memory. -/
structure Tied (k : KLaunch) (d : KDecoded) (ρ c a n : Nat) (I V : Nat → Nat) (M : Mem) : Prop extends Mid k d ρ c M where
  idx : ∀ j < n, Holds4 M c (288 + 8 * j) (I j) ∧ Holds4 M c (288 + 8 * j + 4) (V j)
  small : ∀ j < n, I j < 16384 ∧ V j < 2 ^ 32
  num : ∀ j < n, Num (V j)
  sign : ∀ i < n, ∀ j < n, sco k d ρ (I i) < 32768 ↔ sco k d ρ (I j) < 32768
  lead : ∃ f, Lead k d ρ a f M ∧ Ties k d ρ a n f I V

theorem min_eq {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : AluOp.apply (.min 32 false) [x, y] = min x y := by
  simp only [AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, decide_eq_true_eq]
  split <;> omega

theorem Sc.own {c L thr ab : Nat} {tie : Bool} {R : Nat → Nat} {q m : Nat} {es : List Eff} (hs : Sc k ρ c L thr ab tie R q m es) : ∀ e ∈ es, Wordy e ∧ ∀ l ∈ e.locs, Own0 k ρ c l := fun e he => by
  obtain ⟨h1, x, h2, rfl⟩ := hs
  obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
  have wo {o : Nat} : (wd c o).Nodup ∧ ∀ l ∈ wd c o, Own0 k ρ c l := ⟨wd_nodup, fun l hl => wd_own hl⟩
  have ou {g : Nat} (hg : g < 2048) : (outw k ρ g).Nodup ∧ ∀ l ∈ outw k ρ g, Own0 k ρ c l := ⟨outw_nodup h hρ hg, fun l hl => .inr (outw_mine h hρ hg l hl)⟩
  unfold ev at he
  split at he
  · rcases List.mem_cons.1 he with rfl | he
    · exact wo
    · split at he
      · rw [List.mem_singleton.1 he]; exact ou ‹_›
      · cases he
  · split at he
    · rcases List.mem_cons.1 he with rfl | he
      · exact wo
      · split at he <;> split at he
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> exact wo
        · cases he
        · rw [List.mem_singleton.1 he]; exact ou ‹_›
        · cases he
    · cases he

omit h hρ in
theorem T1327_shape {t : Thread k} (F ab hb : Nat) {tot : Nat} (ht : tot < 2 ^ 32) : (2048 < tot → ∃ K, T1327 (t := t) F ab hb tot = .act (.bar 3029) K) ∧ (tot ≤ 2048 → T1327 (t := t) F ab hb tot = .done) := by
  have e : AluOp.apply (.setp .lt 32 false) [tot, 2049] = ind (tot < 2049) := by rw [a_ltu, Nat.mod_eq_of_lt ht, show 2049 % 2 ^ 32 = 2049 from rfl]
  unfold T1327
  rw [e]
  exact ⟨fun h' => by rw [br_zero (ind_eq.2 (by omega))]; exact ⟨_, rfl⟩, fun h' => by rw [br_pos (ind_ne.2 (by omega))]; rfl⟩

attribute [local irreducible] T1327
omit h hρ in
theorem T1327_rests {t : Thread k} (F ab hb : Nat) {tot : Nat} (ht : tot < 2 ^ 32) : (T1327 (t := t) F ab hb tot).rests := by
  obtain ⟨h1, h2⟩ := T1327_shape (t := t) F ab hb ht
  by_cases h' : 2048 < tot
  · obtain ⟨K, e⟩ := h1 h'; rw [e]; exact rfl
  · rw [h2 (by omega)]; exact trivial
omit h hρ in
theorem T1327_halts {t : Thread k} (F ab hb : Nat) {tot : Nat} (ht : tot < 2 ^ 32) : (T1327 (t := t) F ab hb tot).halts := by
  obtain ⟨h1, h2⟩ := T1327_shape (t := t) F ab hb ht
  by_cases h' : 2048 < tot
  · obtain ⟨K, e⟩ := h1 h'; rw [e]; exact rfl
  · rw [h2 (by omega)]; exact trivial

theorem mid5_flat {n F B L b : Nat} {M : Mem} {Ts : Nat → Tree} {R : Nat → Nat → Nat} (hL : L ≤ 16384) (hL3 : L = len k ρ) (hR0 : ∀ q < 1024, Halves k d ρ L q (R q)) (hM : Found k d ρ (blk h hρ 0) L R b M) (hb : hst R L b ≤ 2048)
    (hT : ∀ q < 1024, Ts q = (T534' (t := th h (blk h hρ 0) q) ⟨F, L, R q⟩).next [])
    (tied : 2048 < hst R L b + (L - cum R L (b + 1)) → ∀ M Ts I V, Tied k d ρ (blk h hρ 0) (L - cum R L (b + 1)) (hst R L b) I V M → (∀ q < 1024, Ts q = (T1327 (t := th h (blk h hρ 0) q) F (L - cum R L (b + 1)) (hst R L b) (hst R L b + (L - cum R L (b + 1)))).next []) → Solo h hρ (B + 46) n 5 M Ts) :
    Solo h hρ (B + 46) (n + 1) 4 M Ts := by
  obtain ⟨hb4, hthr⟩ := hM.thr
  have hsm := hthr.1
  let tie := decide (2048 < hst R L b + (L - cum R L (b + 1)))
  have e1 : ad (hst R L b) (L - cum R L (b + 1)) = hst R L b + (L - cum R L (b + 1)) := ad_eq (by omega)
  have htot : gtU (hst R L b + (L - cum R L (b + 1))) 2048 = 0 ↔ tie = false := by
    rw [gtU, a_gtu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ind_eq]; simp [tie]
  -- the words of the finder decide the way
  have way (q : Nat) (a : List Nat) (ha : a = [b, L - cum R L (b + 1), hst R L b, 0]) :
      br (gtU (AluOp.apply (.min 32 false) [a.getD 2 0, ad (a.getD 2 0) (a.getD 1 0)]) 2048)
        (br (gtU (ad (a.getD 2 0) (a.getD 1 0)) 2048) (scat (t := th h (blk h hρ 0) q) false ⟨F, L, R q⟩ (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (ad (a.getD 2 0) (a.getD 1 0))) (scat (t := th h (blk h hρ 0) q) true ⟨F, L, R q⟩ (a.getD 0 0) (a.getD 1 0) (a.getD 2 0) (ad (a.getD 2 0) (a.getD 1 0))))
        (cold (t := th h (blk h hρ 0) q) F L) = scat (t := th h (blk h hρ 0) q) tie ⟨F, L, R q⟩ b (L - cum R L (b + 1)) (hst R L b) (hst R L b + (L - cum R L (b + 1))) := by
    subst ha
    simp only [List.getD_cons_zero, List.getD_cons_succ, e1]
    rw [min_eq h hρ (by omega) (by omega), br_zero (w := gtU (min _ _) 2048) (by rw [gtU, a_gtu, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ind_eq]; omega)]
    cases ht : tie
    · rw [br_zero (htot.2 ht)]
    · rw [br_pos fun h => by rw [htot.1 h] at ht; cases ht]
  let T' (q : Nat) := T1327 (t := th h (blk h hρ 0) q) F (L - cum R L (b + 1)) (hst R L b) (hst R L b + (L - cum R L (b + 1)))
  have hR : ∀ q, (T' q).rests := fun q => T1327_rests (t := th h (blk h hρ 0) q) F (L - cum R L (b + 1)) (hst R L b) (tot := hst R L b + (L - cum R L (b + 1))) (by omega)
  have hH : ∀ q, (T' q).halts := fun q => T1327_halts (t := th h (blk h hρ 0) q) F (L - cum R L (b + 1)) (hst R L b) (tot := hst R L b + (L - cum R L (b + 1))) (by omega)
  have shape (q : Nat) := T1327_shape (t := th h (blk h hρ 0) q) F (L - cum R L (b + 1)) (hst R L b) (tot := hst R L b + (L - cum R L (b + 1))) (by omega)
  refine Solo.phase h hρ (R := fun _ => Sct k ρ (blk h hρ 0)) (A := Two (blk h hρ 0)) (B := B + 46)
    (fun q es T => (∃ m ≤ 16, (m = 16 ∨ L ≤ ix q m) ∧ Sc k ρ (blk h hρ 0) L b (L - cum R L (b + 1)) tie (R q) q m es) ∧ T = T' q) hM.toMid (fun l hl => ⟨?_, fun _ _ => ?_⟩) (fun q hq => ?_) (fun w hw => ?_) (fun q hq es T hP => ?_) (fun es fin Ts' hP hf => ?_) fun es fin Ts' M' hP hf hM' hs hput htick => ?_
  · rcases hl with hl | hl <;> exact wd_own hl
  · rintro (hm | ⟨o, ho, _, hl'⟩)
    · obtain ⟨_, _, e⟩ := mine_heap h hm
      rcases hl with hl | hl <;> obtain ⟨_, _, e'⟩ := wd_mem.1 hl <;> rw [e'] at e <;> cases e
    · rcases hl with hl | hl
      · exact wd_disj (by omega) l hl hl'
      · exact wd_disj (by omega) l hl hl'
  · rw [hT q hq, T534_next]
    refine .inr (.inl ⟨trivial, fun a _ => Free.br' (fun _ => Free.br' (fun _ => Free.scat h hρ) fun _ => Free.scat h hρ) fun _ => Free.br' (fun _ => Free.st' (st_into h hρ (o := 8320) (by rw [win0 h _ (rk0 h hρ)]) (by simp) (by simp) (by simp) fun i hi l hl => .inr ⟨_, by omega, by have : i < 2 := hi; omega, hl⟩) fun _ => id20559 _ _ _ _ _ _ _ _ _ _) fun _ => id20559 _ _ _ _ _ _ _ _ _ _⟩)
  · refine Ww.lanes (P := fun q es T => (∃ m ≤ 16, (m = 16 ∨ L ≤ ix q m) ∧ Sc k ρ (blk h hρ 0) L b (L - cum R L (b + 1)) tie (R q) q m es) ∧ T = T' q) (n := B + 45) (fun q hq => ?_) fun q es T hP => ?_
    · have hq1 : 32 * w + q < 1024 := by omega
      generalize 32 * w + q = q' at *
      rw [hT q' hq1, T534_next]
      refine Lw.ldS h hρ (n := B + 44) (o := 144) (x := fun i => [b, L - cum R L (b + 1), hst R L b, 0].getD i 0) (by rw [win0 h _ (rk0 h hρ)]) (by omega) (by omega) (by omega) (fun i hi => ?_) (fun i hi l hl => ⟨⟨rd0_own h (wd_own hl), fun _ _ => id, ?_, by simp, fun t' ht' _ hr => ?_⟩, by simp⟩) ?_
      · interval_cases i
        · exact ⟨by simpa using hM.w0, by simp; omega⟩
        · exact ⟨by simpa using hM.w1, by simp; omega⟩
        · exact ⟨by simpa using hM.w2, by simp; omega⟩
        · exact ⟨by simpa using hM.w3, by simp⟩
      · rintro (hl' | hl')
        · exact wd_disj (by omega) l hl hl'
        · exact wd_disj (by omega) l hl hl'
      · rcases hr with hm | ⟨o, ho, _, hl'⟩
        · obtain ⟨_, _, e⟩ := mine_heap h hm
          obtain ⟨_, _, e'⟩ := wd_mem.1 hl; rw [e'] at e; cases e
        · exact wd_disj (by omega) l hl hl'
      · rw [way q' ((List.range 4).map fun i => [b, L - cum R L (b + 1), hst R L b, 0].getD i 0) (by simp [show List.range 4 = [0, 1, 2, 3] from rfl])]
        refine (Lw.scat h hρ (n := B) hq1 hL hb4 (by omega) htot ⟨0, by decide, hM.above⟩ ⟨0, by decide, hM.equal⟩ fun m hm hm' es hs => .stop ⟨⟨m, hm, hm', hs⟩, rfl⟩ ?_).mono (by omega)
        exact hR q'
    · rw [hP.2]
      exact hH q
  · obtain ⟨⟨m, _, _, hs⟩, _⟩ := hP; exact Sc.own h hρ hs
  · have := scatter h hρ (tie := tie) hL hthr hf hM.above hM.equal hR0 fun q hq => (hP q hq).1
    exact ⟨fun q hq q' hq' _ x hx y hy => this.2.1 q hq q' hq' x hx y hy, fun q hq => List.pairwise_of_forall_mem_list fun x hx y hy => this.2.1 q hq q hq x hx y hy⟩
  · obtain ⟨-, -, ⟨f, f1, f2, f3⟩, g, g1, g2, g3⟩ := scatter h hρ (tie := tie) hL hthr hf hM.above hM.equal hR0 fun q hq => (hP q hq).1
    have hge := hthr.2
    have hcs := cum_succ (R := R) (L := L) b; have hcl := cum_le (R := R) hL (b + 1)
    have hld : Lead k d ρ (L - cum R L (b + 1)) f M' := by
      refine ⟨fun j hj => ?_, fun j hj => hL3 ▸ (f1 j hj).1, f2, fun i hi p hp hn => ?_⟩
      · obtain ⟨q, hq, hx⟩ := (f1 j hj).2.2 (by omega); exact fun i l hl => hput q hq _ _ hx i l hl
      · refine (ek_lt_of_bin12 (lt_of_le_of_lt (Nat.le_of_not_lt fun hb' => ?_) (f1 i hi).2.1)).le
        obtain ⟨j, hj, e⟩ := f3 p (hL3 ▸ hp) hb'; exact hn j hj e
    have hts : Ties k d ρ (L - cum R L (b + 1)) (hst R L b) f g fun j => sco k d ρ (g j) * 65536 := by
      refine ⟨fun j hj => hL3 ▸ (g1 j hj).1, fun _ _ => rfl, g2, fun i hi j hj e => ?_, fun p hp h1 h2 j hj => ?_⟩
      · have := (f1 i hi).2.1; have := (g1 j hj).2.1; rw [e] at *; omega
      · refine (ek_lt_of_bin12 ?_).le
        rw [(g1 j hj).2.1]
        refine lt_of_le_of_ne (Nat.le_of_not_lt fun hb' => ?_) fun e => ?_
        · obtain ⟨j, hj, e⟩ := f3 p (hL3 ▸ hp) hb'; exact h1 j hj e
        · obtain ⟨j, hj, e⟩ := g3 p (hL3 ▸ hp) e; exact h2 j hj e
    by_cases ht : 2048 < hst R L b + (L - cum R L (b + 1))
    · right
      have hb5 : b < 4095 := by
        by_contra hn
        rw [cum_all hL (show 4096 ≤ b + 1 by omega)] at ht; omega
      have gn {j : Nat} (hj : j < hst R L b) := bin12_num (k := k) (d := d) (ρ := ρ) (p := g j) (by rw [(g1 j hj).2.1]; exact hb5)
      refine ⟨⟨3029, fun q hq => ?_⟩, fun Ts'' hT'' => tied ht M' Ts'' g (fun j => sco k d ρ (g j) * 65536) ⟨hM', fun j hj => ?_, fun j hj => ?_, fun j hj => (gn hj).1, fun i hi j hj => ?_, f, hld, hts⟩ fun q hq => ?_⟩
      · rw [(hP q hq).2]; exact (shape q).1 ht
      · obtain ⟨q, hq, a1, a2⟩ := (g1 j hj).2.2.1 (by simpa [tie] using ht) (by omega)
        exact ⟨fun i hi => hput _ hq _ _ a1 i _ (by simp [wd, hi]), fun i hi => hput _ hq _ _ a2 i _ (by simp [wd, hi])⟩
      · have := (g1 j hj).1; have := sco_lt k d ρ (g j); omega
      · rw [(gn hi).2, (gn hj).2, (g1 i hi).2.1, (g1 j hj).2.1]
      · rw [hT'' q hq, (hP q hq).2]
    · left
      refine ⟨fun q hq => by rw [(hP q hq).2]; exact (shape q).2 (by omega), ?_⟩
      have := hld.extend (M' := M') (P := fun j => j) (m := hst R L b) hts (fun _ _ _ _ => rfl) (fun _ hj => hj) (fun _ _ _ _ e => e) (fun j hj => ?_) fun j _ j' hj' hn => (hn j' hj' rfl).elim
      · rw [show L - cum R L (b + 1) + hst R L b = 2048 by omega] at this
        exact this.won (by omega)
      · obtain ⟨q, hq, hx⟩ := (g1 j hj).2.2.2 (by simpa [tie] using ht) (by omega); exact fun i l hl => hput q hq _ _ hx i l hl
end
end Lachesis.TopK

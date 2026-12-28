import Kernels.TopK.H1

/-! # RECOVER1's first phase: one of two tables is cleared -/

namespace Lachesis.TopK
open Front
noncomputable section
variable {k : KLaunch} {d : KDecoded}

/-- What is known more of the loads is no less. -/
theorem Free.known {e : Env Reg Loc} {M1 : Mem} {I1 I2 R A : Loc → Prop} {x : Fp} {B : Nat} (hI : ∀ l, I1 l → I2 l) {T : Tree} : ∀ {r : Nat}, Free e M1 I1 R A x B r T → Free e M1 I2 R A x B r T := by
  induction T with
  | done | more => intros; trivial
  | tau T ih => exact fun h => ih h
  | act a K ih =>
    intro r h
    rcases h with h | ⟨h1, h2⟩ | ⟨p, h1, h2, h3, h4⟩
    · exact .inl h
    · refine .inr (.inl ⟨h1, fun as ha => ih as (h2 as ⟨ha.1, ?_⟩)⟩)
      have := ha.2
      cases a <;> first | exact this | exact fun fps he hl => this fps he fun fp hf l hl' => hI l (hl fp hf l hl')
    · exact .inr (.inr ⟨p, h1, h2, h3, fun y hy => ih _ (h4 y hy)⟩)

/-- The probe is taken where the bin is of positive scores and its exponent neither all ones nor zero. -/
def probed (b : Nat) : Prop := c1 b = 0 ∧ c2 b = 0
theorem c3_of {b : Nat} (h : c2 b ≠ 0) : c3 b = 0 := by
  unfold c2 at h; unfold c3; rw [a_eq, a_ltu, ind_or, ind_ne] at h
  rw [a_ne, a_gtu]
  rcases h with h | h
  · rw [show ind (511 % 2 ^ 32 < b % 2 ^ 32) = 0 from ind_eq.2 (by omega)]; exact (congrArg (· % 2 ^ 1) (Nat.zero_and _)).trans rfl
  · rw [show ind (¬cX b % 2 ^ 32 = 0 % 2 ^ 32) = 0 from ind_eq.2 (not_not.2 h)]; exact (congrArg (· % 2 ^ 1) (Nat.and_zero _)).trans rfl

section
variable {t : Thread k}
/-- Without the probe the bin is searched whole: SINGLE1. -/
theorem single_eq {F L s n b g hm ab bz lo : Nat} (h : ¬probed b) : T11538 (t := t) F L s n b g hm ab bz 1 0 lo = T11688 (t := t) F F s n b bz 0 0 0 2048 (v2 k t) g ab 0 := by
  have e : br (c1 b) (T11632 (t := t) F L s n b bz (c3 b) g hm ab 1 0 lo) (T11632 (t := t) F L s n b bz 0 g hm ab 1 0 lo) = T11632 (t := t) F L s n b bz 0 g hm ab 1 0 lo := by
    by_cases h1 : c1 b = 0
    · rw [h1, br_zero rfl, c3_of fun h2 => h ⟨h1, h2⟩]
    · rw [br_pos h1]
  rw [T11538_eq, e, T11632_eq, show (AluOp.or 1).apply [0, 0] = 0 by decide, br_zero rfl, show (AluOp.and 1).apply [(AluOp.and 1).apply [(AluOp.setp Cmp.gt 32 true).apply [L, 131071], 0], 0] = 0 by
    change ((_ &&& 0) % 2 ^ 1 &&& 0) % 2 ^ 1 = 0; simp]
  rfl
end

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) {r q : Nat}
include h hρ

/-- The word `i` of a table at `o`. -/
theorem tbl_adr {i o : Nat} (hr : r < 8) (hi : i < 4096) (ho : o < 200000) : dis 32 ((AluOp.add 32).apply [win k (tb h hρ r q) + 1280, (AluOp.shl 32).apply [i, 2]]) o = win k (tb h hρ r q) + (1280 + (o + 4 * i)) := by
  have hw := win_r h hρ (q := q) hr
  rw [a_shl, show Nat.min (2 % 2 ^ 32) 32 = 2 from rfl, a_add]
  exact (disp (j := o) (by omega)).trans (by omega)

/-- What thread `q` clears, in either table. -/
def Zs (c q : Nat) (l : Loc) : Prop := ∃ i < 2, l ∈ wd c (148096 + 4 * (q + 1024 * i)) ∨ l ∈ wd c (528 + 4 * (q + 1024 * i))

variable {M1 : Mem} {I1 R A : Loc → Prop} {x : Fp} {B r0 : Nat}
set_option maxRecDepth 100000 in
theorem Free.prZ {F L s n b0 rm bz g m : Nat} (hr : r < 8) (hq : q < 1024) (hR : ∀ l, Zs (blk h hρ r) q l → R l) :
    Free (eb h hρ r q) M1 I1 R A x B r0 (T10903 (t := tb h hρ r q) F (m + 1 + 1) L s n b0 rm bz q g) := by
  rw [T10903_eq, T10903_eq]
  refine .inr (.inl ⟨?_, fun _ _ => Free.br' (fun _ => .inl rfl) fun _ => .inr (.inl ⟨?_, fun _ _ => Free.br' (fun _ => .inl rfl) fun hc => ?_⟩)⟩)
  · refine st_intoR h hρ (o := 148096 + 4 * q) (tbl_adr h hρ (o := 148096) hr (by omega) (by omega)) (by simp; omega) (by simp) (by simp) fun j hj l hl => hR l ⟨0, by omega, .inl ?_⟩
    obtain rfl : j = 0 := by simpa using hj
    exact hl
  · refine st_intoR h hρ (o := 148096 + 4 * (q + 1024)) ?_ (by simp; omega) (by simp) (by simp) fun j hj l hl => hR l ⟨1, by omega, .inl ?_⟩
    · rw [show AluOp.apply (.add 32) [q, 1024] = q + 1024 from ad_eq (by omega)]; exact tbl_adr h hρ (o := 148096) hr (by omega) (by omega)
    · obtain rfl : j = 0 := by simpa using hj
      exact hl
  · rw [show AluOp.apply (.add 32) [q, 1024] = q + 1024 from ad_eq (by omega), a_ltu, ind_ne] at hc; omega
set_option maxRecDepth 100000 in
theorem Free.sgZ {F s n b0 bz pp rd lo rm g ab lg m : Nat} (hr : r < 8) (hq : q < 1024) (hR : ∀ l, Zs (blk h hρ r) q l → R l) :
    Free (eb h hρ r q) M1 I1 R A x B r0 (T11688 (t := tb h hρ r q) F (m + 1 + 1) s n b0 bz pp rd lo rm q g ab lg) := by
  rw [T11688_eq, T11688_eq]
  refine .inr (.inl ⟨?_, fun _ _ => Free.br' (fun _ => .inl rfl) fun _ => .inr (.inl ⟨?_, fun _ _ => Free.br' (fun _ => .inl rfl) fun hc => ?_⟩)⟩)
  · refine st_intoR h hρ (o := 528 + 4 * q) (tbl_adr h hρ (o := 528) hr (by omega) (by omega)) (by simp; omega) (by simp) (by simp) fun j hj l hl => hR l ⟨0, by omega, .inr ?_⟩
    obtain rfl : j = 0 := by simpa using hj
    exact hl
  · refine st_intoR h hρ (o := 528 + 4 * (q + 1024)) ?_ (by simp; omega) (by simp) (by simp) fun j hj l hl => hR l ⟨1, by omega, .inr ?_⟩
    · rw [show AluOp.apply (.add 32) [q, 1024] = q + 1024 from ad_eq (by omega)]; exact tbl_adr h hρ (o := 528) hr (by omega) (by omega)
    · obtain rfl : j = 0 := by simpa using hj
      exact hl
  · rw [show AluOp.apply (.add 32) [q, 1024] = q + 1024 from ad_eq (by omega), a_ltu, ind_ne] at hc; omega

/-- **RECOVER1's first phase, whatever the threads are told**: it clears one of two tables. -/
theorem Free.recH {F L s n g b : Nat} (hF : 2 ≤ F) (hr : r < 8) (hq : q < 1024) (hR : ∀ l, Zs (blk h hρ r) q l → R l) : Free (eb h hρ r q) M1 I1 R A x B r0 (recH (t := tb h hρ r q) F L s n g b) := by
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 + 1 := ⟨F - 2, by omega⟩
  have hv : v2 k (tb h hρ r q) = q := th_val h hq
  unfold TopK.recH
  refine .inr (.inl ⟨trivial, fun a _ => .inr (.inl ⟨trivial, fun y _ => ?_⟩)⟩)
  have sg (hn : ¬probed b) : Free (eb h hρ r q) M1 I1 R A x B r0 (T11538 (t := tb h hρ r q) (F + 1 + 1) L s n b g (a.getD 0 0) ((AluOp.sub 32).apply [2048, a.getD 0 0]) (bs' (y.getD 0 0)) 1 0 b) := by
    rw [single_eq hn, hv]; exact Free.sgZ h hρ hr hq hR
  refine Free.br' (fun h1 => Free.br' (fun h2 => ?_) fun h2 => sg fun hp => h2 hp.2) fun h1 => sg fun hp => h1 hp.1
  rw [hv]; exact Free.prZ h hρ hr hq hR

set_option maxRecDepth 100000 in
/-- RECOVER1's first phase, run. -/
theorem Lw.recH {M : Mem} {rd : Nat → Loc → Prop} {Q : List Eff → Tree → Prop} {F L s n g b ab N : Nat} (hF : 2 ≤ F) (hr : r < 8) (hq : q < 1024) (hab : ab ≤ 2048)
    (h2 : Holds4 M (blk h hρ r) 388 ab) (hrd : ∀ l, l ∈ wd (blk h hρ r) 388 → rd q l)
    (g1 : probed b → ∀ y, cvB.gives [bh b] y = true → Lw (eb h hρ r) M rd q Q N [.put (wd (blk h hρ r) (148096 + 4 * q)) 0, .put (wd (blk h hρ r) (148096 + 4 * (q + 1024))) 0] (.act (.bar 3929) fun _ => prB (t := tb h hρ r q) F L s n b (2048 - ab) (bs' y) g))
    (g2 : ¬probed b → ∀ y, cvB.gives [bh b] y = true → Lw (eb h hρ r) M rd q Q N [.put (wd (blk h hρ r) (528 + 4 * q)) 0, .put (wd (blk h hρ r) (528 + 4 * (q + 1024))) 0] (.act (.bar 4610) fun _ => sgB (t := tb h hρ r q) F s n b (bs' y) 0 0 0 2048 g (2048 - ab) 0)) :
    Lw (eb h hρ r) M rd q Q (N + 10) [] (recH (t := tb h hρ r q) F L s n g b) := by
  obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 + 1 := ⟨F - 2, by omega⟩
  have hv : v2 k (tb h hρ r q) = q := th_val h hq
  have ld {n' : Nat} {K : List Nat → Tree} (hK : Lw (eb h hρ r) M rd q Q n' [] (K [ab])) : Lw (eb h hρ r) M rd q Q (n' + 1) [] (.act (.ld (.sp .shared) 4 1 (win k (tb h hρ r q) + 1668)) K) := by
    refine Lw.ldR h hρ (o := 388) (m := 1) (x := fun _ => ab) (by omega) (by omega) (by omega) (by omega) (fun i hi => ?_) (fun i hi l hl => ⟨hrd l ?_, by simp⟩) hK
    · obtain rfl : i = 0 := by omega
      exact ⟨h2, by omega⟩
    · obtain rfl : i = 0 := by omega
      exact hl
  have e1 : (AluOp.add 32).apply [q, 1024] = q + 1024 := ad_eq (by omega)
  have e2 : (AluOp.setp Cmp.lt 32 false).apply [q + 1024, 1024] = 0 := by rw [a_ltu, ind_eq]; omega
  have st2 {o n' : Nat} {X Y : Tree} (ho : o + 8192 ≤ 156416) (h4 : o % 4 = 0) (hX : Lw (eb h hρ r) M rd q Q n' [.put (wd (blk h hρ r) (o + 4 * q)) 0, .put (wd (blk h hρ r) (o + 4 * (q + 1024))) 0] X) :
      Lw (eb h hρ r) M rd q Q (n' + 4) [] (.tau (.act (.st (.sp .shared) 4 (dis 32 ((AluOp.add 32).apply [win k (tb h hρ r q) + 1280, (AluOp.shl 32).apply [q, 2]]) o) [0]) fun _ => br ((AluOp.setp Cmp.lt 32 false).apply [q, 1024]) Y
        (.tau (.act (.st (.sp .shared) 4 (dis 32 ((AluOp.add 32).apply [win k (tb h hρ r q) + 1280, (AluOp.shl 32).apply [q + 1024, 2]]) o) [0]) fun _ => X)))) := by
    refine .tau (Lw.stR h hρ (n := n' + 2) (o := o + 4 * q) (tbl_adr h hρ hr (by omega) (by omega)) (by simp; omega) (by simp) (by simp; omega) ?_)
    rw [a_ltu, br_pos (by rw [ind_ne]; omega)]
    refine .tau (Lw.stR h hρ (n := n') (o := o + 4 * (q + 1024)) (tbl_adr h hρ hr (by omega) (by omega)) (by simp; omega) (by simp) (by simp; omega) ?_)
    simpa using hX
  have hsb : (AluOp.sub 32).apply [2048, ab] = 2048 - ab := sb_eq hab (by omega)
  unfold TopK.recH
  refine ld (n' := N + 9) (.pick (AluOp.gives_total _ (by decide) _) fun y hy => ?_)
  simp only [List.getD_cons_zero, hsb]
  have sg (hp : ¬probed b) : Lw (eb h hρ r) M rd q Q (N + 8) [] (T11538 (t := tb h hρ r q) (F + 1 + 1) L s n b g ab (2048 - ab) (bs' y) 1 0 b) := by
    rw [single_eq hp, hv, T11688_eq, T11688_eq, e1, e2, br_zero rfl]
    exact (st2 (o := 528) (by omega) (by omega) (g2 hp y hy)).mono (by omega)
  refine Lw.br' (fun c1 => Lw.br' (fun c2 => ?_) fun c2 => sg fun hp => c2 hp.2) fun c1 => sg fun hp => c1 hp.1
  rw [hv, T10903_eq, T10903_eq, e1, e2, br_zero rfl]
  exact (st2 (o := 148096) (by omega) (by omega) (g1 ⟨c1, c2⟩ y hy)).mono (by omega)
end
end
end Lachesis.TopK
#print axioms Lachesis.TopK.Lw.recH

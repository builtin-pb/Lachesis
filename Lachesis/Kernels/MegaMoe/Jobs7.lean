import Kernels.MegaMoe.Jobs6

/-! # Tasks and tickets -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem flat_le {p m n : Nat} (h : flatOn p n = true) (hm : m ≤ n) : flatOn p m = true :=
  List.all_eq_true.2 fun q hq => List.all_eq_true.1 h q (List.mem_range.2 (by have := List.mem_range.1 hq; omega))
theorem draw_flat : ∀ x ∈ draws, flatOn x.2.1 (x.2.2.1 - x.2.1) = true ∧ x.2.2.1 ∈ shufL ∧ x.2.1 ∈ drawL ∧ ∀ c < 148, ctr c x.2.1 = (if x.2.2.1 ≤ 1310 then 28 else 36) + 4 * ((c / 2 + oth x.2.2.1) % 2) := by decide +kernel
theorem shuf_draw : ∀ s ∈ shufL, ∃ x ∈ draws, x.2.2.1 = s := by decide
theorem task_vars : taskV.all (fun t => match t with | .var v => Nat.ble 100000 v && sharedVar v && ((List.range len).all fun p => !ownBy p v || Nat.beq p 2678) | _ => false) = true := by decide +kernel

namespace World
variable {N : Nat → Nat}
theorem tix_inj {t : Thread k} {i p : Nat} {e e' : W.E} {x x' : Nat} (h : W.Tix t i p e x) (h' : W.Tix t i p e' x') : e = e' ∧ x = x' := by
  obtain ⟨u, q, h4, -⟩ := draw_rec h.lt h.past h.pc h.low
  have := own_one (List.getElem?_eq_getElem h.lt) (by rw [h4]; rfl) h.ev h'.ev
  subst this
  have h5 := h.ev.symm.trans h'.ev
  exact ⟨rfl, by simpa using h5⟩

/-- **The lane that drew hears its own ticket.** -/
theorem tix_got {K p s v b : Nat} (hx : (K, p, s, v, b) ∈ draws) {t : Thread k} {a J x : Nat} {e : W.E} (X : W.Tix t a p e x) (haJ : a ≤ J) (hJ : J ≤ (W.runs t).length) (hp : W.Past t J) (hpc : W.pc t J = 2678) (hc : cnt (W.st t) 1270 a = cnt (W.st t) 1270 J) :
    W.Got t (a + (s - p)) s (x % 2 ^ 32) J := by
  have f1 : flatOn p (s - p) = true := (draw_flat _ hx).1
  have D := draw_text hx
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := D.hd
  have T := W.way t
  have hz : ∀ q < s - p + 1, W.pc t J ≠ p + q := fun q hq h => by
    simp only [draws, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega
  obtain ⟨g1, g2⟩ := ahead hJ f1 X.pc haJ fun q hq => hz q (by omega)
  have g3 : a + (s - p) < J := by
    rcases Nat.lt_or_eq_of_le g1 with h | h
    · exact h
    · rw [h] at g2; exact absurd g2 (hz (s - p) (by omega))
  rw [show p + (s - p) = s by omega] at g2
  have g4 : cnt (W.st t) 1270 (a + (s - p)) = cnt (W.st t) 1270 J := by
    have h3 := T.cnt_mono (K := 1270) (show a ≤ a + (s - p) by omega)
    have h4 := T.cnt_mono (K := 1270) g1
    omega
  obtain ⟨w, i0, e0, x0, h1, h2, h3, h4, h5, h6, h7⟩ := heard_draw hx (show a + (s - p) < (W.runs t).length by omega) (hp.mono (by omega)) g2
  have h8 := (sole X.lt X.pc (W.clean X.past) D.so).2.2.2.2.2
  have h9 : W.ρ t (a + (s - p)) (ans K 0) = W.ρ t a (ans K 0) := T.hold_ans (by decide) (by omega) (by omega) (by omega) fun m m1 m2 m3 => by
    have := (ahead hJ (flat_le f1 (show m - a ≤ s - p by omega)) X.pc haJ fun q hq => hz q (by omega)).2
    rw [show a + (m - a) = m by omega] at this
    rw [show (W.st t m).pc = _ from this] at m3; omega
  obtain rfl : w = t := thr_ext (by rw [h2]) h3 (by rw [h6, h9, h8])
  have h10 : i0 = a := by have := h7 rfl; omega
  subst h10
  refine ⟨g3, g2, g4, ?_⟩
  rw [h5, (tix_inj X h1).2]

/-- **Where the scheduler's lane stands that tells a task**: it comes from a ticket, or it tells the end. -/
theorem stand (TN : Lanes W N) {c n x y : Nat} {u : Thread k} {iu : Nat} (h : Told8 W c n x y u iu) :
    (W.pc u iu = 2711 ∧ y = 0) ∨ (W.pc u iu = 2689 ∧ ∃ J s g T, J ≤ iu ∧ W.pc u J = 2678 ∧ W.Past u J ∧ cnt (W.st u) 1270 J = n + 1 ∧ W.Won N u J s g T ∧ ∃ tm, taskV[x]? = some tm ∧ y = tm.eval (W.ρ u J) % 2 ^ 32) := by
  obtain ⟨h1, h2, -, -, h5, h6, ⟨h7, tm, h8, h9⟩ | h7⟩ := h
  swap
  · exact .inl h7
  right
  refine ⟨h7, ?_⟩
  obtain ⟨m, m1, m2, m3, m4, m5, m6⟩ := arrived W h1.le h2 h7 (by decide) heads_out.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide)
  have h0 : W.ρ u iu 138405 = 0 := (W.way u).passed1 (q := 2678) (r := 1042) (u := 2700) (c := .var 138405) h1.le h7 (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  rw [m6 _ (.inl (by decide))] at h0
  rcases out TN m2 m3 m4 with ⟨s, g, T, hW, -⟩ | ⟨⟨-, hL, -⟩, -⟩
  · refine ⟨m + 1, s, g, T, m1, m4, m3, by rw [m5, h6], hW, tm, h8, ?_⟩
    have := List.all_eq_true.1 task_vars _ (List.mem_of_getElem? h8)
    split at this
    · rename_i v
      simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at this
      rw [h9]; simp only [Term.eval, m6 v (.inl this.1.1)]
    · cases this
  · rw [hL] at h0; cases h0

theorem kd_cases (s : Nat) : kd s = 1 ∧ wd s = 8 ∨ kd s = 2 ∧ wd s = 4 := by unfold kd wd; split <;> simp
theorem won_low {t : Thread k} {n s g T : Nat} (TN : Lanes W N) (h : W.Won N t n s g T) : T / wd s < 88 ∧ slice s t.1 T < 16 := by
  have hB := sum_blk TN.small
  have h1 := h.2.2.1
  rcases kd_cases s with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [slice, h2] <;> rw [h2] at h1 <;> omega

/-- **What a told task says of its ticket.** -/
theorem job_won (TN : Lanes W N) {c n kd0 : Nat} (h : Posted W c n 0 kd0) (hk : kd0 ≠ 0) : ∃ (u : Thread k) (iu J s g T : Nat), Told8 W c n 0 kd0 u iu ∧ W.pc u iu = 2689 ∧ J ≤ iu ∧ W.pc u J = 2678 ∧ W.Past u J ∧ cnt (W.st u) 1270 J = n + 1 ∧ W.Won N u J s g T ∧ kd0 = kd s ∧
    ∀ {x y tm}, Posted W c n x y → taskV[x]? = some tm → y = tm.eval (W.ρ u J) % 2 ^ 32 := by
  obtain ⟨u, iu, hT⟩ := h
  rcases stand TN hT with ⟨-, h1⟩ | ⟨h0, J, s, g, T, h1, h2, h3, h4, h5, tm, h6, h7⟩
  · exact absurd h1 hk
  refine ⟨u, iu, J, s, g, T, hT, h0, h1, h2, h3, h4, h5, ?_, ?_⟩
  · obtain rfl : tm = .var 138404 := by simpa [taskV] using h6.symm
    rw [h7]; simp only [Term.eval, h5.2.2.2.1]
    rcases kd_cases s with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl
  · rintro x y tm' ⟨u', iu', hT'⟩ hx
    obtain ⟨rfl, rfl⟩ := told_one hT hT'
    rcases stand TN hT' with ⟨h8, -⟩ | ⟨-, J', s', g', T', g1, g2, g3, g4, g5, tm2, g6, g7⟩
    · rw [h0] at h8; cases h8
    rw [hx] at g6; cases g6
    have hJ : J = J' := (W.way u).once_eq once_ends.2.2.2 (h1.trans_lt hT.1) (g1.trans_lt hT.1) (by rw [show (W.st u J).pc = 2678 from h2]; simp) (by rw [show (W.st u J').pc = 2678 from g2]; simp) (h4.trans g4.symm)
    subst hJ; exact g7

/-- **A task's words are its ticket's**, and the ticket is in the execution. -/
theorem job_tix (TN : Lanes W N) {c n kd0 b sl : Nat} (h : Job W c n kd0 b sl) (hk : kd0 ≠ 0) : ∃ (K p s v b0 : Nat) (w : Thread k) (i : Nat) (e : W.E) (x : Nat), (K, p, s, v, b0) ∈ draws ∧ W.Tix w i p e x ∧ w.1.val = ld c ∧ wp w = 7 ∧ cnt (W.st w) 1270 i = n + 1 ∧
    x % 2 ^ 32 < wd s * sumTo N 32 ∧ kd0 = kd s ∧ b = x % 2 ^ 32 / wd s ∧ sl = slice s (ld c) (x % 2 ^ 32) := by
  obtain ⟨u, iu, J, s, g, T, hT, h0, h1, h2, h3, h4, h5, h6, h7⟩ := job_won TN h.1 hk
  obtain ⟨⟨K, p, s', v, b0⟩, hx, hs⟩ := shuf_draw s h5.1
  change s' = s at hs
  subst hs
  obtain ⟨g1, g2, g3, g4⟩ := h5.2.1
  have hJ : J < (W.runs u).length := h1.trans_lt hT.1
  obtain ⟨w, i0, e, x, a1, a2, a3, a4, a5, -, -⟩ := heard_draw hx (g1.trans hJ) (h3.mono g1) g2
  obtain ⟨l1, l2⟩ := won_low TN h5
  rw [g4] at a5
  subst a5
  refine ⟨K, p, s', v, b0, w, i0, e, x, hx, a1, by rw [a2]; exact hT.2.2.2.1, by rw [a3]; exact hT.2.2.2.2.1, by rw [a4, g3, h4], h5.2.2.1, h6, ?_, ?_⟩
  · rw [h7 h.2.1 rfl]; simp only [Term.eval, h5.2.2.2.2.2.1]; exact Nat.mod_eq_of_lt (by omega)
  · rw [h7 h.2.2 rfl]; simp only [Term.eval, h5.2.2.2.2.2.2.1, hT.2.2.2.1]
    rw [hT.2.2.2.1] at l2; exact Nat.mod_eq_of_lt (by omega)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.tix_got
#print axioms Lachesis.MegaMoe.World.job_tix

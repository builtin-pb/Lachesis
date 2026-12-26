import Kernels.MegaMoe.RestW
import Kernels.MegaMoe.Jobs6
import Kernels.MegaMoe.EpiE
import Kernels.MegaMoe.OwnTurn

/-! # What a run that has ended has cleared: the counters, the counts and the totals -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j : Nat}

/-- How often a lane that goes to line 584 has been there, by its line. -/
def r584 : List (Nat × Nat × Int) := [(0, 124, 0), (148, 155, 0), (240, 245, 0), (246, 585, 0), (585, 616, 1), (616, 852, 0), (852, 876, 1), (891, 1170, 1), (5923, 5924, 1), (5924, 5929, 0)]
/-- As `r584`, of line 590. -/
def r590 : List (Nat × Nat × Int) := [(0, 124, 0), (148, 155, 0), (240, 245, 0), (246, 591, 0), (591, 616, 1), (616, 852, 0), (852, 876, 1), (891, 1170, 1), (5923, 5924, 1), (5924, 5929, 0)]
/-- As `r584`, of line 874. -/
def r874 : List (Nat × Nat × Int) := [(0, 124, 0), (148, 155, 0), (240, 245, 0), (246, 580, 0), (580, 616, 1), (616, 875, 0), (875, 876, 1), (891, 1170, 1), (5923, 5924, 1), (5924, 5929, 0)]
/-- As `r584`, of line 1124. -/
def r1124 : List (Nat × Nat × Int) := [(0, 126, 0), (127, 142, 0), (143, 245, 0), (246, 580, 0), (580, 616, 1), (616, 1125, 0), (1125, 1170, 1), (5923, 5924, 1), (5924, 5929, 0)]
theorem clear_tabs : tabX 3 (blkWays 0 ++ [(581, 585)]) r584 [(584, 1)] = true ∧ tabX 3 (blkWays 0 ++ [(586, 603)]) r590 [(590, 1)] = true ∧ tabX 3 (blkWays 1 ++ [(869, 876), (871, 891)]) r874 [(874, 1)] = true ∧
    tabX 255 (blkWays 1 ++ [(1015, 1125)]) r1124 [(1124, 1)] = true := by decide +kernel
theorem clear_brs : (line 581 = (some (441, true), .bra 585) ∧ look (bankAt 581) 441 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 1)) (.lit 15))) := by decide +kernel

namespace World
theorem shuns_app {X Y : List (Nat × Nat)} (h : W.Shuns t X) (h' : W.Shuns t Y) : W.Shuns t (X ++ Y) := fun x hx => (List.mem_append.1 hx).elim (h x) (h' x)

/-- **A line's clearing**, by where its word is. -/
theorem Ended.cleared (E : W.Ended) (hw : wp t < 4) (hi : i < (W.runs t).length) {p w o v0 : Nat} {a x : Src Nat} {T : Term} (hpc : W.pc t i = p) (h2 : tab dayT p = some 2) (h118 : 118 ≤ p) (hl : line p = (none, .st .weak (.sp .global) w a [x])) (hx : rd (bankAt p) x = some (.lit 0))
    (ha : ((rd (bankAt p) a).any fun t => sameT (strip t) T) = true) (hT : W.ρ t i 1036 = bufA k → T.eval (W.ρ t i) = bufA k + v0) (h48 : w = 4 ∨ w = 8) (hv : v0 % w = 0) (hr : v0 + w ≤ 371311872) (h3 : v0 ≤ o) (h4 : o < v0 + w) : W.Cleared (MegaMoe.buf o) := by
  obtain ⟨hB, h64, hd⟩ := buf_room W
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hlen : p < len := hpc ▸ (W.way t).pc_lt hi
  have h5 := hT (buf hi.le (E.past t i) (by omega) (by rw [hpc]; exact hlen))
  have h6 : (W.st t i).val (env k d t) a = some (bufA k + v0) := by
    obtain ⟨T', h7, h8⟩ := (Option.any_eq_true _ _).1 ha
    rw [← h5, ← sameT_eq h8, strip_eval]
    exact rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = p from hpc]; exact h7)
  obtain ⟨z, hz⟩ := E.zero_there hi hpc hl hx h6 (by omega) (by omega) (by omega) (by obtain ⟨q, hq⟩ := hd; rcases h48 with rfl | rfl <;> omega)
  refine ⟨z, t, i, _, hz, aft_day hi (E.past t i) hw (by rw [hpc]; exact h2), ?_⟩
  obtain ⟨-, hg⟩ := gl_at W (v := bufA k + v0) (w := w) (by omega) (by omega)
  obtain ⟨l, h7, h8⟩ := hg (o - v0) (by omega)
  rw [show bufA k + v0 + (o - v0) = bufA k + o by omega, show k.allocLoc 1 (bufA k + o) = some (MegaMoe.buf o) from W.set.arr_loc .buffer (show o < 371311872 by omega)] at h8
  rw [Option.some.inj h8]
  exact List.mem_of_getElem? h7

/-- The address `x` places of 8 bytes behind byte `o`. -/
def atT (x : Term) (o : Nat) : Term := .disp (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) x (.lit 8))) 64 o
theorem atT_eval {ρ : Valuation} {x : Term} {o b n : Nat} (hb : ρ 1036 = b) (h64 : b + 371311872 ≤ 2 ^ 64) (hx : x.eval ρ = n) (hn : n < 1000) (ho : o ≤ 40000) : (atT x o).eval ρ = b + (o + 8 * n) := by
  rw [atT, disp_eval]; simp only [Term.eval, op_add, op_wide32, hb, hx]; omega
/-- The byte that each of lines 595 to 602 clears from. -/
def drawT (p : Nat) : Nat := [36, 28, 52, 44, 40, 32, 56, 48].getD (p - 595) 0
theorem clear_lines : (line 584 = (none, .st .weak (.sp .global) 8 (.disp 443 64 768) [.imm 0]) ∧ ((rd (bankAt 584) (.disp 443 64 768)).any fun t => sameT (strip t) (atT (.var 1) 768)) = true) ∧
    (line 874 = (none, .st .weak (.sp .global) 8 (.disp 663 64 33536) [.imm 0]) ∧ ((rd (bankAt 874) (.disp 663 64 33536)).any fun t => sameT (strip t) (atT (.binary (.add 32) (.var 3) (.lit 4294967295)) 33536)) = true) ∧
    (line 1124 = (none, .st .weak (.sp .global) 8 (.disp 834 64 17152) [.imm 0]) ∧ ((rd (bankAt 1124) (.disp 834 64 17152)).any fun t => sameT (strip t) cntA) = true) ∧
    ∀ q < 8, line (595 + q) = (none, .st .weak (.sp .global) 4 (.disp 174 64 (drawT (595 + q))) [.imm 0]) ∧ ((rd (bankAt (595 + q)) (.disp 174 64 (drawT (595 + q)))).any fun t => sameT (strip t) (.disp (.var 1036) 64 (drawT (595 + q)))) = true := by decide +kernel
theorem clear_brs2 : (line 586 = (some (444, true), .bra 603) ∧ look (bankAt 586) 444 = some (.binary (.setp .ne 32 false) (.var 284) (.lit 0))) ∧ (line 869 = (some (660, true), .bra 876) ∧ look (bankAt 869) 660 = some (.binary (.setp .eq 32 false) (.var 284) (.lit 1))) ∧
    (line 871 = (some (661, true), .bra 891) ∧ look (bankAt 871) 661 = some (.binary (.setp .ne 32 false) (.var 284) (.lit 0))) ∧ soleOk 590 602 = true ∧ straightOk 590 602 = true := by decide +kernel

theorem on_day {p : Nat} (h : W.pc t i = p) (hp : 118 ≤ p) (E : W.Ended) (hi : i < (W.runs t).length) : W.ρ t i 1 = t.2.val ∧ W.ρ t i 3 = t.1.val ∧ W.ρ t i 284 = wp t :=
  ⟨(tid_num hi.le).1, (tid_num hi.le).2, (wp_num hi.le (E.past t i) (by omega)).1⟩

/-- The blocks' counts, line 584. -/
theorem Ended.clear_told (E : W.Ended) {e o : Nat} (he : e < 16) (h1 : 768 + 8 * e ≤ o) (h2 : o < 768 + 8 * e + 8) : W.Cleared (MegaMoe.buf o) := by
  obtain ⟨t, t1, t2, t3⟩ := W.thread 0 0 e (by decide) (by decide) (by omega)
  have ht : t.2.val = e := by unfold wp at t2; unfold ln at t3; omega
  obtain ⟨i, hi, hpc⟩ := E.visits (t := t) clear_tabs.1 rfl (mask0 t2) (shuns_app (ways0 t1) fun x hx => by
    obtain rfl := List.mem_singleton.1 hx
    refine shun_br clear_brs.1 clear_brs.2 (fun i h1 _ _ => ?_) (by decide)
    simp only [Term.eval, op_mov, op_gt, (tid_num h1.le).1, ht]
    exact ite_eq_right (by omega))
  exact E.cleared (by omega) hi hpc rfl (by decide) clear_lines.1.1 rfl clear_lines.1.2 (fun hb => atT_eval hb (buf_room W).2.1 (by simp only [Term.eval]; exact (on_day hpc (by decide) E hi).1.trans ht) (by omega) (by decide)) (.inr rfl) (by omega) (by omega) h1 h2

/-- The totals for the scheduler, line 874. -/
theorem Ended.clear_ready (E : W.Ended) {e o : Nat} (he : e < 16) (h1 : 33536 + 8 * e ≤ o) (h2 : o < 33536 + 8 * e + 8) : W.Cleared (MegaMoe.buf o) := by
  obtain ⟨t, t1, t2, t3⟩ := W.thread (e + 1) 0 0 (by omega) (by decide) (by decide)
  obtain ⟨-, ⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ := clear_brs2
  obtain ⟨i, hi, hpc⟩ := E.visits (t := t) clear_tabs.2.2.1 rfl (mask0 t2) (shuns_app (ways1 (by omega)) fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · refine shun_br b1 b2 (fun i h1 _ h3 => ?_) (by decide)
      simp only [Term.eval, op_eq, (on_day h3 (by decide) E h1).2.2, t2]; decide
    · refine shun_br b3 b4 (fun i h1 _ h3 => ?_) (by decide)
      simp only [Term.eval, op_ne, (on_day h3 (by decide) E h1).2.2, t2]; decide)
  exact E.cleared (by omega) hi hpc rfl (by decide) clear_lines.2.1.1 rfl clear_lines.2.1.2 (fun hb => atT_eval hb (buf_room W).2.1 (by simp only [Term.eval, op_add, (on_day hpc (by decide) E hi).2.1, t1]; omega) (by omega) (by decide)) (.inr rfl) (by omega) (by omega) h1 h2

/-- The totals for the pulls, line 1124. -/
theorem Ended.clear_total (E : W.Ended) {e o : Nat} (he : e < 16) (h1 : 17152 + 8 * e ≤ o) (h2 : o < 17152 + 8 * e + 8) : W.Cleared (MegaMoe.buf o) := by
  obtain ⟨t, t1, t2, t3⟩ := W.thread (e / 4 + 1) (e % 4) 0 (by omega) (by omega) (by decide)
  obtain ⟨i, hi, hpc⟩ := E.visits (t := t) clear_tabs.2.2.2 rfl (mask_low (by omega)) (shuns_app (ways1 (by omega)) fun x hx => by
    obtain rfl := List.mem_singleton.1 hx
    refine shun_br (r := 755) (c := (.binary (.setp .gt 32 false) (.binary (.add 32) (.binary (.add 32) (.binary (.shl 32) (.unary .mov (.var 3)) (.lit 2)) (.var 284)) (.lit 4294967292)) (.lit 15))) (by decide +kernel) (by decide +kernel) (fun i h1 _ h3 => ?_) (by decide)
    obtain ⟨-, a2, a3⟩ := on_day h3 (by decide) E h1
    simp only [Term.eval, op_mov, op_add, op_gt, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), a2, a3, t1, t2]
    exact ite_eq_right (by omega))
  obtain ⟨-, a2, a3⟩ := on_day hpc (by decide) E hi
  exact E.cleared (by omega) hi hpc rfl (by decide) clear_lines.2.2.1.1 rfl clear_lines.2.2.1.2 (fun hb => by
    rw [cntA_eval (x := e) hb (buf_room W).2.1 (by rw [exp_eval (by omega)]; omega) (by omega), Nat.add_assoc]) (.inr rfl) (by omega) (by omega) h1 h2

/-- The counters by which tasks are taken, lines 595 to 602, by one lane that its warp has elected. -/
theorem Ended.clear_draws (E : W.Ended) {o : Nat} (h1 : 28 ≤ o) (h2 : o < 60) : W.Cleared (MegaMoe.buf o) := by
  obtain ⟨⟨b1, b2⟩, -, -, b3, b5⟩ := clear_brs2
  have go : ∀ {t : Thread k}, t.1.val = 0 → wp t = 0 → ∃ i < (W.runs t).length, W.pc t i = 590 := fun {t} t1 t2 => by
    have hX : W.Shuns t (blkWays 0 ++ [(586, 603)]) := shuns_app (ways0 t1) fun x hx => by
      obtain rfl := List.mem_singleton.1 hx
      refine shun_br b1 b2 (fun i h1 _ h3 => ?_) (by decide)
      simp only [Term.eval, op_ne, (on_day h3 (by decide) E h1).2.2, t2]; decide
    exact E.visits (t := t) clear_tabs.2.1 rfl (mask0 t2) hX
  obtain ⟨x, c, -, m, -, hl, -, hne, -⟩ := sole_lines b3
  obtain ⟨t, t1, t2, -⟩ := W.thread 0 0 0 (by decide) (by decide) (by decide)
  obtain ⟨u, u1, u2, u3⟩ := W.thread 0 0 (led k d t) (by decide) (by decide) (W.led_lt t)
  obtain ⟨j, hj, hpu⟩ := go u1 u2
  have hm : Mate t u := ⟨Fin.ext (t1.trans u1.symm), t2.trans u2.symm⟩
  have hx := (elect_led hl hne hj (E.past u _) hpu).trans ((W.led_mate hm).symm.trans u3.symm)
  obtain ⟨I, hI, hpI⟩ := E.exit u
  have hjI : j ≤ I := by omega
  have st := goes_on b3 b5 (show I < _ by omega) (by rw [hpI]; decide) hpu hjI (W.clean (E.past u _)) hx (by decide)
  obtain ⟨q, hq, ho⟩ : ∃ q < 8, drawT (595 + q) ≤ o ∧ o < drawT (595 + q) + 4 := by
    have : ∀ o < 60, 28 ≤ o → ∃ q < 8, drawT (595 + q) ≤ o ∧ o < drawT (595 + q) + 4 := by decide
    exact this o h2 h1
  obtain ⟨g1, g2⟩ := st (5 + q) (by omega)
  have g2 : W.pc u (j + (5 + q)) = 595 + q := by omega
  obtain ⟨c1, c2⟩ := clear_lines.2.2.2 q hq
  have hd : drawT (595 + q) % 4 = 0 ∧ drawT (595 + q) + 4 ≤ 60 ∧ tab dayT (595 + q) = some 2 := (by decide : ∀ q < 8, drawT (595 + q) % 4 = 0 ∧ drawT (595 + q) + 4 ≤ 60 ∧ tab dayT (595 + q) = some 2) q hq
  exact E.cleared (by omega) (by omega) g2 hd.2.2 (by omega) c1 rfl c2 (fun hb => by
    rw [disp_eval]; simp only [Term.eval, hb]; have := (buf_room W).2.1; omega) (.inl rfl) hd.1 (by omega) ho.1 ho.2
end World
end Lachesis.MegaMoe

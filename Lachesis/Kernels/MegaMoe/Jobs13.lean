import Kernels.MegaMoe.Jobs12

/-! # Behind the farewell all tasks are over -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- Each consumer's load of the kind, its branch to the loop's end, and the lines from there on. -/
def byes : List (Nat × Nat × Nat × List (Nat × Nat)) := [(1379, 1382, 5873, [(5873, 5923)]), (1688, 1691, 1917, [(1917, 1920)]), (2068, 2070, 2331, [(2331, 2344)]), (2446, 2448, 2344, []), (2920, 2923, 5395, [(5395, 5431)])]
theorem bye_text : ∀ x ∈ byes, (headOf x.2.1 ≤ x.1 ∧ x.1 < x.2.1 ∧ x.2.1 < len ∧ 24 ≤ x.1) ∧ domOk x.2.1 x.2.2.2 = true ∧ within x.2.2.2 (x.2.1 + 1) = false ∧ x.2.2.1 ≠ x.2.1 + 1 ∧
    (match line x.2.1 with | (some (c, true), .bra q) => Nat.beq q x.2.2.1 && (look (bankAt x.2.1) c).any fun t => sameT t (.binary (.setp .eq 32 false) (.var (ans x.1 0)) (.lit 0)) | _ => false) = true ∧ infos.any (fun y => Nat.beq y.1 x.1 && Nat.beq y.2.1 0 && Nat.blt 0 y.2.2.1) = true := by decide +kernel
theorem bye_lines : [1379, 1688, 2068, 2446, 2920].all (fun L => match line L with | (none, .ld .weak (.sp .shared) 4 ds _) => Nat.blt 0 ds.length | _ => false) = true := by decide +kernel
theorem con_bars : ((barLs 9).all fun p => Nat.ble 24 p && (List.range 32).all fun j => !(roleAt p).testBit j || (Nat.beq p 5922 && Nat.beq (j / 2) 4) || (Nat.beq p 1919 && Nat.beq (j / 2) 5) || (Nat.beq p 2346 && Nat.beq (j / 2) 6) || (Nat.beq p 2729 && Nat.beq (j / 2) 7) || (Nat.beq p 5403 && Nat.ble 8 (j / 2))) = true := by decide +kernel
theorem in2346 : headOf 2346 = 2344 ∧ predT 2344 = [2332, 2343, 2448] ∧ (cutOf 2344).isSome := by decide +kernel
theorem fore_text : onceOk len [5922, 1919, 2346, 2729] [(5923, 5924), (1920, 1921), (2347, 2348), (2730, 2731)] = true ∧ onceOk len [5406] [(5407, 5924)] = true := by decide +kernel

namespace World
variable {N : Nat → Nat}
theorem aft_polled {e2 : W.E} {t : Thread k} {i2 j2 : Nat} {y2 : Ev Loc} (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (ht : Aft W t i2) :
    ∃ (z : Thread k) (j : Nat), j < (W.runs z).length ∧ W.Past z (j + 1) ∧ (W.pc z j = 5414 ∨ W.pc z j = 5416) := by
  obtain ⟨z, hc, hz, hl⟩ := W.thread t.1.val 8 0 (W.set.cta t) (by decide) (by decide)
  have w16 := W.wp_lt t
  rcases ht with ⟨h4, hn⟩ | ⟨h8, hn⟩
  · have t1 : wp t ∈ barW 1 := (in_bar _ w16).1 h4
    have z1 : wp z ∈ barW 1 := by rw [hz]; decide
    obtain ⟨_, _, _, _, _, q, _, _, hq⟩ := bar_back (b := 1) h2 t1 hn
    obtain ⟨iz, _, _, g1, g2, g3, g4, -⟩ := bar_heard hq (j := 1) (by decide) hc z1
    have h5 : W.pc z iz = 5430 := by
      have g3 : W.pc z iz = 364 ∨ W.pc z iz = 577 ∨ W.pc z iz = 2758 ∨ W.pc z iz = 5430 := by simpa [barLs] using g3
      have no : ∀ p ∈ [364, 577], W.pc z iz ≠ p := fun p hp h => by
        have := role g1 g2 (by rw [h]; exact (by decide : ∀ p ∈ [364, 577], 24 ≤ p) p hp)
        rw [h, hz, not_ep p hp _ (rk_lt z)] at this; cases this
      rcases g3 with h | h | h | h
      · exact absurd h (no _ (by decide))
      · exact absurd h (no _ (by decide))
      · have := (ep_bars g1 (by rw [h]; decide)).1
        rw [h] at this
        have g4 : cntL (barLs 1) (W.st z) iz = 1 := g4
        rw [g4] at this; cases this
      · exact h
    obtain ⟨m, a1, a2, -⟩ := (W.way z).since_dom ep_last g1.le (by rw [show (W.st z iz).pc = _ from h5]; rfl) ((W.way z).pc_lt g1)
    obtain ⟨j, a3, a4⟩ := poll_there hz hl (by omega) (g2.mono a1.le) a2
    exact ⟨z, j, by omega, g2.mono (by omega), a4⟩
  · obtain ⟨m, a1, a2, -⟩ := (W.way t).last_visit (K := 5419) (i := i2) (n := 0) hn
    have a2 : W.pc t m = 5419 := a2
    have hi2 := in_run h2
    have hp2 := past_of h2
    have a3 : cntL (barLs 2) (W.st t) m < cntL (barLs 2) (W.st t) i2 := by
      have := cntL_mono (L := barLs 2) (st := W.st t) (show m + 1 ≤ i2 from a1)
      simp only [cntL] at this; rw [ite_eq_left (show (W.st t m).pc ∈ barLs 2 by rw [show (W.st t m).pc = _ from a2]; decide)] at this; omega
    obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (show cntL (barLs 2) (W.st t) i2 ≠ 0 by omega)
    have z2 : wp z ∈ barW 2 := by rw [hz]; decide
    have t2 : wp t ∈ barW 2 := (in_bar _ w16).2.2 h8
    obtain ⟨_, _, _, _, _, q, _, _, hq⟩ := bar_back (b := 2) h2 t2 hn'
    obtain ⟨iz, _, _, g1, g2, g3, g4, -⟩ := bar_heard hq (j := cntL (barLs 2) (W.st t) m) (by omega) hc z2
    have g5 := last_same hc.symm h8 (by omega) (by omega) g1 (hp2.mono a1.le) g2 (.inr a2) g3 g4
    rw [a2] at g5
    obtain ⟨j, b3, b4⟩ := poll_there hz hl g1 g2 g5
    exact ⟨z, j, by omega, g2.mono (by omega), b4⟩
/-- **Whoever is past the farewell knows that every thread of warps 4 to 15 of every block has come to its barrier.** -/
theorem all_gone {e2 : W.E} {t : Thread k} {i2 j2 : Nat} {y2 : Ev Loc} (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (ht : Aft W t i2) (v : Thread k) (hv : 4 ≤ wp v) : ∃ I, I < (W.runs v).length ∧ W.Past v I ∧ W.pc v I ∈ barLs 9 := by
  obtain ⟨z', j, hj, hp, hpc⟩ := aft_polled h2 ht
  have hg : (4, 5411) ∈ gates := by decide
  obtain ⟨r, c, m, hr, h5⟩ := gate_heard hg hj hp hpc
  obtain ⟨z, iz, n, a, g1, g2, g3, g4, g5, -⟩ := h5 _ (W.set.cta v)
  have hz := (gate_who hg g2 g3 g4).1
  have h1 := (ep_bars g2 (by rw [g4]; decide)).2
  rw [g4] at h1
  obtain ⟨_, _, _, _, _, q, _, _, hq⟩ := bar_back (b := 9) g5 (by rw [hz]; decide) h1
  obtain ⟨I, _, _, b1, b2, b3, -⟩ := bar_heard hq (j := 0) (by decide) (u := v) g1.symm ((in_bar _ (W.wp_lt v)).2.1 hv)
  exact ⟨I, b1, b2, b3⟩

theorem never {t : Thread k} {i j : Nat} (hi : i ≤ (W.runs t).length) (hj : j ≤ (W.runs t).length) (h : W.pc t i < len) (h' : W.pc t j < len) : cnt (W.st t) len i = cnt (W.st t) len j := by
  have : ∀ {i}, i ≤ (W.runs t).length → W.pc t i < len → ∀ n ≤ i, cnt (W.st t) len n = 0 := fun {i} hi h n => by
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro hn; simp only [cnt, ih (by omega)]; rw [ite_eq_right]; exact fun h5 => (W.way t).goes_len (i := n) (by omega) h5
  rw [this hi h i le_rfl, this hj h' j le_rfl]

/-- **A consumer comes to its barrier from the end's letter**, which it reads before the farewell. -/
theorem read_end {v : Thread k} (hc : Con v) {I : Nat} (hI : I < (W.runs v).length) (hp : W.Past v I) (hpc : W.pc v I ∈ barLs 9) :
    ∃ (r n : Nat) (u : Thread k) (iu : Nat) (e : W.E) (j : Nat) (y : Ev Loc), W.H.ev e = .own v (v, r) j y ∧ Fore W v r ∧ rnd W v r = n + 1 ∧ Told8 W v.1 n 0 0 u iu := by
  have T := W.way v
  -- the branch out of the loop
  obtain ⟨L, b, q, D, m, hx, m1, m2, m3, hw⟩ : ∃ L b q D m, (L, b, q, D) ∈ byes ∧ m < I ∧ W.pc v m = b ∧ W.pc v (m + 1) ≠ b + 1 ∧ ((wp v < 8 ∧ L ≠ 2920) ∨ 8 ≤ wp v ∧ L = 2920) := by
    have by_dom : ∀ {L b q D i}, (L, b, q, D) ∈ byes → i ≤ I → within D (W.pc v i) = true → ∃ m < i, W.pc v m = b ∧ W.pc v (m + 1) ≠ b + 1 := fun {L b q D i} hx hiI hin => by
      obtain ⟨-, t2, t3, -⟩ := bye_text _ hx
      obtain ⟨m, a1, a2, a3⟩ := T.since_dom t2 (show i ≤ _ by omega) hin (T.pc_lt (by omega))
      refine ⟨m, a1, a2, fun h => ?_⟩
      have := a3 (m + 1) (Nat.lt_succ_self m) a1
      rw [show (W.st v (m + 1)).pc = b + 1 from h] at this
      exact Bool.false_ne_true (t3.symm.trans this)
    have h1 := List.all_eq_true.1 con_bars _ hpc
    rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1
    have h2 := List.all_eq_true.1 h1.2 (2 * wp v + rk v) (List.mem_range.2 (by have := W.wp_lt v; have := rk_lt v; omega))
    rw [W.role hI hp h1.1, show (2 * wp v + rk v) / 2 = wp v by have := rk_lt v; omega] at h2
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at h2
    rcases h2 with (((⟨h, h'⟩ | ⟨h, h'⟩) | ⟨h, h'⟩) | ⟨h, h'⟩) | ⟨h, h'⟩
    · obtain ⟨m, a, b, c⟩ := by_dom (.head _) le_rfl (by rw [h]; rfl)
      exact ⟨_, _, _, _, m, .head _, a, b, c, .inl ⟨by omega, by decide⟩⟩
    · obtain ⟨m, a, b, c⟩ := by_dom (.tail _ (.head _)) le_rfl (by rw [h]; rfl)
      exact ⟨_, _, _, _, m, .tail _ (.head _), a, b, c, .inl ⟨by omega, by decide⟩⟩
    · obtain ⟨n, n1, n2, n3, n4, -, -⟩ := arrived W hI.le hp h (by decide) in2346.1 (by decide) (by decide) (by decide)
      have hpr := came_from W n2 n4 (by decide) in2346.2.2
      rw [in2346.2.1] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with h3 | h3 | h3
      · obtain ⟨m, a, b, c⟩ := by_dom (.tail _ (.tail _ (.head _))) (show n ≤ I by omega) (by rw [h3]; rfl)
        exact ⟨_, _, _, _, m, .tail _ (.tail _ (.head _)), by omega, b, c, .inl ⟨by omega, by decide⟩⟩
      · obtain ⟨m, a, b, c⟩ := by_dom (.tail _ (.tail _ (.head _))) (show n ≤ I by omega) (by rw [h3]; rfl)
        exact ⟨_, _, _, _, m, .tail _ (.tail _ (.head _)), by omega, b, c, .inl ⟨by omega, by decide⟩⟩
      · exact ⟨_, _, _, _, n, .tail _ (.tail _ (.tail _ (.head _))), by omega, h3, by rw [n4]; decide, .inl ⟨by omega, by decide⟩⟩
    · exact absurd h' hc.2
    · obtain ⟨m, a, b, c⟩ := by_dom (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) le_rfl (by rw [h]; rfl)
      exact ⟨_, _, _, _, m, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), a, b, c, .inr ⟨h', rfl⟩⟩
  obtain ⟨⟨t1, t2, t3, t4⟩, -, -, -, t5, t6⟩ := bye_text _ hx
  simp only at t1 t2 t3 t4 t5 t6
  have hm : m < (W.runs v).length := by omega
  -- what the load gave is 0
  have h0 : W.ρ v m (ans L 0) % 2 ^ 32 = 0 := by
    split at t5
    · rename_i c q' hl
      rw [Bool.and_eq_true] at t5
      obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 t5.2
      obtain rfl := sameT_eq h2
      have := (took_br hm m2 hl h1).1 m3
      simp only [Term.eval, op_eq] at this
      by_contra h3
      exact this (ite_eq_right (by simpa using h3))
    · cases t5
  obtain ⟨r1, r2, r3, r4⟩ := T.at_ (q := L) hm.le m2 t3 t1 t2
  have r2 : W.pc v (m - (b - L)) = L := r2
  have r5 := T.still' (q := L + 1) hm.le m2 t3 (by omega) (by omega) (t := .var (ans L 0)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
  rw [show m - (b - (L + 1)) = m - (b - L) + 1 by omega] at r5
  change W.ρ v m (ans L 0) = W.ρ v (m - (b - L) + 1) (ans L 0) at r5
  have hrp : W.Past v (m - (b - L) + 1) := hp.mono (by omega)
  have hrI : m - (b - L) < I := by omega
  generalize m - (b - L) = r at *
  have hL : L ∈ [1379, 1688, 2068, 2446, 2920] := by simp only [byes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx ⊢; omega
  -- the load
  have hln := List.all_eq_true.1 bye_lines _ hL
  split at hln
  swap
  · cases hln
  rename_i ds a hl
  rw [blt_dec, decide_eq_true_eq] at hln
  obtain ⟨⟨L', x', mm, aa⟩, i1, i2⟩ := List.any_eq_true.1 t6
  simp only [Bool.and_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at i2
  obtain ⟨⟨rfl, rfl⟩, i3⟩ := i2
  have hd0 : (Instr.dsts (line L').2)[0]? = some ds[0] := by rw [hl]; exact List.getElem?_eq_getElem hln
  obtain ⟨n, y, u, iu, k1, k2, k3⟩ := read_task i1 r3 (hrp r (Nat.lt_succ_self r)) (hrp.mono (Nat.le_succ r)) r2 (j := 0) i3 hd0 (by decide)
  have hy : y = 0 := by
    have h1 := T.gave r3 (k := 0) (r := ds[0]) (by rw [show (W.st v r).pc = L' from r2]; exact hd0) (by decide)
    rw [show (W.st v r).pc = L' from r2, k2, ← r5] at h1
    have h1 : W.ρ v m (ans L' 0) = y := h1
    obtain ⟨-, -, -, -, -, -, ⟨-, tm, -, h3⟩ | ⟨-, h3⟩⟩ := k3
    · have : y < 2 ^ 32 := by rw [h3]; exact Nat.mod_lt _ (by decide)
      rw [h1, Nat.mod_eq_of_lt this] at h0; exact h0
    · exact h3
  subst hy
  -- its event
  obtain ⟨e, j, z, he⟩ : ∃ (e : W.E) (j : Nat) (z : Ev Loc), W.H.ev e = .own v (v, r) j z := by
    have hr := List.getElem?_eq_getElem r3
    have N' := W.nx hr
    have hls : line (W.st v r).pc = _ := (congrArg line r2).trans hl
    have : ∃ z, ((W.runs v)[r].own[0]?).bind (·[0]?) = some z := by
      rcases N'.next with h | h
      · obtain ⟨v', ls, u', pk, -, g2, g3, -⟩ := N'.rec_ld hls h
        have : 0 < ls.length := by
          have hne : ls ≠ [] := by
            rintro rfl
            obtain ⟨n0, hn0⟩ : ∃ n0, ds.length = n0 + 1 := ⟨ds.length - 1, by omega⟩
            rw [hn0] at g2
            simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff, List.range_succ_eq_map, List.mapM_cons, Option.pure_def] at g2
            simp at g2
          exact List.length_pos_iff.2 hne
        rw [g3]
        obtain ⟨l0, ls', rfl⟩ := List.exists_cons_of_length_pos this
        exact ⟨_, rfl⟩
      · rw [(N'.fails hls h).1]; exact ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := this
    obtain ⟨e, he⟩ := hrp r (Nat.lt_succ_self r) ((own_of hr).2 hz)
    exact ⟨e, 0, z, he⟩
  refine ⟨r, n, u, iu, e, j, z, he, ?_, k1, k3⟩
  -- and it is before the farewell
  unfold Fore
  have hcv := hc.1
  rw [ite_eq_right (by omega)]
  rcases hw with ⟨h8, h9⟩ | ⟨h8, h9⟩
  · rw [ite_eq_left h8]
    refine ⟨?_, fun h => by rw [r2] at h; simp only [barLs, List.mem_cons, List.not_mem_nil, or_false] at hL h; omega⟩
    by_contra h1
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero h1
    obtain ⟨j', j1, j2, -⟩ := cntL_last hm'
    have h2 := List.all_eq_true.1 con_bars _ j2
    rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h2
    have h3 := List.all_eq_true.1 h2.2 (2 * wp v + rk v) (List.mem_range.2 (by have := W.wp_lt v; have := rk_lt v; omega))
    rw [show (W.st v j').pc = W.pc v j' from rfl, W.role (show j' < _ by omega) (hrp.mono (by omega)) h2.1, show (2 * wp v + rk v) / 2 = wp v by have := rk_lt v; omega] at h3
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at h3
    have h4 := T.inside fore_text.1 j1 r3.le (T.pc_lt r3) (by change W.pc v j' ∈ _; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (never (by omega) r3.le (T.pc_lt (by omega)) (T.pc_lt r3))
    rw [show (W.st v r).pc = L' from r2] at h4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl <;> cases h4
  · rw [ite_eq_right (by omega)]
    subst h9
    refine ⟨?_, by rw [r2]; decide⟩
    by_contra h1
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero h1
    obtain ⟨j', j1, j2, -⟩ := T.last_visit hm'
    have h4 := T.inside fore_text.2 j1 r3.le (T.pc_lt r3) (by rw [j2]; simp) (never (by omega) r3.le (T.pc_lt (by omega)) (T.pc_lt r3))
    rw [show (W.st v r).pc = 2920 from r2] at h4; cases h4
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.all_gone
#print axioms Lachesis.MegaMoe.World.read_end

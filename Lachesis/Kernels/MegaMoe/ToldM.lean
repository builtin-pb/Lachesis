import Kernels.MegaMoe.PlacesM

/-! # The words by which the blocks tell their counts are safe -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem tell_zero : ((List.range len).all fun p => !zeroSt p || besides p 768 896 && besides p 33536 33664 || match line p with
  | (none, .st .weak (.sp .global) 8 _ [_]) => true
  | (none, .st .weak (.sp .global) 4 _ [_]) => Nat.beq p 608 || (clears.any fun x => Nat.beq x.1 p && !x.2.2.2.2) || (rowLs.any (Nat.beq p) && !Nat.beq p 1124)
  | _ => false) = true := by decide +kernel
theorem tell_read : ((List.range len).all fun p => gwr (line p).2 || [346, 663, 1199, 5473].any (Nat.beq p) || (gtaps (line p).2).all fun y => besideO p y 768 896 && besideO p y 33536 33664) = true := by decide +kernel
theorem wait_role : roleAt 346 = 255 ∧ roleAt 1199 = 16384 := by decide +kernel

/-- The bytes of the two tables of counts. -/
def TellR (o : Nat) : Prop := 768 ≤ o ∧ o < 896 ∨ 33536 ≤ o ∧ o < 33664
def tellS (o : Nat) : Scope := if o < 896 then .gpu else .sys

namespace World
/-- A line that clears one of these words clears it whole. -/
theorem tell_whole {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hz : zeroSt (W.pc t i) = true) {o v j w : Nat} {a x : Src Nat} (hl : line (W.pc t i) = (none, .st .weak (.sp .global) w a [x])) (hv : (W.st t i).val (env k d t) a = some v) (hj : j < w) (h : v + j = bufA k + o) (hs : TellR o) : w = 8 := by
  have hy : (a, w) ∈ gtaps (line (W.pc t i)).2 := by rw [hl]; exact List.mem_singleton.2 (Prod.ext rfl (Nat.mul_one _).symm)
  have ho := List.all_eq_true.1 tell_zero _ (List.mem_range.2 ((W.way t).pc_lt hi))
  rw [show (W.st t i).pc = W.pc t i from rfl, hz] at ho
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at ho
  have off : ∀ {lo hi'}, besides (W.pc t i) lo hi' = true → ¬(lo ≤ o ∧ o < hi') := fun {lo hi'} hb => by
    unfold besides at hb
    rw [Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · have := in_tab hi hp hb hy hv hj h; omega
    · have := in_tab hi hp hb hy hv hj h; omega
  rcases ho with ⟨h1, h2⟩ | ho
  · have := off h1; have := off h2; unfold TellR at hs; omega
  rw [hl] at ho
  split at ho
  · rename_i heq; cases heq; rfl
  · rename_i heq
    cases heq
    exfalso
    simp only [Bool.or_eq_true, Bool.and_eq_true] at ho
    rcases ho with (ho | ho) | ⟨ho, ho'⟩
    · rw [Nat.beq_eq] at ho
      obtain ⟨h3, h4⟩ := loop608 hi.le hp ho
      have h5 := List.all_eq_true.1 (by decide +kernel : ((gtaps (line 608).2).all fun x => (rd (bankAt 608) x.1).any fun t => sameT (strip t) (.disp (.var 108960) 64 0)) = true) (a, 4) (ho ▸ hy)
      obtain ⟨tm, h6, h7⟩ := (Option.any_eq_true _ _).1 h5
      have Nx := W.nx (List.getElem?_eq_getElem hi)
      have h8 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := a) (by rw [show (W.st t i).pc = 608 from ho]; exact h6)
      rw [hv, ← strip_eval, sameT_eq h7, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval] at h8
      have h8 := Option.some.inj h8
      simp only [Term.eval, h4] at h8
      have := (buf_room W).2.1
      unfold TellR at hs; omega
    · obtain ⟨⟨p, v', c, o', two⟩, h1, h2⟩ := List.any_eq_true.1 ho
      simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨a', h4, -, m, h3, h5⟩ := clears_at hi hp h1 hy
      have h9 : 37632 ≤ o' := (by decide : ∀ q ∈ clears, 37632 ≤ q.2.2.2.1) _ h1
      rw [hv] at h4
      have := (Option.some.inj h4).trans h5
      simp only [Bool.cond_false] at this
      unfold TellR at hs; omega
    · obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 ho
      rw [Nat.beq_eq] at h2; subst h2
      obtain ⟨a', h2, h3⟩ := rows_in hi hp h1 hy
      rw [hv] at h2; cases h2
      have h4 := List.all_eq_true.1 (List.all_eq_true.1 _root_.Lachesis.MegaMoe.rows_ok _ h1) _ hy
      rw [Bool.and_eq_true] at h4
      obtain ⟨tm, h6, h7⟩ := (Option.any_eq_true _ _).1 h4.2
      obtain ⟨t', ht⟩ : ∃ t', rowT (W.pc t i) = rowA t' := (row_kinds _ h1).resolve_left fun h => by rw [h] at ho'; cases ho'
      have Nx := W.nx (List.getElem?_eq_getElem hi)
      have h8 := rd_ok Nx.win Nx.lt32 Nx.on.2 h6
      rw [hv, ← strip_eval, sameT_eq h7, ht] at h8
      have h8 := Option.some.inj h8
      have := rowA_low (buf hi.le hp ((by decide : ∀ p ∈ rowLs, 118 ≤ p) _ h1) ((W.way t).pc_lt hi)) (buf_room W).2.1 (h8 ▸ h3.1)
      unfold TellR at hs; omega
  · cases ho

theorem beside_off {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {y : Src Nat × Nat} {lo hi' v j o : Nat} (hb : besideO (W.pc t i) y lo hi' = true) (hv : (W.st t i).val (env k d t) y.1 = some v) (hj : j < y.2) (h : v + j = bufA k + o) : ¬(lo ≤ o ∧ o < hi') := by
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  unfold besideO at hb
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hb
  obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 hb.2
  obtain ⟨r, g3, g4⟩ := (Option.any_eq_true _ _).1 g2
  have hK := known_at hi hp (owed_all TN t i hi.le hp) hb.1
  have hv' := rd_ok Nx.win Nx.lt32 Nx.on.2 g1
  simp only [Bool.or_eq_true, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at g4
  rcases g4 with ⟨g4, g5⟩ | ⟨g4, g5⟩ <;>
  · obtain ⟨z, z1, z2, z3, -⟩ := le_ok (hK.at_ (starts_ok W t) (by simp) g3) g5
    rw [hv, z1, starts_one] at hv'
    have := Option.some.inj hv'
    simp only at z2 z3
    omega

/-- A wait for the total is before the farewell. -/
theorem fore_wait {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 346 ∨ W.pc t i = 1199) : Fore W t i := by
  have hrole := role hi hp (by omega)
  have k1 : ∀ j < 32, Nat.testBit 255 j = true → j < 8 := by decide
  have k2 : ∀ j < 32, Nat.testBit 16384 j = true → j = 14 := by decide
  have a1 := W.wp_lt t
  have a2 := rk_lt t
  rcases h with h | h
  · rw [h, wait_role.1] at hrole
    exact fore_low hi (by have := k1 _ (by omega) hrole; omega) (by omega)
  · rw [h, wait_role.2] at hrole
    exact fore_seven hi (by have := k2 _ (by omega) hrole; omega) h

/-- **Who uses one of these words, and how.** -/
theorem tell_user {l : Loc} {o : Nat} (ho : k.allocLoc 1 (bufA k + o) = some l) (hR : TellR o) {e : W.E} (hl : W.H.In e l) (hi : ¬W.H.IsInit e) : User W l 8 (tellS o) e := by
  have TN := told_all_right W
  have hlow : o < 155357952 := by unfold TellR at hR; omega
  obtain ⟨-, h64, h16⟩ := buf_room W
  by_cases hw : W.H.Writes e
  · obtain ⟨t, i, j, b, rc, g1, g2, g3, g4, ⟨st, g5, g5'⟩, g6 | ⟨x, g6, g7, g8, g9⟩ | ⟨g6, g7, g8⟩⟩ := writer hl hi hw ho hlow
    · -- a zero
      have hil := (List.getElem?_eq_some_iff.1 g2).1
      have Nx := W.nx g2
      obtain ⟨w, a, x, hln⟩ := zero_form Nx.lt g6.1
      obtain ⟨y, v, k1, k2, k3⟩ := store_fp W.set Nx g3 hln rfl g5 g5'
      obtain rfl : ((a, w * 1) : Src Nat × Nat) = y := List.singleton_inj.1 k1
      obtain ⟨v', y', k4, -, k5, k6, k7⟩ := one_write W g2 g3 hln g5 g5'
      obtain rfl : v = v' := Option.some.inj (k2.symm.trans k4)
      obtain ⟨j2, k8, k9⟩ := k3 l (by simp only [Exec.In, Exec.fp, g1] at hl; exact hl)
      have k9 := KLaunch.allocLoc_inj k9 ho
      obtain rfl := tell_whole hil g4 g6.1 hln k4 (by omega) k9 hR
      have hroom : bufA k ≤ v ∧ v + 8 ≤ bufA k + 371311872 := by unfold TellR at hR; omega
      obtain ⟨sm, k10⟩ := zero_write W g2 g3 g6.1 g5 g5'
      have k6 := k6 hroom.1 hroom.2
      rcases b with ⟨fp, op⟩
      simp only at k6 k7 k10
      subst k6
      obtain rfl : op = .write .weak 0 := by rw [k7] at k10 ⊢; injection k10 with _ k10 k11; rw [k11]
      exact ⟨t, i, j, v, _, g1, hroom.1, hroom.2, k5, fun n _ x hx => by simp only [Exec.acc?, g1, Option.mem_def, Option.some.injEq] at hx; subst hx; rfl, .inl ⟨rfl, g6.2⟩⟩
    · have upd : ∀ {o0 y : Nat} {sc : Scope} {bk : Option (Use .thread)} {u : Val}, W.H.ev e = .own t (t, i) 0 (.acc ⟨exw k o0 (ln t), .rmw (.strong (.relaxed, .relaxed) sc) (.atom (.alu (.add 64)) [y] 8) bk u⟩) → sc = tellS o → W.pc t i = 292 ∨ W.pc t i = 306 → (o0 = 768 ∨ o0 = 33536) → User W l 8 (tellS o) e := fun {o0 y sc bk u} he hsc hpc ho0 => by
        have hil := ev_len he
        obtain ⟨w1, w2, -⟩ := few_at hil g4 (by rcases hpc with h | h <;> rw [h] <;> decide)
        refine ⟨t, i, 0, _, _, he, by omega, by omega, by omega, fun n hn x hx => ?_, .inr ⟨by rw [← hsc]; rfl, fun hz h5 _ => ?_⟩⟩
        · have hu : u = .num n := by simpa [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR] using hn
          subst hu
          simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq] at hx
          subst hx; rfl
        · obtain ⟨cz, pz⟩ := write_ordinary hz
          exact fore_aft he hz (fore_low hil (by omega) (by omega)) h5 (by simp [Exec.tcgen05, he]) cz (proxy_own he (by simp)) pz
      have hy := put_tell x g6
      rcases (show W.pc t i = 292 ∧ o < 896 ∨ W.pc t i = 306 ∧ ¬o < 896 by
        rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h | h
        · rw [h2] at g8 g9; exact .inl ⟨g7.symm.trans h1, g9⟩
        · rw [h2] at g8 g9; exact .inr ⟨g7.symm.trans h1, by simp only at g8; omega⟩
        all_goals unfold TellR at hR; omega) with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · obtain ⟨_, _, u, q1, -, q2, -, -, q3⟩ := tells_at g1 r1
        rw [g1] at q3; cases q3
        exact upd g1 (by unfold tellS; rw [ite_eq_left r2]) (.inl r1) (.inl rfl)
      · obtain ⟨_, _, u, q1, -, q2, -, q3⟩ := final_at g1 r1
        rw [g1] at q3; cases q3
        exact upd g1 (by unfold tellS; rw [ite_eq_right r2]) (.inr r1) (.inr rfl)
    · unfold TellR at hR; omega
  · -- a poll
    obtain ⟨t, i, j, b, rc, g1, g2, g3, g4, ⟨st, g5, g5'⟩, g6, g7, y, g8, v, j', g9, g10, g11, g12⟩ := head_use TN hl hi ho hlow
    have hil := (List.getElem?_eq_some_iff.1 g2).1
    have hlt := (W.nx g2).lt
    have hg : gwr (line (W.pc t i)).2 = false := by
      by_contra hg
      have := gwr_writes g2 g3 g6 (by simpa using hg) g5 g5'
      apply hw
      rcases b with ⟨fp, op⟩
      cases op <;> simp [Exec.Writes, Exec.acc?, g1, Op.writes, Op.mapR] at this ⊢
    have hx : ∃ x ∈ [(346, 248, 249, 247), (1199, 889, 890, 888)], W.pc t i = x.1 := by
      have hr := List.all_eq_true.1 tell_read _ (List.mem_range.2 hlt)
      change (gwr (line (W.pc t i)).2 || _ || _) = true at hr
      rw [hg] at hr
      simp only [Bool.false_or, Bool.or_eq_true, List.any_cons, List.any_nil, Bool.or_false, Nat.beq_eq] at hr
      rcases hr with (h | h | h | h) | h
      · exact ⟨_, .head _, h⟩
      · exfalso
        have h : W.pc t i = 663 := h
        obtain ⟨a1, a2, -⟩ := line663
        rw [h, a1, List.mem_singleton] at g8; subst g8
        obtain ⟨e1, h1, s1, h2, h3⟩ := poll663 TN hil g4 h
        have h4 := rd_ok (W.nx g2).win (W.nx g2).lt32 (W.nx g2).on.2 (a := .disp 497 64 0) (by rw [show (W.st t i).pc = 663 from h]; exact a2)
        rw [g9, h3] at h4
        have := Option.some.inj h4
        unfold TellR at hR; omega
      · exact ⟨_, .tail _ (.head _), h⟩
      · exfalso
        obtain ⟨h2, h3⟩ := at5473 hil g4 h y g8
        rw [g9] at h2
        have := Option.some.inj h2
        unfold TellR at hR; omega
      · exfalso
        have h1 := List.all_eq_true.1 h y g8
        rw [Bool.and_eq_true] at h1
        have := beside_off TN hil g4 h1.1 g9 g10 g12
        have := beside_off TN hil g4 h1.2 g9 g10 g12
        unfold TellR at hR; omega
    obtain ⟨x, hx, hpc⟩ := hx
    obtain ⟨l1, l2, l3⟩ := total_waits.1 x hx
    have hln := (congrArg line hpc).trans l1
    rw [hln] at g8
    obtain rfl := List.mem_singleton.1 g8
    simp only at g10 g11 g9
    have h1 : bufA k ≤ v ∧ v + 8 ≤ bufA k + 371311872 := by unfold TellR at hR; omega
    have hsc : tellS o = .sys := by
      unfold tellS
      rw [rd_ok (W.nx g2).win (W.nx g2).lt32 (W.nx g2).on.2 (by rw [show (W.st t i).pc = x.1 from hpc]; exact l2), show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval] at g9
      have h118 : 118 ≤ W.pc t i := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp only at hpc <;> omega
      simp only [Term.eval, op_mov, op_add, op_wide32, buf hil.le g4 h118 hlt, ln_num hil.le] at g9
      have h7 := ln_lt t
      rw [ex_num (by omega) (by omega) h64] at g9
      have := Option.some.inj g9
      rw [ite_eq_right (by omega)]
    rw [hsc]
    have h34 : W.pc t i = 346 ∨ W.pc t i = 1199 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp [hpc]
    exact poll_user g1 hln (.inl rfl) g9 h1.1 h1.2 g11 (by decide) fun hz h5 _ => grid_cross g1 hz (fore_wait hil g4 h34) h5 (spin_ordinary g1 hln) (write_ordinary hz).1

theorem safe_tell {o : Nat} {l : Loc} (ho : k.allocLoc 1 (bufA k + o) = some l) (hR : TellR o) : Safe W l :=
  safe_word (.inr rfl) (by unfold tellS; split <;> [exact .inl rfl; exact .inr rfl]) ho (by unfold TellR at hR; omega) (by unfold TellR at hR; omega) fun hl hi _ => tell_user ho hR hl hi
/-- **The words to which the blocks add their counts are safe.** -/
theorem safe_told (W : World k d C) : SafeBuf W 768 896 := fun _ _ h1 h2 h3 => safe_tell h3 (.inl ⟨h1, h2⟩)
/-- **So are the totals that lanes wait for.** -/
theorem safe_final (W : World k d C) : SafeBuf W 33536 33664 := fun _ _ h1 h2 h3 => safe_tell h3 (.inr ⟨h1, h2⟩)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.safe_told
#print axioms Lachesis.MegaMoe.World.safe_final

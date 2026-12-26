import Kernels.MegaMoe.Plain4

/-! # Which bytes of the buffer a line's own accesses touch -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- A byte in common use. -/
def Common (o : Nat) : Prop := ∃ r ∈ regs, r.1 ≤ o ∧ o < r.2
theorem common_of {r : Nat × Nat} (hr : r ∈ regs) {o : Nat} (h1 : r.1 ≤ o) (h2 : o < r.2) : Common o := ⟨r, hr, h1, h2⟩

/-- **The blocks' words that four stores clear at once.** -/
theorem clears_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {v c o : Nat} {two : Bool} (hc : (W.pc t i, v, c, o, two) ∈ clears) {x : Src Nat × Nat} (hx : x ∈ gtaps (line (W.pc t i)).2) : ∃ a, (W.st t i).val (env k d t) x.1 = some a ∧ x.2 = (bif two then 8 else 4) ∧ ∃ m < 88, a = bufA k + o + (bif two then 8 else 4) * m := by
  have T := W.way t
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 clears_ok _ hc
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hh, h⟩ := h
  have h := List.all_eq_true.1 h x hx
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hn, h⟩ := h
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  have key : ∀ q ∈ clears, 911 < q.1 ∧ q.1 < 965 ∧ (q.2.1 = 114338 ∧ q.2.2.1 = 128 ∨ q.2.1 = 114339 ∧ q.2.2.1 = 256 ∨ q.2.1 = 114340 ∧ q.2.2.1 = 384) ∧ q.2.2.2.1 ≤ 16814848 ∧ q.2.2.2.1 % 8 = 0 := by decide
  obtain ⟨p1, p2, hv, ho, ho8⟩ := key _ hc
  simp only at p1 p2 hv ho ho8
  obtain ⟨-, m2, -, -⟩ := T.at_ (q := 911) hi.le rfl (T.pc_lt hi) (by change headOf (W.pc t i) ≤ 911; omega) p1
  have r := loop911 (i := i - (W.pc t i - 911)) (by omega) m2
  have st : ∀ v, 100000 ≤ v ∨ v < 7388 → W.ρ t i v = W.ρ t (i - (W.pc t i - 911)) v := fun v hv => T.still' (q := 911) hi.le rfl (T.pc_lt hi) (by change headOf (W.pc t i) ≤ 911; omega) p1.le (t := .var v) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; change _ < ans 911 0 ∨ ans (W.pc t i) 8 ≤ v; unfold ans; omega)
  rw [← st 114336 (by decide), ← st 114338 (by decide), ← st 114339 (by decide), ← st 114340 (by decide), ← st 7012 (by decide)] at r
  have hr : (W.ρ t i v + 256) % 2 ^ 32 = (W.ρ t i 7012 + c + W.ρ t i 114336) % 2 ^ 32 := by
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hb := buf hi.le hp (by omega) N.lt
  obtain ⟨hB, h64, h16⟩ := buf_room W
  refine ⟨_, rd_ok N.win N.lt32 N.on.2 h1, ?_⟩
  have h88 := Nat.mod_lt (W.ρ t i v % 2 ^ 32) (show 0 < 88 by decide)
  rw [← strip_eval, sameT_eq h2, adrT, disp_eval]
  refine ⟨hn, _, h88, ?_⟩
  cases two with
  | true =>
    simp only [Bool.cond_true, Term.eval, op_add, op_wide32, hb]
    rw [show (idxT v c).eval (W.ρ t i) = _ from idx_ok hr]
    omega
  | false =>
    simp only [Bool.cond_false, Term.eval, op_add, op_wide32, hb]
    rw [show (idxT v c).eval (W.ρ t i) = _ from idx_ok hr]
    omega

theorem row_low {b x v n : Nat} (h : v = ((b + x % 2 ^ 32 * (4 % 2 ^ 32)) % 2 ^ 64 + 21140224) % 2 ^ 64) (h1 : b ≤ v) (h2 : v + n ≤ b + 22246144) (h3 : b + 371311872 ≤ 2 ^ 64) : b + 21140224 ≤ v := by omega
theorem row_kinds : ∀ p ∈ rowLs, p = 1124 ∨ ∃ t', rowT p = rowA t' := by
  intro p hp
  simp only [rowLs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
theorem line417 : predT 616 = [417] ∧ headOf 627 = 616 ∧ line 417 = (some (307, true), .bra 616) ∧ look (bankAt 417) 307 = some (.binary (.setp .lt 32 false) (.var 105632) (.lit 16)) ∧ (gtaps (line 627).2).all (fun x => Nat.beq x.2 8 && (rd (bankAt 627) x.1).any fun t => sameT (strip t) (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.var 105632) (.lit 8))) (.lit 17152)) 64 0)) = true := by decide +kernel
theorem num627 {b e : Nat} (h : b + 371311872 ≤ 2 ^ 64) (he : e % 2 ^ 32 < 16 % 2 ^ 32) : (((b + e % 2 ^ 32 * (8 % 2 ^ 32)) % 2 ^ 64 + 17152) % 2 ^ 64 + 0) % 2 ^ 64 = b + 17152 + 8 * (e % 2 ^ 32) := by omega
theorem line663a : (gtaps (line 663).2).all (fun x => Nat.beq x.2 4 && (rd (bankAt 663) x.1).any fun t => sameT t addrT) = true := by decide +kernel

namespace World
/-- An expert's total is waited for in the experts' words. -/
theorem at627 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 627) {x : Src Nat × Nat} (hx : x ∈ gtaps (line (W.pc t i)).2) : ∃ e < 16, (W.st t i).val (env k d t) x.1 = some (bufA k + 17152 + 8 * e) ∧ x.2 = 8 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := line417
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hb := buf hi.le hp (by rw [hpc]; decide) N.lt
  obtain ⟨-, h64, -⟩ := buf_room W
  obtain ⟨g1, g⟩ := at_head W hi.le hpc (by decide) a2 (by decide)
  obtain ⟨m, hm⟩ : ∃ m, i - (627 - 616) = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    rw [h] at g1; exact absurd ((W.way t).pc0.symm.trans g1) (by decide)
  rw [hm] at g1 g
  have hml : m < (W.runs t).length := by omega
  have hpr := came_from W hml g1 (by decide) (by decide +kernel)
  rw [a1, List.mem_singleton] at hpr
  have hc := (took_br hml hpr a3 a4).1 (by rw [g1]; decide)
  have he : W.ρ t i 105632 = W.ρ t m 105632 := by
    rw [g _ (.inl (by decide))]
    by_contra h
    have := head_change W hml (v := 105632) (q := 416) (by decide) (by decide +kernel) h
    rw [g1] at this; cases this
  simp only [Term.eval, op_lt] at hc
  have hc := ite10 hc
  rw [hpc] at hx
  have h := List.all_eq_true.1 a5 x hx
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h.2
  have hv := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) x.1 = some tm from (congrArg (fun p => rd (bankAt p) x.1) hpc).trans h1)
  rw [← strip_eval, sameT_eq h2, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval] at hv
  simp only [Term.eval, op_add, op_wide32, hb, he] at hv
  exact ⟨W.ρ t m 105632 % 2 ^ 32, hc, hv.trans (congrArg some (num627 h64 hc)), h.1⟩

/-- The last part waits for the first launch's word. -/
theorem at5473 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5473) : ∀ x ∈ gtaps (line (W.pc t i)).2, (W.st t i).val (env k d t) x.1 = some (bufA k + 128) ∧ x.2 = 8 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := lines_last
  obtain ⟨b1, b2⟩ := terms_last
  intro x hx
  rw [hpc, a7, List.mem_singleton] at hx; subst hx
  have T := W.way t
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hv := rd_ok N.win N.lt32 N.on.2 (a := .disp 4983 64 0) (by rw [show (W.st t i).pc = 5473 from hpc]; exact b2)
  have hc := T.passed1 (i := i) (p := 5473) (q := 5472) (r := 4984) (u := 5474) hi.le hpc (by decide) (by omega) (by decide) a6 b1 (by decide)
  obtain ⟨g1, g⟩ := at_head W hi.le hpc (by decide) a4 (by decide)
  obtain ⟨m, hm⟩ : ∃ m, i - (5473 - 5460) = m + 1 := by
    cases h : i - (5473 - 5460) with
    | zero => rw [h] at g1; exact absurd (T.pc0.symm.trans g1) (by decide)
    | succ m => exact ⟨m, rfl⟩
  rw [hm] at g1 g
  have hml : m < (W.runs t).length := by omega
  have hpm : W.Past t (m + 1) := hp.mono (by omega)
  have hpr := came_from W hml g1 (by decide) (by decide +kernel)
  rw [late_edges.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have key : ∀ z, W.ρ t i 160672 = z → z = 4294967295 → False := fun z h1 h2 => by
    simp only [Term.eval, pickT, h1, h2, minus_one] at hc
    exact pick_none _ hc
  rcases hpr with h | h
  · exact (key _ (g 160672 (.inl (by decide))) (edge_far W hml h g1 rfl late_edges.2.1 rfl)).elim
  · have hrow := row_out (i := m) hml.le (hpm.mono (Nat.le_succ m)) (by rw [h]; decide)
    have hr := (out_room W).2.2.2
    have Nm := W.nx (List.getElem?_eq_getElem hml)
    have hva := rd_ok Nm.win Nm.lt32 Nm.on.2 (a := .disp 4972 64 192106752) (by rw [show (W.st t m).pc = 5459 from h]; exact a2)
    have hb := buf hml.le (hpm.mono (Nat.le_succ m)) (by rw [h]; decide) (by rw [h]; decide)
    have e : (Term.disp (.binary (.add 64) (.unary .mov (.var 1036)) (.binary (.mulWide 32 false) (.var 160416) (.lit 8))) 64 192106752).eval (W.ρ t m) = bufA k + 192106752 + 8 * W.ρ t m 160416 := by
      rw [show (192106752 : Int) = ((192106752 : Nat) : Int) from rfl, disp_eval]
      simp only [Term.eval, op_add, op_mov, op_wide32, hb]
      exact exp_num h64 (hrow.trans_le hr)
    rw [e] at hva
    obtain ⟨ev, n, h1, h2⟩ := ld_head hml hpm (by rw [h]; exact a1) hva (exp_room h16 (hrow.trans_le hr)).1 (exp_room h16 (hrow.trans_le hr)).2.1 (exp_room h16 (hrow.trans_le hr)).2.2 (by decide)
    obtain ⟨f1, f2, f3⟩ := read_facts h1
    have h3 := expert_word (row := W.ρ t m 160416) W hrow (show 4 ≤ 8 by decide) f1 f2 f3
    have h4 := (W.set.host.experts _ hrow).1
    have h5 : W.ρ t i 160672 = n % 2 ^ 32 := by
      rw [g 160672 (.inl (by decide)), (W.way t).enters' hml h g1 rfl a3]
      have : bump 5459 (W.st t (m + 1)) (W.ρ t m) 43772 = W.ρ t (m + 1) 43772 := by rw [ans_is W hml (by decide) (by rw [h]; decide), h]; rfl
      change bump 5459 (W.st t (m + 1)) (W.ρ t m) 43772 = _
      rw [this, ans_is W hml (by decide) (by rw [h]; decide), h, a1]
      change ((W.st t (m + 1)).regs 4970).getD 0 = _
      rw [h2, Option.getD_some, show 8 * 4 = 32 by rfl]
    rw [show (256 : Nat) ^ 4 = 2 ^ 32 by norm_num] at h3
    have hx : W.ρ t i 160672 < 16 := by
      rcases h4 with h4 | h4
      · rw [h5, h3, Nat.mod_eq_of_lt (h4.trans (by decide))]; exact h4
      · exact (key _ h5 (by rw [h3, h4]; decide)).elim
    have hb' := buf hi.le hp (by rw [hpc]; decide) (by rw [hpc]; decide)
    have e2 : (Term.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.shl 64) (.ternary .selp (.unary (.cvt 64 32 false) (.binary (.shr 32 false) (.var 160672) (.lit 4))) (.lit 0) pickT) (.lit 3))) (.lit 128)) 64 0).eval (W.ρ t i) = bufA k + 128 := by
      rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
      simp only [Term.eval, op_add, op_sel, op_cvt, op_shr _ _ _ (show 4 ≤ 32 by decide) (show 4 < 2 ^ 32 by decide), hb']
      exact last_num h64 hx
    rw [e2] at hv
    exact ⟨hv, rfl⟩

/-- **The bytes of the buffer that a line's own accesses touch**: in common use, or the host's, which it only loads; or it stores the output. -/
theorem own_regs {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v j : Nat} (hv : (W.st t i).val (env k d t) y.1 = some v) (hj : j < y.2) :
    (∃ o, Common o ∧ v + j = bufA k + o) ∨ (∃ o, 155611392 ≤ o ∧ o < 192314112 ∧ v + j = bufA k + o ∧ ldW (line (W.pc t i)).2 = true) ∨ ∃ j' < Arr.size k .output, v + j = Arr.output.addr k + j' ∧ gwr (line (W.pc t i)).2 = true := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have hO := owed_all TN t i hi.le hp
  have T' := told_all TN (fun _ _ => no_trap) hi hp
  have hok := regs_ok N.lt
  change regOk (W.pc t i) = true at hok
  unfold regOk at hok
  simp only [Bool.or_eq_true] at hok
  rcases hok with ((hc | hc) | hc) | hc
  · rw [List.isEmpty_iff] at hc; rw [hc] at hy; cases hy
  · obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 hc
    rw [Nat.beq_eq] at h2
    rw [← h2] at h1
    -- a store below the pool is in its table
    have low : W.pc t i ∈ second ∨ W.pc t i = 335 → (∃ o, Common o ∧ v + j = bufA k + o) := fun hs => by
      have hno : W.pc t i ∉ outLs := by
        rcases hs with h | h
        · exact (by decide : ∀ p ∈ second, p ∉ outLs) _ h
        · rw [h]; decide
      obtain ⟨v', e1, e2⟩ := gaddr_all hi hp T' hno y hy
      rw [hv] at e1; cases e1
      have h3 : v + j = bufA k + (v + j - bufA k) := by have := e2.1; omega
      refine ⟨v + j - bufA k, ?_, h3⟩
      by_cases ho : v + j - bufA k < 192314112
      · have hw : gwr (line (W.pc t i)).2 = true := by
          rcases hs with h | h
          · exact (by decide +kernel : ∀ p ∈ second, gwr (line p).2 = true) _ h
          · rw [h]; decide +kernel
        rcases put_by hi hp hw hy hv hj h3 ho with ⟨hz, -⟩ | ⟨x, h4, -, h5, h6⟩ | ⟨-, h5, h6⟩
        · exfalso
          rcases hs with h | h
          · rw [hand_zero _ (List.mem_append_left _ h)] at hz; cases hz
          · rw [h] at hz; exact absurd hz (by decide +kernel)
        · obtain ⟨r, r1, r2, r3⟩ := put_regs x h4
          exact common_of r1 (by omega) (by omega)
        · exact common_of (r := (21140224, 22246144)) (by decide) h5 h6
      · have := e2.2.1
        exact common_of (r := (192314112, 371311872)) (by decide) (by omega) (by change _ < 371311872; omega)
    rcases byHand_all _ h1 with h | h | h | h | h | h | h | ⟨⟨p', v', c, o, two⟩, h3, h4⟩
    · exact .inl (low (.inl h))
    · exact .inl (low (.inr h))
    · -- the loop at 608
      left
      have h3 := List.all_eq_true.1 (by decide +kernel : ((gtaps (line 608).2).all fun x => Nat.beq x.2 4 && (rd (bankAt 608) x.1).any fun t => sameT (strip t) (.disp (.var 108960) 64 0)) = true) y (h ▸ hy)
      rw [Bool.and_eq_true, Nat.beq_eq] at h3
      obtain ⟨tm, h5, h6⟩ := (Option.any_eq_true _ _).1 h3.2
      obtain ⟨h7, h8⟩ := loop608 hi.le hp h
      have e := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) y.1 = some tm from (congrArg (fun p => rd (bankAt p) y.1) h).trans h5)
      rw [hv, ← strip_eval, sameT_eq h6, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval] at e
      simp only [Term.eval, h8, Option.some.injEq] at e
      have h9 := h3.1
      exact ⟨21009152 + 4 * W.ρ t i 108961 + j, common_of (r := (21009152, 21013472)) (by decide) (by change 21009152 ≤ _; omega) (by change _ < 21013472; omega), by omega⟩
    · -- a row's word
      left
      have h3 := List.all_eq_true.1 line663a y (h ▸ hy)
      rw [Bool.and_eq_true, Nat.beq_eq] at h3
      obtain ⟨tm, h5, h6⟩ := (Option.any_eq_true _ _).1 h3.2
      obtain ⟨e, he, s, hs, hadr⟩ := poll663 TN hi hp h
      have hNe := TN.each e (by omega)
      have e1 := rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) y.1 = some tm from (congrArg (fun p => rd (bankAt p) y.1) h).trans h5)
      rw [hv, sameT_eq h6, hadr] at e1
      have e1 := Option.some.inj e1
      have h9 := h3.1
      exact ⟨21140224 + 4 * (17280 * e + s) + j, common_of (r := (21140224, 22246144)) (by decide) (by change 21140224 ≤ _; omega) (by change _ < 22246144; omega), by omega⟩
    · left
      obtain ⟨e1, e2⟩ := at5473 hi hp h y hy
      rw [hv] at e1; cases e1
      exact ⟨128 + j, common_of (r := (128, 136)) (by decide) (by change 128 ≤ _; omega) (by change _ < 136; omega), by omega⟩
    · -- a table is cleared, or a total's word
      left
      obtain ⟨a, g1, g2⟩ := rows_in hi hp h hy
      rw [hv] at g1; cases g1
      have h3 := List.all_eq_true.1 (List.all_eq_true.1 MegaMoe.rows_ok _ h) y hy
      rw [Bool.and_eq_true, Nat.beq_eq] at h3
      obtain ⟨tm, h5, h6⟩ := (Option.any_eq_true _ _).1 h3.2
      have e := rd_ok N.win N.lt32 N.on.2 h5
      have hb := buf hi.le hp ((by decide : ∀ p ∈ rowLs, 118 ≤ p) _ h) N.lt
      rw [hv, ← strip_eval, sameT_eq h6] at e
      have e := Option.some.inj e
      rcases row_kinds _ h with h7 | ⟨t', h7⟩
      · obtain ⟨m, st⟩ := at_head W (q := 1121) hi.le h7 (by decide) (by decide +kernel) (by decide)
        have hA := head1121 (i := i - (1124 - 1121)) (by omega) (hp.mono (Nat.sub_le ..)) m
        rw [← st 3 (.inr (by decide)), ← st 284 (.inr (by decide))] at hA
        rw [h7] at e h3
        have e2 := cntA_eval hb h64 (exp_eval hA) (by omega)
        have e : v = cntA.eval (W.ρ t i) := e
        have h9 : y.2 = 8 := h3.1
        exact ⟨17152 + 8 * (4 * W.ρ t i 3 + W.ρ t i 284 - 4) + j, common_of (r := (17152, 17280)) (by decide) (by change 17152 ≤ _; omega) (by change _ < 17280; omega), by omega⟩
      · rw [h7, rowA, show (21140224 : Int) = ((21140224 : Nat) : Int) from rfl, disp_eval] at e
        simp only [Term.eval, op_add, op_wide32, hb] at e
        have h8 := row_low e g2.1 g2.2.1 h64
        have := g2.2.1
        exact ⟨v + j - bufA k, common_of (r := (21140224, 22246144)) (by decide) (by change 21140224 ≤ _; omega) (by change _ < 22246144; omega), by omega⟩
    · -- the output
      right; right
      obtain ⟨a, w, m, g1, g2, g3, g4, g5⟩ := outs_in hi hp h hy
      rw [hv] at g1; cases g1
      refine ⟨16 * m + j, ?_, by omega, (by decide +kernel : ∀ p ∈ outLs, gwr (line p).2 = true) _ h⟩
      change _ < 2 * 2048 * rows k
      have := Nat.mul_le_mul_left 256 g5; omega
    · left
      obtain ⟨a, g1, g2, m, g3, g4⟩ := clears_at hi hp (v := v') (c := c) (o := o) (two := two) (h4 ▸ h3) hy
      rw [hv] at g1; cases g1
      obtain ⟨r, r1, r2, r3⟩ := (by decide : ∀ q ∈ clears, ∃ r ∈ regs, r.1 ≤ q.2.2.2.1 ∧ q.2.2.2.1 + (bif q.2.2.2.2 then 8 else 4) * 88 ≤ r.2) _ h3
      simp only at r2 r3
      refine ⟨o + (bif two then 8 else 4) * m + j, common_of r1 (by omega) ?_, by omega⟩
      cases two <;> simp only [Bool.cond_true, Bool.cond_false] at * <;> omega
  · left
    rw [Nat.beq_eq] at hc
    obtain ⟨e, he, e1, e2⟩ := at627 hi hp hc hy
    rw [hv] at e1; cases e1
    exact ⟨17152 + 8 * e + j, common_of (r := (17152, 17280)) (by decide) (by change 17152 ≤ _; omega) (by change _ < 17280; omega), by omega⟩
  · rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq, Bool.or_eq_true] at hc
    obtain ⟨h118, hc⟩ := hc
    have hs := starts_ok W t
    have K := known_at hi hp hO h118
    rcases hc with hc | hc
    · exfalso
      obtain ⟨c, h3, h4⟩ := List.any_eq_true.1 hc
      rw [blt_dec, decide_eq_true_eq] at h4
      obtain ⟨c0, h5, h6⟩ := List.mem_flatMap.1 h3
      have := K.cons hs (pos := false) (by simp [K.past c0 h5]) c h6
      have h7 := this.1.trans this.2
      omega
    · have h2 := List.all_eq_true.1 hc y hy
      rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h2
      obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 h2.2
      obtain ⟨r, g3, g4⟩ := (Option.any_eq_true _ _).1 g2
      have hv' := rd_ok N.win N.lt32 N.on.2 g1
      rw [Bool.or_eq_true] at g4
      rcases g4 with g4 | g4
      · obtain ⟨⟨lo, hi'⟩, r1, r2⟩ := List.any_eq_true.1 g4
        rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at r2
        obtain ⟨z, z1, z2, z3, -⟩ := le_ok (K.at_ hs (by simp) g3) r2.2
        rw [hv, z1, starts_one] at hv'
        have := Option.some.inj hv'
        have z2 : lo ≤ z := z2
        have z3 : z ≤ hi' - y.2 := z3
        have := r2.1
        exact .inl ⟨z + j, common_of r1 (by omega) (by change _ < hi'; omega), by omega⟩
      · rw [Bool.and_eq_true] at g4
        obtain ⟨z, z1, z2, z3, -⟩ := le_ok (K.at_ hs (by simp) g3) g4.2
        rw [hv, z1, starts_one] at hv'
        have := Option.some.inj hv'
        have z2 : 155611392 ≤ z := z2
        have z3 : z ≤ 192314112 - y.2 := z3
        exact .inr (.inl ⟨z + j, by omega, by omega, by omega, g4.1⟩)
end World
end Lachesis.MegaMoe

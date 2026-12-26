import Kernels.MegaMoeEightGpus.Truth

/-! # A thread's warp, rank and lane, and its small numbers, wherever it is -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem masks_low : ((List.range 24).all fun p => (line p).2.mask.isNone || Nat.beq p 23) = true := by decide +kernel

theorem raw_ok {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') {t : Term} (h : raw s.pc = some t) : (((Instr.dsts (line s.pc).2)[0]?).bind s'.regs).getD 0 = t.eval ρ := by
  unfold raw at h
  split at h
  · rename_i o d xs hl
    cases ho : detOp o with
    | false => rw [ho] at h; cases h
    | true =>
      rw [ho, Bool.cond_true] at h
      obtain ⟨ts, h1, h2⟩ := N.alu hl ho
      rw [h1] at h
      rw [hl]
      simp only [Instr.dsts, List.getElem?_cons_zero, Option.bind_some, h2, Option.getD_some]
      split at h <;> first | (rename_i heq; cases heq; cases h; rfl) | cases h
  · cases h

namespace World

/-- A line at which its thread may meet its warp lies behind the first two of a later call. -/
theorem past_skip {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (h : (line (W.pc t i)).2.mask.isSome) : skip (env k t) ≤ i := by
  by_contra hn
  have h1 := ((W.way t).before (i := i) (by omega) hi).1
  have h2 : skip (env k t) ≤ 2 := by unfold skip; split <;> omega
  have h3 : ∀ j < 2, (line (6503 + j)).2.mask.isSome = false := by decide +kernel
  have h4 := h3 i (by omega)
  rw [← h1] at h4
  exact Bool.false_ne_true (h4.symm.trans h)

/-- The rank of a thread's block in its pair. -/
abbrev _root_.Lachesis.MegaMoeEightGpus.rk (t : Thread k) : Nat := t.1.val % 2

theorem at23 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : W.pc t i = 23) : (W.st t i).meets = 0 ∧ (W.st t (i + 1)).meets = 1 := by
  have T := W.way t
  have hi' : i < (W.runs t).length := hi
  have h2k : skip (env k t) ≤ 2 := by unfold skip; split <;> omega
  have low : ∀ {i}, i ≤ (W.runs t).length → W.pc t i < 24 ∨ i < skip (env k t) → (W.st t i).meets = 0 := by
    intro i
    induction i with
    | zero => intro _ _; change (W.st t 0).meets = 0; rw [T.start.1]; rfl
    | succ i ih =>
      intro hi hp
      have N := T.nx (i := i) (by omega)
      by_cases hs : i < skip (env k t)
      · have h1 := (T.before hs (by omega)).1
        have h3 : ∀ j < 2, (line (6503 + j)).2.mask = none := by decide +kernel
        rw [N.meets0 (by rw [h1]; exact h3 i (by omega))]
        exact ih (by omega) (.inr hs)
      have hp : W.pc t (i + 1) < 24 := hp.resolve_right (by omega)
      by_cases h1 : W.pc t i < 24
      · have h2 : W.pc t i ≠ 23 := by
          intro h2
          rcases T.goes (i := i) (by omega) with h3 | ⟨h3, -⟩
          · change (W.st t (i + 1)).pc < 24 at hp; rw [h3] at hp; have := T.code.cases; omega
          · rw [show (W.st t i).pc = 23 from h2] at h3
            have : (W.st t (i + 1)).pc = 24 := by
              have h4 : Warp.succs 23 (line 23).1 (line 23).2 = [24] := by decide +kernel
              rw [h4] at h3; simpa using h3
            change (W.st t (i + 1)).pc < 24 at hp; omega
        have h3 := List.all_eq_true.1 masks_low _ (List.mem_range.2 h1)
        rw [Bool.or_eq_true, Nat.beq_eq] at h3
        rw [N.meets0 (Option.isNone_iff_eq_none.1 (h3.resolve_right h2))]
        exact ih (by omega) (.inl h1)
      · exfalso
        have := T.past23 (i := i) (by omega) (by omega) (by change ¬(W.st t i).pc < 24 at h1; omega) (m := i + 1) (by omega) hi
        change (W.st t (i + 1)).pc < 24 at hp; omega
  have h0 := low hi'.le (.inl (by omega))
  refine ⟨h0, ?_⟩
  have N := T.nx hi'
  have hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
    refine N.takes ?_
    obtain ⟨g, i0, hl⟩ : ∃ g i0, line (W.st t i).pc = (g, i0) := ⟨_, _, rfl⟩
    have hl' : line (W.st t i).pc = (none, .shfl .idx 27 28 (.reg 26) (.imm 0) (.imm 31) (.imm 4294967295)) := by rw [show (W.st t i).pc = 23 from h]; decide +kernel
    obtain ⟨m, v, h1, h2, h3⟩ := N.mask_full hl' rfl
    obtain ⟨tm, -, hva⟩ := N.reads hl' (.reg 26) (by simp [Guard.srcs, Instr.srcs])
    obtain ⟨q, hq⟩ := meetStep_some (e := env k t) (s := W.st t i) (i := .shfl .idx 27 28 (.reg 26) (.imm 0) (.imm 31) (.imm 4294967295)) (x := tm.eval (W.ρ t i) % 2 ^ 32) (ord := false) (told := ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩) (pick := .all) (rest := []) (so := none) (ok := true) h1 h2 h3
    refine N.valid_of hl' (told := ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩) (pick := .all) (q := q) ?_
    change (W.st t i).regs 26 = _ at hva
    simp only [Instr.step, TState.val, hva, Option.bind_eq_bind, Option.bind_some, Option.map_none]
    exact hq
  obtain ⟨g, i0, hc, F⟩ := stepFacts hv
  rw [N.fetch, show (W.st t i).pc = 23 from h, show line 23 = (none, .shfl .idx 27 28 (.reg 26) (.imm 0) (.imm 31) (.imm 4294967295)) by decide +kernel] at hc
  cases hc
  rw [F.meets, h0]; rfl

theorem after23 {t : Thread k} {i : Nat} (hs : skip (env k t) ≤ i) (hi : i ≤ (W.runs t).length) (h : 24 ≤ W.pc t i) : ∃ j < i, W.pc t j = 23 := by
  have T := W.way t
  induction i, hs using Nat.le_induction with
  | base => change 24 ≤ (W.st t _).pc at h; rw [T.at_skip hi] at h; omega
  | succ i hs ih =>
    have hi : i + 1 ≤ (W.runs t).length := hi
    by_cases h1 : 24 ≤ W.pc t i
    · obtain ⟨j, h2, h3⟩ := ih (by change i ≤ (W.runs t).length; omega) h1; exact ⟨j, by omega, h3⟩
    · refine ⟨i, by omega, ?_⟩
      have h : 24 ≤ (W.st t (i + 1)).pc := h
      have h1 : ¬24 ≤ (W.st t i).pc := h1
      change (W.st t i).pc = 23
      have h : ((List.range 24).all fun p => plain (line p).2 && !(line p).2.holds) = true := by decide +kernel
      have h8 := List.all_eq_true.1 h _ (List.mem_range.2 (by omega : (W.st t i).pc < 24))
      rw [Bool.and_eq_true, Bool.not_eq_true'] at h8
      have := (T.nx (by omega : i < (W.runs t).length)).straight (g := (line (W.st t i).pc).1) (i := (line (W.st t i).pc).2) rfl h8.1 (.inl h8.2)
      omega

/-- Whoever offers at a warp's first meeting is at line 23. -/
theorem offer23 {t : Thread k} {i : Nat} {r : Rec} (hr : (W.runs t)[i]? = some r) (h : W.pc t i = 23) {l : Loc} {o x : Offer} {y : Offers} {q : Fin 32} (hm : MeetR r l o y) (hx : y q = some x) : x.site = 23 ∧ x.arg = wp t := by
  have hi : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨-, hl, -⟩ := meets_at hr hm
  obtain ⟨a, b, h5⟩ := hm
  obtain ⟨v, i', a', b', y', e2, hq⟩ := (W.met _ _ _ _ _ _ _ ((own_of hr).2 h5) q x).1 hx
  obtain ⟨v, rfl⟩ := Crew.whose W.later e2 (l := .meet t.1 (wp t) full (W.st t i).meets) (by rw [hl]; exact List.mem_singleton_self _)
  obtain ⟨r', hr'⟩ : ∃ r', (W.runs v)[i']? = some r' := by
    simp only [ownAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at e2; exact e2.imp fun _ h => h.1
  obtain ⟨g1, g2, g3, g4, -⟩ := meets_at hr' ⟨a', b', (own_of hr').1 e2⟩
  rw [hl, (at23 hi h).1] at g2
  obtain ⟨c1, c2, -, c3⟩ := Front.Loc.meet.inj (Prod.mk.inj g2).2
  have hil : i' < (W.runs v).length := (List.getElem?_eq_some_iff.1 hr').1
  have hp : W.pc v i' = 23 := by
    by_cases h6 : 24 ≤ W.pc v i'
    · exfalso
      obtain ⟨j, h7, h8⟩ := after23 (past_skip hil.le g1) hil.le h6
      have h9 := (at23 (show j < (W.runs v).length from lt_trans h7 hil) h8).2
      have := (W.way v).mono (W.way v).code (W.way v).small (i := j + 1) (j := i') (by omega) hil.le
      omega
    · have h3 := List.all_eq_true.1 masks_low (W.pc v i') (List.mem_range.2 (by omega))
      rw [Bool.or_eq_true, Nat.beq_eq] at h3
      exact h3.resolve_left (by intro h; rw [Option.isNone_iff_eq_none] at h; rw [h] at g1; cases g1)
  have N' := W.nx hr'
  have hl' : line (W.st v i').pc = (none, .shfl .idx 27 28 (.reg 26) (.imm 0) (.imm 31) (.imm 4294967295)) := by rw [show (W.st v i').pc = 23 from hp]; decide +kernel
  have g5 := g4 (by rw [show line (W.pc v i') = _ from hl']; rfl)
  rw [show line (W.pc v i') = _ from hl'] at g5
  obtain ⟨tm, h10, h11⟩ := N'.reads hl' (.reg 26) (by simp [Guard.srcs, Instr.srcs])
  simp only [argOf, h11, Option.map_some, Option.some.injEq] at g5
  have h12 : rd (bankAt 23) (.reg 26) = some (.binary (.shr 32 false) (.unary .mov (.var 1)) (.lit 5)) := by decide +kernel
  rw [show (W.st v i').pc = 23 from hp] at h10
  obtain rfl := Option.some.inj (h12.symm.trans h10)
  refine ⟨g3.trans hp, ?_⟩
  rw [← g5]
  have h13 : W.ρ v i' 1 = v.2.val := by
    rw [((W.tape v).inv hil.le).2.2 1 (by decide)]
    change ((env k v).start.regs 1).getD 0 = _
    rw [W.set.initial v]; rfl
  simp only [Term.eval, h13, AluOp.apply]
  have := W.set.tid v
  have c2 : t.2.val / 32 = v.2.val / 32 := c2
  change _ = t.2.val / 32
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_eq_div_pow]
  rw [show Nat.min (5 % 2 ^ 32) 32 = 5 by decide]
  omega

theorem line23 : line 23 = (none, .shfl .idx 27 28 (.reg 26) (.imm 0) (.imm 31) (.imm 4294967295)) := by decide +kernel

theorem good23 {t : Thread k} {i : Nat} {r : Rec} (hr : (W.runs t)[i]? = some r) (h : W.pc t i = 23) (hd : W.Done t i) : r.fails = false := by
  rcases W.X.whole with hw | hw
  swap
  · rw [fails_iff]
    intro st hst hf
    obtain ⟨a, h1⟩ := List.mem_iff_getElem?.1 hst
    obtain ⟨b, h2⟩ := List.mem_iff_getElem?.1 hf
    obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rw [h1]; exact h2) : ownAt W.X.all t i a b = some .fail)
    exact hw he
  have N := W.nx hr
  have hl := (show line (W.st t i).pc = line 23 by rw [show (W.st t i).pc = 23 from h]).trans line23
  refine N.meets_well hl rfl rfl (fun hm q x hx => ?_) trivial (W.set.lanes t) ?_
  · have := offer23 hr h hm hx
    exact ⟨this.1.trans h.symm, fun hk => by simp [askI] at hk⟩
  · rintro ⟨k', sm, v, hk⟩ l o y h
    obtain ⟨-, rfl, -⟩ := meets_at hr h
    rw [W.set.peers, meet_word] at hk
    obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rw [hk]; rfl) : ownAt W.X.all t i k' 0 = some _)
    obtain ⟨a, b, h'⟩ := h
    exact Crew.instance_full W.set W.later W.met W.he covered W.ha ((own_of hr).2 h') he

/-- The first meeting tells each lane its warp's number. -/
theorem warp_told {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : W.pc t i = 23) (hd : W.Done t i) : (W.st t (i + 1)).regs 27 = some (wp t) := by
  have hr : (W.runs t)[i]? = some (W.runs t)[i] := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hl := (show line (W.st t i).pc = line 23 by rw [show (W.st t i).pc = 23 from h]).trans line23
  have hf := good23 hr h hd
  obtain ⟨told, pick, hst⟩ := N.took hl hf
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
  obtain ⟨va, hva, vb, hvb, vc, hvc, hst⟩ := hst
  cases hvb; cases hvc
  obtain ⟨u, h1, h2, h3⟩ := meet_gives hst hf
  obtain ⟨o, h4, rfl⟩ := Option.map_eq_some_iff.1 h1
  rw [h2]
  simp only [set_regs, show (27 : Nat) ≠ 28 by decide, ite_false, ite_true, Option.some.injEq]
  exact (offer23 hr h h3 h4).2

/-- Who a thread is, from its first meeting on, to its end. -/
theorem fit_from {t : Thread k} {i : Nat} (hs : skip (env k t) ≤ i) (hi : i ≤ (W.runs t).length) (hc : W.Past t i) (h : 24 ≤ W.pc t i) :
    Fit (wp t) (rk t) (ln t) (W.ρ t i) ∧ (W.pc t i < tlen → (roleAt (W.pc t i)).testBit (2 * wp t + rk t) = true) := by
  classical
  have T := W.way t
  have hlt := W.set.tid t
  have hw : wp t < 16 := by change t.2.val / 32 < 16; omega
  have hr2 : rk t < 2 := Nat.mod_lt _ (by decide)
  have hl32 : ln t < 32 := Nat.mod_lt _ (by decide)
  have low : ∀ {j}, j ≤ (W.runs t).length → W.ρ t j 4 = rk t * 2 ^ 24 ∧ W.ρ t j 0 = rk t ∧ W.ρ t j 1 = t.2.val ∧ W.ρ t j 2 = ln t := fun hj => by
    obtain ⟨-, h1, h2⟩ := T.inv hj
    refine ⟨h1.trans (W.set.window t), ?_, ?_, ?_⟩ <;> rw [h2 _ (by decide)]
    all_goals change ((env k t).start.regs _).getD 0 = _; rw [W.set.initial t]; rfl
  -- records up to `i`, as a run of its own
  have role : ∀ {j}, skip (env k t) ≤ j → j ≤ i → 24 ≤ W.pc t j → W.ρ t j 284 = wp t ∧ (W.pc t j < tlen → (roleAt (W.pc t j)).testBit (2 * wp t + rk t) = true) := by
    intro j hs hj hp
    have h1 := T.role (I := i) (j := 2 * wp t + rk t) hi (by omega) (fun j hj => by rw [(low hj).2.1]; omega) (fun j hj hp => by
      rw [warp_told (lt_of_lt_of_le hj hi) hp (hc _ hj)]; exact congrArg some (by omega)) hs hj hp
    exact ⟨h1.1.trans (by omega), h1.2⟩
  have base : ∀ {j}, skip (env k t) ≤ j → j ≤ i → 24 ≤ W.pc t j → ∀ u, isBase u = true → W.ρ t j u = laneNums (wp t) (rk t) (ln t) u := fun hs hj hp u hu => by
    obtain ⟨h4, h0, h1, h2⟩ := low (hj.trans hi)
    have h284 := (role hs hj hp).1
    simp only [isBase, Bool.or_eq_true, blt_dec, beq_dec, decide_eq_true_eq] at hu
    have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 284 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact h0
    · rw [h1]; change _ = 32 * (t.2.val / 32) + t.2.val % 32; omega
    · exact h2
    · exact h4
    · exact h284
  have h2k : skip (env k t) ≤ 2 := by unfold skip; split <;> omega
  have small : ∀ {j}, j ≤ i → ∀ v n, smallOf v = some n → W.ρ t j v ≤ n := by
    intro j
    induction j with
    | zero =>
      intro _ v n hv
      rw [T.start.2]
      have : ∀ x ∈ smalls, 5 ≤ x.1 := by decide +kernel
      have := this _ (small_mem hv)
      simp only [first, show ¬v < 4 by omega, show ¬v = 4 by omega, ite_false]; omega
    | succ j ih =>
      intro hj v n hv
      have hjl : j < (W.runs t).length := lt_of_lt_of_le hj hi
      have ih := ih (by omega)
      have N := T.nx hjl
      have ok : smallOk v n = true := List.all_eq_true.1 smalls_ok _ (small_mem hv)
      unfold smallOk at ok
      -- what the line gives
      have given : ∀ v n, smallOf v = some n → bump (W.pc t j) (W.st t (j + 1)) (W.ρ t j) v ≤ n := by
        intro v n hv
        have ok : smallOk v n = true := List.all_eq_true.1 smalls_ok _ (small_mem hv)
        unfold smallOk at ok
        by_cases hr : ans (W.pc t j) 0 ≤ v ∧ v < ans (W.pc t j) 8
        · have hvl : v < 100000 := by have := N.lt; change ans (W.st t j).pc 0 ≤ v ∧ v < ans (W.st t j).pc 8 at hr; unfold ans at hr; unfold len at this; omega
          rw [blt_dec, decide_eq_true hvl, Bool.cond_true] at ok
          simp only [Bool.and_eq_true, ble_dec, beq_dec, decide_eq_true_eq] at ok
          obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := ok
          have hp : (v - 100) / 8 = W.pc t j := by unfold ans at hr; omega
          rw [hp] at o3 o4
          split at o4
          · rename_i tm htm
            have hs : skip (env k t) ≤ j := by
              by_contra hs
              have h1 := (T.before (i := j) (by omega) hjl.le).1
              have h3 : ∀ m < 2, raw (6503 + m) = none := by decide +kernel
              rw [show W.pc t j = 6503 + j from h1, h3 j (by omega)] at htm; cases htm
            have hlt := T.lt_text hs hjl
            obtain rfl : v = ans (W.pc t j) 0 := by unfold ans at hr ⊢; omega
            have hx := raw_ok N htm
            simp only [bump, hr, and_self, ite_true, Nat.sub_self]
            rw [hx]
            exact upTo_ok o4 ⟨base hs (by omega) o3, ih⟩ ((role hs (by omega) o3).2 hlt) hr2 hw hl32
          · cases o4
        · simp only [bump, hr, ite_false]; exact ih v n hv
      by_cases ho : ownBy (W.pc t (j + 1)) v = true
      · rcases T.goes hjl with h1 | ⟨h1, -⟩
        · rw [T.ownBy_end h1] at ho; cases ho
        · have hs : skip (env k t) ≤ j := by
            by_contra hs
            have h2 := (T.before (i := j) (by omega) hjl.le).1
            have h3 : ∀ m < 2, ∀ q ∈ Warp.succs (6503 + m) (line (6503 + m)).1 (line (6503 + m)).2, ((cutOf q).all fun B => Nat.ble B.hi B.lo) = true := by decide +kernel
            rw [h2] at h1
            have h4 := h3 j (by omega) _ h1
            unfold ownBy at ho
            split at ho
            · rename_i B hB
              rw [show cutOf (W.st t (j + 1)).pc = some B from hB] at h4
              have h4 : B.hi ≤ B.lo := by simpa [ble_dec] using h4
              simp only [owns, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at ho; omega
            · cases ho
          have hlt := T.lt_text hs hjl
          have hq := (N.on.1.next h1).2.1
          have h2 := own_head ho hq
          have h3 := T.owned ho hq
          rw [blt_dec, decide_eq_false (by omega), Bool.cond_false, h2] at ok
          simp only at ok
          have hc' : (cutOf (W.pc t (j + 1))).isSome := by unfold ownBy at ho; split at ho <;> [(rename_i B hB; rw [hB]; rfl); cases ho]
          have h4 := List.all_eq_true.1 ok _ (predT_ok hlt h1 hc')
          rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h4
          obtain ⟨h5, h6⟩ := h4
          split at h6
          · rename_i w tm hf
            have h7 := List.find?_some hf
            rw [Nat.beq_eq] at h7
            simp only at h7; subst h7
            rw [T.enters hjl (List.mem_of_find?_eq_some hf)]
            refine upTo_ok h6 ⟨fun u hu => ?_, given⟩ ((role hs (by omega) h5).2 hlt) hr2 hw hl32
            have hul : ¬(ans (W.st t j).pc 0 ≤ u ∧ u < ans (W.st t j).pc 8) := by
              have h5 : 24 ≤ (W.st t j).pc := h5
              simp only [isBase, Bool.or_eq_true, blt_dec, beq_dec, decide_eq_true_eq] at hu
              unfold ans; omega
            simp only [bump, hul, ite_false]
            exact base hs (by omega) h5 u hu
          · cases h6
      · have : W.ρ t (j + 1) v = bump (W.pc t j) (W.st t (j + 1)) (W.ρ t j) v := by
          rw [T.move hjl, enter_other fun B hB => ?_]
          have ho := Bool.eq_false_iff.2 ho
          unfold ownBy at ho; rw [show cutOf (W.pc t (j + 1)) = some B from hB] at ho; exact ho
        rw [this]; exact given v n hv
  exact ⟨⟨base hs le_rfl h, small le_rfl⟩, (role hs le_rfl h).2⟩

/-- **Who a thread is** at any line behind its warp's first meeting. -/
theorem fit {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hc : W.Past t i) (h : 24 ≤ W.pc t i ∧ W.pc t i < 6503) :
    Fit (wp t) (rk t) (ln t) (W.ρ t i) ∧ (roleAt (W.pc t i)).testBit (2 * wp t + rk t) = true := by
  have := fit_from ((W.way t).skip_le hi h.2) hi hc h.1
  exact ⟨this.1, this.2 h.2⟩
end World
end Lachesis.MegaMoeEightGpus

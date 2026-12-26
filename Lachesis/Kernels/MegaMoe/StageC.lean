import Kernels.MegaMoe.StageB

/-! # The records at a stage's words, as the plan has them -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem tiles_at : ([(1518, 122272), (1522, 123040), (1777, 127392), (1817, 127392), (1857, 127392), (1897, 127392), (1782, 128160), (1822, 128160), (1862, 128160), (1902, 128160)].all fun (p, v) => match line p with
    | (none, .cpBulk .cluster (.sp .global) _ src (.tile [_]) (some _) none false) => decide (mapv p src = some v)
    | _ => false) = true := by decide +kernel
theorem said1523 : ∃ sem sp y a tx, line 1523 = (none, .arrive sem sp y a (.imm 1) tx) ∧ rd (bankAt 1523) tx = some (.binary (.add 32) (.binary (.and 32) (.binary (.shl 32) (.binary (.add 32) (.var 11164) (.lit 15)) (.lit 6)) (.lit 4294966272)) (.lit 1024)) := ⟨_, _, _, _, _, rfl, by decide +kernel⟩
theorem said_num : ∀ r < 241, (((((r + 15) % 2 ^ 32 * 2 ^ 6) % 2 ^ 32 &&& 4294966272) % 2 ^ 32 + 1024) % 2 ^ 32) % 2 ^ 32 = 64 * ((r + 15) / 16 * 16) + 1024 := by decide +kernel

namespace World
theorem posted_one {c n x y y' : Nat} (h : Posted W c n x y) (h' : Posted W c n x y') : y = y' := by
  obtain ⟨u, iu, h⟩ := h
  obtain ⟨u', iu', h'⟩ := h'
  obtain ⟨rfl, rfl⟩ := told_one h h'
  obtain ⟨-, -, -, -, -, -, h⟩ := h
  obtain ⟨-, -, -, -, -, -, h'⟩ := h'
  rcases h with ⟨h1, tm, h2, rfl⟩ | ⟨h1, rfl⟩ <;> rcases h' with ⟨h1', tm', h2', rfl⟩ | ⟨h1', rfl⟩
  · rw [h2] at h2'; cases h2'; rfl
  · rw [h1] at h1'; cases h1'
  · rw [h1] at h1'; cases h1'
  · rfl
theorem rowsAt_eq {c n r : Nat} (h1 : 1 ≤ r) (h2 : r ≤ 240) (h : Posted W c n 5 r) : rowsAt W c n = r := by
  have he : ∃ r, 1 ≤ r ∧ r ≤ 240 ∧ Posted W c n 5 r := ⟨r, h1, h2, h⟩
  unfold rowsAt; rw [dite_eq_left he]
  exact posted_one he.choose_spec.2.2 h
theorem rowsAt_in (W : World k d C) (c n : Nat) : 1 ≤ rowsAt W c n ∧ rowsAt W c n ≤ 240 := by
  unfold rowsAt; split
  · rename_i h; exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
  · decide
theorem tileB_in (W : World k d C) (c n : Nat) : 0 < tileB W c n ∧ tileB W c n ≤ 15360 := by
  have := rowsAt_in W c n; unfold tileB; omega

/-- At its arrival or a copy in step `g`, the tokens' loader is in round `g / 16`, whose task has these rows. -/
theorem token_step (TN : Totals W N) {t : Thread k} {i g : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : 1501 ≤ W.pc t i ∧ W.pc t i < 1534) (hw : wp t = 4) (hg : stp W t i = g + 1) :
    64 * ((W.ρ t i (ans 1383 0) + 15) / 16 * 16) = tileB W t.1 (g / 16) ∧ W.ρ t i (ans 1383 0) < 241 := by
  have hs : standAt (walkOf (wp t) (rk t)).T (W.pc t i) = some (.by_ [123809] (List.range 16) 1) := by
    rw [hw]
    have : ∀ p < 1534, 1501 ≤ p → standAt laT.T p = some (.by_ [123809] (List.range 16) 1) := by
      intro p h1 h2
      have : ∀ j < 33, standAt laT.T (1501 + j) = some (.by_ [123809] (List.range 16) 1) := by
        intro j hj; interval_cases j <;> rfl
      have := this (p - 1501) (by omega)
      rwa [show 1501 + (p - 1501) = p by omega] at this
    exact this _ hpc.2 hpc.1
  obtain ⟨J, ⟨x, h1, h2, rfl⟩, h3⟩ := stands ⟨by omega, by omega⟩ hi hp hs
  rw [List.mem_range] at h1
  obtain ⟨n, a1, a2, a3, a4, -⟩ := token_rows TN hi hp (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega)
  have hn : g / 16 = n := by omega
  rw [hn, tileB, rowsAt_eq a3 a4 a2]
  exact ⟨rfl, by omega⟩

theorem _root_.Lachesis.MegaMoe.full_roles : (fullL.all fun (p, j) => Nat.ble 24 p && placeL.any (fun y => Nat.beq y.1 p && (y.2.1 == Nat.beq j 2) && Nat.beq y.2.2.1 205664 && Nat.beq y.2.2.2 4) && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || (Nat.beq w (if j = 2 then 6 else if j = 0 ∨ j = 3 ∨ j = 4 then 4 else 5) && (!Nat.beq j 2 || Nat.beq r 1))) = true := by decide +kernel
theorem full_role {p j : Nat} (hx : (p, j) ∈ fullL) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) :
    24 ≤ p ∧ (p, Nat.beq j 2, 205664, 4) ∈ placeL ∧ wp t = (if j = 2 then 6 else if j = 0 ∨ j = 3 ∨ j = 4 then 4 else 5) ∧ (j = 2 → rk t = 1) := by
  have h := List.all_eq_true.1 full_roles _ hx
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨⟨p', l', b', n'⟩, h4, h5⟩ := List.any_eq_true.1 h2
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h5
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h5
  have h6 := List.all_eq_true.1 (List.all_eq_true.1 h3 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  have h7 := role hi hp (by rw [hpc]; exact h1)
  rw [hpc] at h7
  rw [h7, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h6
  exact ⟨h1, h4, h6.1, fun hj => h6.2.resolve_left fun h => h hj⟩

/-- **The record of an update of a word that says a stage is full**, in step `g`. -/
theorem full_rec (TN : Totals W N) {p j : Nat} (hx : (p, j) ∈ fullL) {t : Thread k} {i g : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (hg : stp W t i = g + 1) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) :
    (∃ sem u, (j < 3 ∧ sem = semA (Nat.beq j 2)) ∧ rc = ⟨[[.acc ⟨mb (if j = 2 then ld t.1 else t.1) (205664 + 8 * (g % 5)), .rmw sem (updOf W t.1 g j) (some .ret) u⟩]], []⟩) ∨
    3 ≤ j ∧ ∃ a1 a2 rest u, rc = ⟨[[.issue .bulkMb]], [[a1, a2, .signal (mb t.1 (205664 + 8 * (g % 5))) (updOf W t.1 g j) u] ++ rest]⟩ ∧ a1.op.writes = false ∧ (∀ s q w v, a2.op ≠ .rmw s q w v) ∧ (∀ a ∈ rest, ∀ s q w v, a.op ≠ .rmw s q w v) ∧ ∀ a, a = a2 ∨ a ∈ rest → ∀ c o, 205568 ≤ o → o < 205936 → sm c o ∉ a.fp := by
  obtain ⟨h24, hpl, hw, hrk⟩ := full_role hx hi hp hpc
  have hoff : (stp W t i + 4) % 5 = g % 5 := by omega
  by_cases hj : j < 3
  · left
    have ha : ∃ x, (p, Nat.beq j 2, 205664, x) ∈ (1523, false, 205664, 0) :: arrL ∧ (p = 1523 ↔ j = 0) ∧ (j = 1 → x = 16896) ∧ (j = 2 → x = 0) := by
      have : ∀ y ∈ fullL, y.2 < 3 → ∃ x ∈ [0, 16896], (y.1, Nat.beq y.2 2, 205664, x) ∈ (1523, false, 205664, 0) :: arrL ∧ (y.1 = 1523 ↔ y.2 = 0) ∧ (y.2 = 1 → x = 16896) ∧ (y.2 = 2 → x = 0) := by decide +kernel
      obtain ⟨x, -, h⟩ := this _ hx hj; exact ⟨x, h⟩
    obtain ⟨x, h1, h2, h3, h4⟩ := ha
    obtain ⟨sem, sp, y, a, tx, vt, u, h5, h6, h7, h8⟩ := stage_arr h1 hi hp hpc hr hv
    refine ⟨_, u, ⟨hj, rfl⟩, ?_⟩
    rw [h8, hoff]
    have e1 : (if Nat.beq j 2 = true then ld t.1.val else t.1.val) = if j = 2 then ld t.1.val else t.1.val := by simp only [Nat.beq_eq]
    have e2 : Upd.mb 1 ((vt % 2 ^ 32 : Nat) : Int) = updOf W t.1 g j := by
      have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj3 with rfl | rfl | rfl
      · obtain rfl := h2.2 rfl
        obtain ⟨sem', sp', y', a', tx', k1, k2⟩ := said1523
        rw [h5] at k1; cases k1
        have N' := W.nx hr
        have k3 := rd_ok N'.win N'.lt32 N'.on.2 (by rw [show (W.st t i).pc = 1523 from hpc]; exact k2)
        rw [h6] at k3
        obtain ⟨b1, b2⟩ := token_step TN hi hp (by rw [hpc]; decide) (by simpa using hw) hg
        have k4 := said_num _ b2
        rw [Option.some.inj k3]
        simp only [Term.eval, op_add, op_and, op_shl _ _ _ (show 6 ≤ 32 by decide) (show 6 < 2 ^ 32 by decide)]
        rw [show W.ρ t i 11164 = W.ρ t i (ans 1383 0) from rfl, k4, b1]; rfl
      · rw [h7 (fun h => by have := h2.1 h; omega), h3 rfl]; rfl
      · rw [h7 (fun h => by have := h2.1 h; omega), h4 rfl]; rfl
    rw [e1, e2]
  · right
    refine ⟨by omega, ?_⟩
    have hj7 : ∀ y ∈ fullL, y.2 < 7 := by decide
    have hj7 := hj7 _ hx
    have hc : ∃ v, (p, v) ∈ [(1518, 122272), (1522, 123040), (1777, 127392), (1817, 127392), (1857, 127392), (1897, 127392), (1782, 128160), (1822, 128160), (1862, 128160), (1902, 128160)] ∧ (v = 122272 ↔ j = 3) ∧ (v = 123040 ↔ j = 4) ∧ (v = 127392 ↔ j = 5) ∧ (v = 128160 ↔ j = 6) ∧ (v = 122272 → p = 1518) := by
      have : ∀ y ∈ fullL, 3 ≤ y.2 → ∃ v ∈ [122272, 123040, 127392, 128160], (y.1, v) ∈ [(1518, 122272), (1522, 123040), (1777, 127392), (1817, 127392), (1857, 127392), (1897, 127392), (1782, 128160), (1822, 128160), (1862, 128160), (1902, 128160)] ∧ (v = 122272 ↔ y.2 = 3) ∧ (v = 123040 ↔ y.2 = 4) ∧ (v = 127392 ↔ y.2 = 5) ∧ (v = 128160 ↔ y.2 = 6) ∧ (v = 122272 → y.1 = 1518) := by decide +kernel
      obtain ⟨v, -, h⟩ := this _ hx (by omega : 3 ≤ j); exact ⟨v, h⟩
    obtain ⟨v, h1, c3, c4, c5, c6, c18⟩ := hc
    have h2 := List.all_eq_true.1 tiles_at _ h1
    obtain ⟨-, a, h3, h4⟩ := place_at hpl hi hp hpc
    simp only at h2
    split at h2
    swap
    · cases h2
    rename_i dst src b0 mb0 hl
    rw [decide_eq_true_eq] at h2
    rw [hl] at h3
    obtain rfl : mb0 = a := Option.some.inj h3
    have T := W.way t
    have hj2 : Nat.beq j 2 = false := by rw [beq_dec]; exact decide_eq_false (by omega)
    rw [hj2, hoff] at h4
    have hroom : ∀ m, (env k d t).tmap (2 ^ 42 + W.ρ t i v) = some m → m.room ≤ bif big (W.pc t i) then 16384 else 1024 := by
      intro m hm
      have hL : ∃ L n R, kinds v = some (L, n, R) ∧ W.ρ t i v ∈ L ∧ v ∈ [122272, 123040, 127392, 128160] ∧ R ≤ bif big p then 16384 else 1024 := by
        have dom : ∀ {H v0 : Nat} {l : List (Nat × Nat)} {L : List Nat}, constOk v0 H L = true → domOk H l = true → within l p = true → W.ρ t i v0 ∈ L := fun h1 h2 h3 => T.consts h1 hi.le (.inl (T.dom h2 hi.le (by rw [show (W.st t i).pc = p from hpc]; exact h3) (T.pc_lt hi)))
        have hj4 : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
        rcases hj4 with rfl | rfl | rfl | rfl
        · obtain rfl := c3.2 rfl
          obtain rfl := c18 rfl
          exact ⟨_, _, _, rfl, named_ok TN.toLanes (sums_given TN) hi hp hpc, by simp, by decide⟩
        · obtain rfl := c4.2 rfl
          exact ⟨_, _, _, rfl, dom c1423 dom1423 ((by decide : ∀ y ∈ fullL, y.2 = 4 → within [(1424, 1555)] y.1 = true) _ hx rfl), by simp, (by decide : ∀ y ∈ fullL, y.2 = 4 → 1024 ≤ bif big y.1 then 16384 else 1024) _ hx rfl⟩
        · obtain rfl := c5.2 rfl
          exact ⟨_, _, _, rfl, dom c1709 dom1709 ((by decide : ∀ y ∈ fullL, y.2 = 5 → within [(1555, 1681), (1710, 1917)] y.1 = true) _ hx rfl), by simp, (by decide : ∀ y ∈ fullL, y.2 = 5 → 16384 ≤ bif big y.1 then 16384 else 1024) _ hx rfl⟩
        · obtain rfl := c6.2 rfl
          exact ⟨_, _, _, rfl, dom c1721 dom1721 ((by decide : ∀ y ∈ fullL, y.2 = 6 → within [(1555, 1681), (1722, 1917)] y.1 = true) _ hx rfl), by simp, (by decide : ∀ y ∈ fullL, y.2 = 6 → 512 ≤ bif big y.1 then 16384 else 1024) _ hx rfl⟩
      obtain ⟨L, n, R, k1, k2, k3, k4⟩ := hL
      obtain ⟨m', k5, -, k6, -⟩ := kind_map (k := k) (C := C) k3 k1 k2
      rw [Setup.tmap (t := t) W.set k5] at hm; cases hm
      rw [hpc]; exact k6.trans k4
    have hneg : ∃ n, (W.ρ t i v, n) ∈ bringL ∧ Upd.mb 0 (-(n : Int)) = updOf W t.1 g j := by
      have hj4 : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      have mapin : ∀ {L : List Nat} {x n : Nat}, x ∈ L → (∀ y ∈ L, (y, n) ∈ bringL) → (x, n) ∈ bringL := fun h h' => h' _ h
      rcases hj4 with rfl | rfl | rfl | rfl
      · obtain rfl := c3.2 rfl
        obtain rfl := c18 rfl
        obtain ⟨b1, -⟩ := token_step TN hi hp (by rw [hpc]; decide) (by simpa using hw) hg
        have := token_map TN hi hp (by rw [hpc]; decide)
        rw [b1] at this; exact ⟨_, this, rfl⟩
      · obtain rfl := c4.2 rfl
        have hin : within [(1424, 1555)] (W.st t i).pc = true := by
          rw [show (W.st t i).pc = p from hpc]
          have : ∀ y ∈ fullL, y.2 = 4 → within [(1424, 1555)] y.1 = true := by decide
          exact this _ hx rfl
        exact ⟨1024, mapin (T.consts c1423 hi.le (.inl (T.dom dom1423 hi.le hin (T.pc_lt hi)))) (by decide +kernel), rfl⟩
      · obtain rfl := c5.2 rfl
        have hin : within [(1555, 1681), (1710, 1917)] (W.st t i).pc = true := by
          rw [show (W.st t i).pc = p from hpc]
          have : ∀ y ∈ fullL, y.2 = 5 → within [(1555, 1681), (1710, 1917)] y.1 = true := by decide
          exact this _ hx rfl
        exact ⟨16384, mapin (T.consts c1709 hi.le (.inl (T.dom dom1709 hi.le hin (T.pc_lt hi)))) (by decide +kernel), rfl⟩
      · obtain rfl := c6.2 rfl
        have hin : within [(1555, 1681), (1722, 1917)] (W.st t i).pc = true := by
          rw [show (W.st t i).pc = p from hpc]
          have : ∀ y ∈ fullL, y.2 = 6 → within [(1555, 1681), (1722, 1917)] y.1 = true := by decide
          exact this _ hx rfl
        exact ⟨512, mapin (T.consts c1721 hi.le (.inl (T.dom dom1721 hi.le hin (T.pc_lt hi)))) (by decide +kernel), rfl⟩
    obtain ⟨n, h5, h6⟩ := hneg
    have := tile_rec hi hr hv ((congrArg line hpc).trans hl) (c := t.1) (o := 205664 + 8 * (g % 5)) (by rw [hpc]; exact h2) h5 (fun a ha => by
      rw [h4] at ha; cases ha
      have := mb_both W.set t (c := t.1) rfl (o := 205664 + 8 * (g % 5)) (by unfold smBytes; omega) (by omega)
      exact this) hp (by rw [hpc]; exact h24) hroom
    rw [h6] at this; exact this
end World
end Lachesis.MegaMoe

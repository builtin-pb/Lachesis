import Kernels.MegaMoe.Owed

/-! # The rows that a lane copies lie in the buffer

A lane copies for its warp: its mate, lane 0 or 1, tells the address in two halves. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem op_pack (x y : Nat) : AluOp.apply (.pack 32) [x, y] = y % 2 ^ 32 * 2 ^ 32 + x % 2 ^ 32 := by
  change cat 32 y x = _
  unfold cat
  rw [Nat.mul_comm, Nat.add_comm]
theorem halves (v : Nat) (h : v < 2 ^ 64) : v / 2 ^ 32 % 2 ^ 32 % 2 ^ 32 * 2 ^ 32 + v % 2 ^ 32 % 2 ^ 32 = v := by omega
theorem idx_src : ∀ l < 32, ∀ q < 32, (shflSrc .idx l q 31).1 % 32 = q := by decide

/-- A number that a line gives, once it has. -/
theorem ans_is (W : World k d C) {t : Thread k} {j v : Nat} (hj : j < (W.runs t).length) (hv : v < 100000) (h1 : ans (W.pc t j) 0 ≤ v ∧ v < ans (W.pc t j) 8) : W.ρ t (j + 1) v = (((Instr.dsts (line (W.pc t j)).2)[v - ans (W.pc t j) 0]?).bind (W.st t (j + 1)).regs).getD 0 := by
  have T := W.way t
  have e : W.ρ t (j + 1) v = bump (W.pc t j) (W.st t (j + 1)) (W.ρ t j) v := by
    rw [T.move hj, enter_other fun B hB => ?_]
    by_contra ho
    have ho : ownBy (W.pc t (j + 1)) v = true := by unfold ownBy; rw [show cutOf (W.pc t (j + 1)) = some B from hB]; exact Bool.eq_true_of_not_eq_false ho
    rcases T.goes hj with h2 | ⟨h2, -⟩
    · unfold ownBy at ho; rw [show W.pc t (j + 1) = len from h2, show cutOf len = none by decide +kernel] at ho; cases ho
    · have := T.owned ho ((T.nx hj).on.1.next h2).2.1; omega
  rw [e]; simp only [bump, h1, and_self, ite_true]

/-- The copies' lines, where their lane starts to hear the address, whose it is, and what. -/
def fromT (r : Nat) (K : Nat) : Term := .binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.var r) (.lit 2048))) (.lit K)
def poolT (r : Nat) (K : Nat) : Term := .binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.binary (.sub 32) (.var r) (.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var r) (.lit 1665926709)) (.lit 13)) (.lit 21120))) (.lit 2048))) (.lit K)
def rowL : List (Nat × Nat × Nat × Term) := [(438, 424, 0, fromT 105127 155611392), (537, 521, 0, poolT 105125 192314112), (700, 686, 0, fromT 110243 155611392), (716, 702, 1, fromT 110243 155611392), (804, 788, 0, poolT 110241 192314112), (823, 807, 1, poolT 110241 192314112)]
def rowLine (s q lo : Nat) (X : Term) : Bool := match line s with
  | (none, .shfl .idx x p a (.imm q') (.imm 31) _) => Nat.beq q q' && !(Nat.beq x p) && (rd (bankAt s) a).any fun t => sameT t (.part X lo 32)
  | _ => false
def copyLine (p s : Nat) : Bool := match line p with
  | (_, .cpBulk dw _ dst src (.bytes n) _ _ _) => (rd (bankAt p) (if dw = .cluster then src else dst)).any (fun t => sameT t (.disp (.binary (.pack 32) (.var (ans s 0)) (.var (ans (s + 1) 0))) 64 0)) && (rd (bankAt p) n).any fun t => sameT t (.lit 2048)
  | _ => false
def rowOk (x : Nat × Nat × Nat × Term) : Bool := match x with
  | (p, s, q, X) => Nat.ble (headOf p) s && Nat.blt (s + 1) p && Nat.blt q 32 && Nat.blt p len && Nat.ble 118 s && rowLine s q 0 X && rowLine (s + 1) q 32 X && Nat.ble (headOf (s + 1)) s && X.avoids (ans s 0) (ans (s + 1) 8) && copyLine p s &&
    (rngAt (allAt facts (ranges ++ owed) s) s [] X).any (·.le ⟨1, 0, 371309824, 16, 0⟩)
theorem rowL_ok : (rowL.all rowOk) = true := by decide +kernel
def copies : List Nat := [438, 537, 700, 716, 804, 823, 5507, 5613]
theorem copies_ok : ((List.range len).all fun p => match (line p).2 with | .cpBulk _ _ _ _ (.bytes _) _ _ _ => copies.any (Nat.beq p) | _ => true) = true := by decide +kernel

namespace World
/-- What a lane hears from lane `q`: that lane's number at the same meeting. -/
theorem shfl_lane {t : Thread k} {i q : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hd : W.Done t i) {x p : Nat} {a m : Src Nat} (hq : q < 32) (hl : line (W.pc t i) = (none, .shfl .idx x p a (.imm q) (.imm 31) m)) (hxp : x ≠ p) :
    ∃ (u : Thread k) (i' : Nat) (tm : Term), u.1 = t.1 ∧ wp u = wp t ∧ ln u = q ∧ i' < (W.runs u).length ∧ W.Past u i' ∧ (W.st u i').meets = (W.st t i).meets ∧ W.pc u i' = W.pc t i ∧ rd (bankAt (W.pc t i)) a = some tm ∧ (W.st t (i + 1)).regs x = some (tm.eval (W.ρ u i') % 2 ^ 32) := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hf := W.all_good hr (by rw [hl]; rfl) hd hp
  obtain ⟨told, pick, hs⟩ := N.took hl hf
  have hs0 := hs
  simp only [Instr.step] at hs
  replace hs := bind_iff.1 hs; obtain ⟨va, hva, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨vb, hvb, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨vc, hvc, hs⟩ := hs
  cases hvb; cases hvc
  obtain ⟨u0, h1, h2, h3⟩ := meet_gives (by fullmask) hs hf
  obtain ⟨f, h4, rfl⟩ := Option.map_eq_some_iff.1 h1
  have hln : (env k d t).lane.val < 32 := (env k d t).lane.isLt
  have hsrc : (shflSrc .idx (env k d t).lane q 31).1 % 32 = q := idx_src _ hln q hq
  have hsite := meet_site hs hf h4
  obtain ⟨sm, v, hw⟩ := meet_wait (by fullmask) hs hf
  obtain ⟨u, i', r', g1, g2, g3, g4, g5, g6, g7, y', g8⟩ := offer_of hr hd ⟨1, sm, v, hw⟩ h3 h4
  obtain ⟨-, -, -, g9, -⟩ := meets_at g4 g8
  have hpc : W.pc u i' = W.pc t i := g7.trans hsite
  have hiu := (List.getElem?_eq_some_iff.1 g4).1
  have hlu : line (W.pc u i') = (none, .shfl .idx x p a (.imm q) (.imm 31) m) := by rw [hpc]; exact hl
  have g10 := g9 (by rw [hlu]; rfl)
  rw [hlu] at g10
  obtain ⟨tm, h5, h6⟩ := (W.nx g4).reads hlu a (by simp [Instr.srcs])
  refine ⟨u, i', tm, g1, g2, g3.trans hsrc, hiu, g5, g6, hpc, by rw [← hpc]; exact h5, ?_⟩
  rw [h2]
  simp only [argOf, h6, Option.map_some, Option.some.injEq] at g10
  simp only [set_regs, hxp, ite_false, ite_true, g10]

theorem row_heard {t : Thread k} {i s q lo : Nat} {X : Term} (h : rowLine s q lo X = true) (hq : q < 32) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = s) :
    ∃ (u : Thread k) (i' : Nat), u.1 = t.1 ∧ wp u = wp t ∧ ln u = q ∧ i' < (W.runs u).length ∧ W.Past u i' ∧ (W.st u i').meets = (W.st t i).meets ∧ W.pc u i' = s ∧ W.ρ t (i + 1) (ans s 0) = (Term.part X lo 32).eval (W.ρ u i') % 2 ^ 32 := by
  unfold rowLine at h
  split at h
  swap
  · cases h
  rename_i x p a q' m hl
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_dec, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨rfl, h1⟩, h2⟩ := h
  obtain ⟨tm, h3, h4⟩ := (Option.any_eq_true _ _).1 h2
  obtain rfl := sameT_eq h4
  subst hpc
  obtain ⟨u, i', tm, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := shfl_lane hi (hp.mono (Nat.le_succ i)) (hp i (Nat.lt_succ_self i)) hq hl h1
  obtain rfl := Option.some.inj (g8.symm.trans h3)
  refine ⟨u, i', g1, g2, g3, g4, g5, g6, g7, ?_⟩
  have hlt : ans (W.pc t i) 0 < 100000 := by have := (W.nx (List.getElem?_eq_getElem hi)).lt; change W.pc t i < len at this; unfold ans; unfold len at this; omega
  rw [ans_is W hi hlt ⟨le_rfl, by unfold ans; omega⟩, hl, Nat.sub_self]
  change ((W.st t (i + 1)).regs x).getD 0 = _
  rw [g9]; rfl

theorem meets_next {u : Thread k} {j : Nat} (hj : j < (W.runs u).length) (hp : W.Past u (j + 1)) (hm : (line (W.pc u j)).2.mask.isSome) : (W.st u (j + 1)).meets = (W.st u j).meets + 1 :=
  (prem W).counts (List.getElem?_eq_getElem hj) hm trivial (hp.mono (Nat.le_succ j)) (W.clean (hp.mono (Nat.le_succ j)))
/-- A thread has its meetings one after the other. -/
theorem meet_inj {u : Thread k} {i j : Nat} (hi : i < (W.runs u).length) (hj : j < (W.runs u).length) (hp : W.Past u (i + 1)) (hp' : W.Past u (j + 1)) (hm : (line (W.pc u i)).2.mask.isSome) (hm' : (line (W.pc u j)).2.mask.isSome) (h : (W.st u i).meets = (W.st u j).meets) : i = j := by
  have key : ∀ {i j}, i < (W.runs u).length → j < (W.runs u).length → W.Past u (i + 1) → (line (W.pc u i)).2.mask.isSome → (W.st u i).meets = (W.st u j).meets → ¬i < j := fun {i j} hi hj hp hm h hlt => by
    have h1 := meets_next hi hp hm
    have h2 := (W.way u).mono (W.way u).code (W.way u).small (i := i + 1) (j := j) hlt hj.le
    omega
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h1 (key hi hj hp hm h)
  · exact h1
  · exact absurd h1 (key hj hi hp' hm' h.symm)

theorem rowLine_meet {s q lo : Nat} {X : Term} (h : rowLine s q lo X = true) : (line s).2.mask.isSome := by
  unfold rowLine at h
  split at h
  · rename_i hl; rw [hl]; rfl
  · cases h

/-- A copied row's address is what the lane that tells it makes of its own numbers. -/
theorem row_heard2 {t : Thread k} {i p s q : Nat} {X : Term} {P : Nat → Prop} (hx : (p, s, q, X) ∈ rowL) (HX : ∀ (u : Thread k) (j : Nat), j < (W.runs u).length → W.Past u j → W.pc u j = s → ∃ y, X.eval (W.ρ u j) = bufA k + y ∧ P y) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) :
    ∃ y, W.ρ t i (ans s 0) = (bufA k + y) % 2 ^ 32 ∧ W.ρ t i (ans (s + 1) 0) = (bufA k + y) / 2 ^ 32 % 2 ^ 32 ∧ P y := by
  have h := List.all_eq_true.1 rowL_ok _ hx
  simp only [rowOk, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, h6⟩, h7⟩, h8⟩, h9⟩, -⟩, -⟩ := h
  have T := W.way t
  obtain ⟨m1, m2, m3, m4⟩ := T.at_ (q := s) hi.le hpc h4 h1 (by omega)
  obtain ⟨n1, n2, n3, n4⟩ := T.at_ (q := s + 1) hi.le hpc h4 (by omega) h2
  have e0 : i - (p - s) + 1 = i - (p - (s + 1)) := by omega
  obtain ⟨u, i', a1, a2, a3, a4, a5, a6, a7, a8⟩ := row_heard h6 h3 m3 (hp.mono (by omega)) m2
  obtain ⟨u2, i2, b1, b2, b3, b4, b5, b6, b7, b8⟩ := row_heard h7 h3 n3 (hp.mono (by omega)) n2
  obtain rfl : u = u2 := thr_ext (by rw [a1, b1]) (a2.trans b2.symm) (a3.trans b3.symm)
  obtain ⟨c1, c2, c3, c4⟩ := (W.way u).at_ (q := s) b4.le b7 (by omega) h8 (by omega)
  rw [show s + 1 - s = 1 by omega] at c1 c2 c3 c4
  have k1 := meets_next m3 (hp.mono (by omega)) (by rw [show W.pc t _ = s from m2]; exact rowLine_meet h6)
  rw [e0] at k1
  have hd : W.Done u i' := by
    have : i' < i2 := by
      by_contra hc
      have := (W.way u).mono (W.way u).code (W.way u).small (i := i2) (j := i') (by omega) a4.le
      omega
    exact fun {_ _ _} h => b5 i' this h
  have hd' : W.Past u (i' + 1) := fun m hm => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
    · exact a5 m h
    · exact hd
  have k2 := meets_next c3 (b5.mono (by omega)) (by rw [show W.pc u _ = s from c2]; exact rowLine_meet h6)
  rw [show i2 - 1 + 1 = i2 by omega] at k2
  have e1 : i' = i2 - 1 := meet_inj a4 c3 hd' (b5.mono (by omega)) (by rw [a7]; exact rowLine_meet h6) (by rw [show W.pc u _ = s from c2]; exact rowLine_meet h6) (by omega)
  obtain ⟨y, y1, y3⟩ := HX u i' a4 a5 a7
  have x2 : X.eval (W.ρ u i2) = X.eval (W.ρ u i') := by
    rw [(W.way u).still' (q := s) b4.le b7 (by omega) h8 (by omega) (by simpa [Term.avoids] using h9), show s + 1 - s = 1 by omega, ← e1]
  refine ⟨y, ?_, ?_, y3⟩
  · have f1 := T.still' (q := s + 1) hi.le hpc h4 (by omega) h2.le (t := .var (ans s 0)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
    have f1 : W.ρ t i (ans s 0) = W.ρ t (i - (p - (s + 1))) (ans s 0) := f1
    rw [f1, ← e0, a8]
    simp only [Term.eval, bits, Nat.pow_zero, Nat.div_one, y1, Nat.mod_mod]
  · have f1 := T.still' (q := s + 2) hi.le hpc h4 (by omega) (by omega) (t := .var (ans (s + 1) 0)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
    have f1 : W.ρ t i (ans (s + 1) 0) = W.ρ t (i - (p - (s + 2))) (ans (s + 1) 0) := f1
    rw [f1, show i - (p - (s + 2)) = i - (p - (s + 1)) + 1 by omega, b8]
    simp only [Term.eval, bits, x2, y1, Nat.mod_mod]

/-- **A copied row lies in the buffer.** -/
theorem row_addr (GO : ∀ (u : Thread k) (j : Nat), j ≤ (W.runs u).length → W.Past u j → Owed W u j) {t : Thread k} {i p s q : Nat} {X : Term} (hx : (p, s, q, X) ∈ rowL) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) :
    ∃ y, W.ρ t i (ans s 0) = (bufA k + y) % 2 ^ 32 ∧ W.ρ t i (ans (s + 1) 0) = (bufA k + y) / 2 ^ 32 % 2 ^ 32 ∧ y ≤ 371309824 ∧ 16 ∣ y := by
  refine row_heard2 hx (fun u j hj hpj hpc => ?_) hi hp hpc
  have h := List.all_eq_true.1 rowL_ok _ hx
  simp only [rowOk, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  have K := known_at hj hpj (GO u j hj.le hpj) (by rw [hpc]; exact h.1.1.1.1.1.1.2)
  rw [hpc] at K
  obtain ⟨rg, g1, g2⟩ := (Option.any_eq_true _ _).1 h.2
  obtain ⟨y, y1, -, y3, y4⟩ := le_ok (K.at_ (starts_ok W u) (by simp) g1) g2
  exact ⟨y, by rw [y1, starts_one], y3, Nat.dvd_of_mod_eq_zero y4⟩
end World
end Lachesis.MegaMoe

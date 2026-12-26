import Kernels.MegaMoe.Unison
import Kernels.MegaMoe.Reach

/-! # The lane that a warp elects goes on alone -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- A guarded copy of a constant. -/
theorem Nx.maybe {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') {c a n : Nat} (hl : line s.pc = (some (c, true), .alu .mov a [.imm n])) : ∃ v, s.regs c = some v ∧ s'.regs a = if v ≠ 0 then some n else s.regs a := by
  obtain ⟨t, -, hv⟩ := N.reads hl (.reg c) (by simp [Guard.srcs])
  refine ⟨_, hv, ?_⟩
  change s.regs c = _ at hv
  have hm : ∀ told pick, (Instr.alu AluOp.mov a [Src.imm n] : Instr Nat).step e s told pick = if n = pick.num 0 then some (⟨[], []⟩, (s.set a n).adv) else none := fun told pick => by
    have h1 : AluOp.gives .mov [n] (pick.num 0) = (n == pick.num 0) := by
      simp only [AluOp.gives, detOp_unspec (show detOp .mov = true from rfl), op_mov]
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
    simp only [Instr.step, List.mapM_cons, List.mapM_nil, TState.val, Option.bind_eq_bind, Option.bind_some, Option.pure_def, h1]
    by_cases h2 : n = pick.num 0
    · simp [h2, AluOp.arity, guard]
    · simp [h2, AluOp.arity, guard]
  have hs : ∀ r z, Valid e s r z → z.regs a = if t.eval ρ ≠ 0 then some n else s.regs a := fun r z h => by
    unfold Valid at h; rw [N.fetch, hl] at h
    obtain ⟨told, pick, h⟩ := h
    simp only [step, Guard.eval, TState.val, hv, Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
    by_cases h0 : t.eval ρ = 0
    · simp only [h0, bne_self_eq_false, beq_true, Bool.false_eq_true, ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; simp [h0, TState.adv]
    · simp only [bne_iff_ne.2 h0, beq_true, ↓reduceIte, hm] at h
      split at h
      · cases h; simp [h0, TState.adv, TState.set]
      · cases h
  rcases N.next with h | h
  · exact hs _ _ h
  · exfalso
    refine h.noStep.2 ⟨[], []⟩ (if t.eval ρ = 0 then s.adv else (s.set a n).adv) ?_
    unfold Valid; rw [N.fetch, hl]
    refine ⟨⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩, ⟨fun _ => n, fun _ _ _ => none⟩, ?_⟩
    simp only [step, Guard.eval, TState.val, hv, Option.map_some, Option.bind_eq_bind, Option.bind_some, hm]
    by_cases h0 : t.eval ρ = 0 <;> simp [h0]

/-- Lane by lane: line `K` elects, the next marks the lane elected, and a branch sends all others away. Up to line `p` there is no other way in. -/
def soleOk (K p : Nat) : Bool := match line K, line (K + 1) with
  | (none, .elect x c _), (some (c', true), .alu .mov a [.imm 1]) => !Nat.beq x c && Nat.beq c c' && ((rd (bankAt (K + 1)) (.reg a)).any fun t => sameT (strip t) (.lit 0)) &&
      Nat.ble (headOf p) K && Nat.blt p len && ((List.range (p - K)).any fun j => match line (K + j) with
        | (some (q, true), .bra _) => (look (bankAt (K + j)) q).any fun t => sameT t (.binary (.setp .eq 32 false) (.var (ans (K + 1) 0)) (.lit 0))
        | _ => false)
  | _, _ => false

theorem sole_lines {K p : Nat} (ok : soleOk K p = true) : ∃ x c a m t0, line K = (none, .elect x c m) ∧ line (K + 1) = (some (c, true), .alu .mov a [.imm 1]) ∧ x ≠ c ∧ rd (bankAt (K + 1)) (.reg a) = some t0 ∧ sameT (strip t0) (.lit 0) = true := by
  unfold soleOk at ok
  split at ok
  · rename_i x c m c' a hK hK1
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, t0, h3, h4⟩, -⟩, -⟩, -⟩ := ok
    obtain rfl := Nat.beq_eq.symm ▸ h2
    exact ⟨_, _, _, _, t0, hK, hK1, (by rintro rfl; rw [Nat.beq_refl] at h1; cases h1), h3, h4⟩
  · cases ok

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World

/-- What the line after an election leaves: whether the lane is the one elected. -/
theorem mark {t : Thread k} {j K x c a : Nat} {m : Src Nat} {t0 : Term} (hj : j + 1 < (W.runs t).length) (hpc : W.pc t j = K) (hpc1 : W.pc t (j + 1) = K + 1) (hc : W.Clean t (j + 1)) (hK : line K = (none, .elect x c m)) (hK1 : line (K + 1) = (some (c, true), .alu .mov a [.imm 1])) (hne : x ≠ c)
    (h3 : rd (bankAt (K + 1)) (.reg a) = some t0) (h4 : sameT (strip t0) (.lit 0) = true) :
    W.ρ t (j + 1) (ans K 0) = led k d t ∧ W.ρ t (j + 1 + 1) (ans (K + 1) 0) = if led k d t = ln t then 1 else 0 := by
  have T := W.way t
  have g3 : j < (W.runs t).length := by omega
  have hl : line (W.st t j).pc = (none, .elect x c m) := (congrArg line hpc).trans hK
  have hf := hc (Nat.lt_succ_self j) (List.getElem?_eq_getElem g3) (by rw [show line (W.pc t j) = _ from hl]; rfl)
  have hv : Valid (env k d t) (W.st t j) (W.runs t)[j] (W.st t (j + 1)) := by
    rcases (T.nx g3).next with h | h
    · exact h
    · rw [h.fail] at hf; cases hf
  obtain ⟨h13, h14⟩ := elect_gives g3 hl hne hv hf
  have h15 := T.gave g3 (k := 0) (r := x) (by rw [hl]; rfl) (by decide)
  rw [show (W.st t j).pc = K from hpc, h13] at h15
  obtain ⟨v, h16, h17⟩ := (T.nx hj).maybe ((congrArg line hpc1).trans hK1)
  have h18 := T.gave hj (k := 0) (r := a) (by rw [show (W.st t (j + 1)).pc = K + 1 from hpc1, hK1]; rfl) (by decide)
  have h19 : (W.st t (j + 1)).regs a = some 0 := by
    have := (T.nx hj).on.2 (by rw [show (W.st t (j + 1)).pc = K + 1 from hpc1]; exact h3 : look (bankAt (W.st t (j + 1)).pc) a = some t0)
    rw [this, ← strip_eval, sameT_eq h4]; rfl
  rw [show (W.st t (j + 1)).pc = K + 1 from hpc1, h17, h19] at h18
  refine ⟨h15, h18.trans ?_⟩
  rw [h14] at h16
  have h16 := Option.some.inj h16
  rw [← h16]
  by_cases h : led k d t = ln t <;> simp [h]

private theorem sole_all {t : Thread k} {i K p : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) (hc : W.Clean t i) (ok : soleOk K p = true) :
    K < p ∧ p - K ≤ i ∧ W.pc t (i - (p - K)) = K ∧ W.pc t (i - (p - K) + 1) = K + 1 ∧ W.ρ t (i - (p - K) + 1) (ans K 0) = ln t ∧ W.ρ t i (ans K 0) = ln t ∧ led k d t = ln t := by
  have T := W.way t
  unfold soleOk at ok
  split at ok
  · rename_i x c m c' a hK hK1
    simp only [Bool.and_eq_true, Bool.not_eq_true', ble_dec, blt_dec, decide_eq_true_eq, Option.any_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, t0, h3, h4⟩, h5⟩, h6⟩, h7⟩ := ok
    obtain ⟨j, hj, h7⟩ := List.any_eq_true.1 h7
    rw [List.mem_range] at hj
    obtain rfl := Nat.beq_eq.symm ▸ h2
    have hKp : K < p := by omega
    obtain ⟨g1, g2, g3, g4⟩ := T.at_ hi.le hpc h6 h5 hKp
    split at h7
    · rename_i q u hB
      have hj0 : 2 ≤ j := by
        by_contra h
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · rw [Nat.add_zero, hK] at hB; cases hB
        · rw [hK1] at hB; cases hB
      rw [Option.any_eq_true] at h7; obtain ⟨tq, h8, h9⟩ := h7
      have h9 := sameT_eq h9
      subst h9
      obtain ⟨f1, f2, f3, f4⟩ := T.at_ (q := K + 1) hi.le hpc h6 (by omega) (by omega)
      have e1 : i - (p - (K + 1)) = i - (p - K) + 1 := by omega
      rw [e1] at f2 f3 f4
      -- the branch was passed
      have h10 := T.passed1 (q := K + j) hi.le hpc h6 (by omega) (by omega) hB h8 (by simp only [Term.avoids, Bool.and_true, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
      have av : ∀ v, v < ans (K + 2) 0 → v < 100000 → (Term.var v).avoids (ans (K + 2) 0) (ans p 8) = true := fun v h _ => by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; omega
      have h11 := T.still' (q := K + 2) hi.le hpc h6 (by omega) (by omega) (av (ans (K + 1) 0) (by unfold ans; omega) (by unfold ans; unfold len at h6; omega))
      have e2 : i - (p - (K + 2)) = i - (p - K) + 1 + 1 := by omega
      rw [e2] at h11
      change W.ρ t i (ans (K + 1) 0) = W.ρ t (i - (p - K) + 1 + 1) (ans (K + 1) 0) at h11
      obtain ⟨h22, h18⟩ := mark (j := i - (p - K)) (by omega) g2 f2 (fun h => hc (by omega)) hK hK1 (by rintro rfl; rw [Nat.beq_refl] at h1; cases h1) h3 h4
      rw [← h11] at h18
      have h20 : led k d t = ln t := by
        by_contra hne
        rw [ite_eq_right hne] at h18
        simp only [Term.eval, op_eq, h18] at h10
        cases h10
      have h21 := T.still' (q := K + 1) hi.le hpc h6 (by omega) (by omega) (t := .var (ans K 0)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
      rw [e1] at h21
      change W.ρ t i (ans K 0) = W.ρ t (i - (p - K) + 1) (ans K 0) at h21
      exact ⟨hKp, g1, g2, f2, by rw [h22, h20], by rw [h21, h22, h20], h20⟩
    · cases h7
  · cases ok

/-- **A thread past an election's branch is the lane elected.** -/
theorem sole {t : Thread k} {i K p : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) (hc : W.Clean t i) (ok : soleOk K p = true) :
    K < p ∧ p - K ≤ i ∧ W.pc t (i - (p - K)) = K ∧ W.pc t (i - (p - K) + 1) = K + 1 ∧ W.ρ t (i - (p - K) + 1) (ans K 0) = ln t ∧ W.ρ t i (ans K 0) = ln t :=
  let ⟨h1, h2, h3, h4, h5, h6, _⟩ := sole_all hi hpc hc ok; ⟨h1, h2, h3, h4, h5, h6⟩
theorem sole_led {t : Thread k} {i K p : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) (hc : W.Clean t i) (ok : soleOk K p = true) : led k d t = ln t := (sole_all hi hpc hc ok).2.2.2.2.2.2
/-- So two lanes of a warp that are each past one are one lane. -/
theorem same_lane (W : World k d C) {t u : Thread k} (hm : Mate t u) (ht : led k d t = ln t) (hu : led k d u = ln u) : t = u := by
  have h := ht.symm.trans ((W.led_mate hm).trans hu)
  obtain ⟨m1, m2⟩ := hm
  exact Prod.ext m1 (Fin.ext (by unfold wp ln at *; omega))

end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.same_lane

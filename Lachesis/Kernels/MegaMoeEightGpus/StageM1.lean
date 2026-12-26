import Kernels.MegaMoeEightGpus.StageM0
import Kernels.MegaMoeEightGpus.LoadU
import Kernels.MegaMoeEightGpus.StageZ

/-! # Who reads the words of the matrix work's rings -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

/-- Those among tasks that nobody is given stand where no thread comes. -/
theorem waits_split : (ringWs.all fun p => within restL p || Nat.beq p 3458 || Nat.beq p 2138 || Nat.beq p 2389 || (Nat.ble 24 p && Nat.blt p 6503) && [(4, 0), (4, 1), (5, 0), (5, 1), (6, 0), (6, 1)].any (fun (w, r) => (stLs w r).any (Nat.beq p)) && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.ble 4 w && Nat.ble w 6 && (stLs w r).any (Nat.beq p)) = true := by decide +kernel

/-- All other lines but those that do not read are shut to them. -/
theorem lines_clear : ∀ p < tlen, p ∈ (List.range tlen).filter (fun p => !readsL p || ringWs.any (Nat.beq p)) ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB 229472 229600 n v = true) ∧ shutL Z [] p = true := fun p hp => by
  by_cases h : (!readsL p || ringWs.any (Nat.beq p)) = true
  · exact .inl (List.mem_filter.2 ⟨List.mem_range.2 hp, h⟩)
  · right
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_true, Bool.not_eq_false] at h
    refine ⟨_, fun n v h' => h', ?_⟩
    have := List.all_eq_true.1 reads_ok p (List.mem_filter.2 ⟨List.mem_range.2 hp, h.1⟩)
    unfold shutL at this ⊢
    rw [h.2] at this
    simpa using this

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- Event `e` tests or waits for the phase of a word of its own block at place `o`. -/
def AsksAt (W : World k C) (t : Thread k) (o : Nat) (e : W.E) : Prop := ∃ (i j : Nat) (sem : Strength Rd) (u : Use .thread) (v : Val) (b : Bool), W.H.ev e = .own t (t, i) j (.acc ⟨mb k t.1 o, .read sem u v⟩) ∧ (u = .test (.parity b) ∨ u = .wait (.parity b) ∧ ∃ o' sc, sem = .strong o' sc)

/-- **Who uses these words without writing** asks for a word of the plans. -/
theorem ring_asks (TN : Sums W) (TA : ToldAll W) (hx : k.prog.Executes W.X.all W.H) {e : W.E} {c o : Nat} (hl : W.H.In e (sm k c o)) (h1 : 229472 ≤ o) (h2 : o < 229600) (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) (hw : ¬W.H.Writes e) :
    ∃ (t : Thread k) (f : Bool) (s : Nat), t.1.val = c ∧ (s < 6 ∧ W.AsksAt t (SW.off ⟨f, t.1, s⟩) e ∧ (stageP W).Active ⟨f, t.1, s⟩ ∨ s < 2 ∧ W.AsksAt t (SW.offA ⟨f, t.1, s⟩) e ∧ (accP W).Active ⟨f, t.1, s⟩) := by
  have nofeed : ∀ {i0 : W.E} {b : Access Loc W.E .unit}, W.H.ev e = .unit i0 b → b.op.writes = false → False := fun he hw => by
    obtain ⟨j, hj, t, i, δ, g, a, h, -⟩ := take_of TN TA he hw hl (by omega)
    have := in_stage W hj h
    have := stOff_eq hj (g % 6)
    have := Nat.mul_le_mul_left (stLen j) (show g % 6 + 1 ≤ 6 by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ 6] at this; omega
  rcases shut TA lines_clear (by decide) (by decide) hl hi hm h1 h2 with ⟨t, i, hil, hp, hpc, e0, j0, y0, he0, hroot⟩ | ⟨i0, b, h3, h4⟩
  swap
  · exact (nofeed h3 h4).elim
  -- the thread's own access
  obtain ⟨j, x, hev⟩ : ∃ j x, W.H.ev e = .own t (t, i) j (.acc x) := by
    rcases hroot with rfl | hu
    · cases y0 with
      | acc x => exact ⟨_, _, he0⟩
      | _ => exfalso; rcases hm with h | h <;> simp [Exec.Reads, Exec.Writes, Exec.acc?, he0] at h
    · exfalso
      cases hv : W.H.ev e with
      | init l v => exact hi ⟨_, _, hv⟩
      | own t r j x => unfold Exec.issueOf at hu; rw [hv] at hu; cases hu
      | unit i0 b =>
        by_cases hbw : b.op.writes = true
        · exact hw (by unfold Exec.Writes; rw [hv]; simpa [Exec.acc?, hv] using hbw)
        · exact nofeed hv (by simpa using hbw)
  obtain ⟨i', n, rc, h3, hr, hy⟩ := own_pos hev
  cases h3
  have hv := valid_of_ev hev (by simp) hr
  have N := W.nx hr
  have hxl : sm k c o ∈ x.fp := (in_own hev).1 hl
  have hxw : x.op.writes = false := by unfold Exec.Writes at hw; rw [hev] at hw; simpa [Exec.acc?, hev] using hw
  obtain ⟨st, hs1, hs2⟩ := Option.bind_eq_some_iff.1 hy
  have hs1' := List.mem_of_getElem? hs1
  obtain ⟨g, i1, hln⟩ : ∃ g i1, line (W.pc t i) = (g, i1) := ⟨_, _, rfl⟩
  obtain rfl : g = none := bare N hv hln hs1'
  have hread : readsL (W.pc t i) = true := by
    unfold readsL
    rw [hln]
    rcases own_reads W.set N hv hln hs1' (List.mem_of_getElem? hs2) hxw hxl with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl, -⟩ <;> rfl
  obtain ⟨-, h5⟩ := List.mem_filter.1 hpc
  rw [hread, Bool.not_true, Bool.false_or] at h5
  obtain ⟨p, h6, h7⟩ := List.any_eq_true.1 h5
  rw [Nat.beq_eq] at h7; subst h7
  have h8 := List.all_eq_true.1 waits_split _ h6
  rw [rest_no hil hp] at h8
  simp only [Bool.false_or, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h8
  -- what a record of a test and a wait gives
  have two : ∀ {c' o' : Nat} {s1 s2 : Strength Rd} {b1 : Bool} {u0 u1 : Val}, rc = ⟨[[.acc ⟨mb k c' o', .read s1 (.test (.parity b1)) u0⟩], [.acc ⟨mb k c' o', .read s2 (.wait (.parity b1)) u1⟩]], []⟩ → (∃ o' sc, s2 = .strong o' sc) → c' = t.1.val → c' = c ∧ W.AsksAt t o' e ∧ ∃ q, W.H.ev q = .own t (t, i) 1 (.acc ⟨mb k c' o', .read s2 (.wait (.parity b1)) u1⟩) := fun {c' o' s1 s2 b1 u0 u1} h0 h9 h10 => by
    subst h0
    obtain ⟨q, hq⟩ := W.done_of hx t i ((own_of hr).2 rfl : ownAt W.X.all t i 1 0 = some _)
    match j, n, hy with
    | 0, 0, hy =>
      cases (Option.some.inj hy)
      exact ⟨((mem_mb.1 hxl).1).symm, ⟨_, _, _, _, _, _, by rw [hev, h10], .inl rfl⟩, q, hq⟩
    | 1, 0, hy =>
      cases (Option.some.inj hy)
      exact ⟨((mem_mb.1 hxl).1).symm, ⟨_, _, _, _, _, _, by rw [hev, h10], .inr ⟨rfl, h9⟩⟩, q, hq⟩
    | 0, n + 1, hy => simp at hy
    | 1, n + 1, hy => simp at hy
    | j + 2, _, hy => simp at hy
  have acc : ∀ (h : (W.pc t i = 3458 ∨ W.pc t i = 2138 ∨ W.pc t i = 2389)), ∃ (t : Thread k) (f : Bool) (s : Nat), t.1.val = c ∧ (s < 6 ∧ W.AsksAt t (SW.off ⟨f, t.1, s⟩) e ∧ (stageP W).Active ⟨f, t.1, s⟩ ∨ s < 2 ∧ W.AsksAt t (SW.offA ⟨f, t.1, s⟩) e ∧ (accP W).Active ⟨f, t.1, s⟩) := fun h => by
    obtain ⟨w1, w2⟩ := acc_wait hil hp hr hv
    rcases h with h | h
    · obtain ⟨m, u0, u1, g0, h9⟩ := w1 h
      obtain ⟨g1, g2, q, hq⟩ := two h9 ⟨_, _, rfl⟩ rfl
      obtain ⟨m', v, g3, -, g4⟩ := (acc_isw hq).1 h
      obtain rfl : m' = m := by omega
      exact ⟨t, true, m' % 2, g1, .inr ⟨Nat.mod_lt _ (by decide), g2, q, .inr ⟨_, g4⟩⟩⟩
    · obtain ⟨m, u0, u1, g0, h9⟩ := w2 h
      obtain ⟨g1, g2, q, hq⟩ := two h9 ⟨_, _, rfl⟩ rfl
      obtain ⟨m', v, g3, -, g4⟩ := (acc_isw hq).2 h
      obtain rfl : m' = m := by omega
      exact ⟨t, false, m' % 2, g1, .inr ⟨Nat.mod_lt _ (by decide), g2, q, .inr ⟨_, g4⟩⟩⟩
  rcases h8 with ((h8 | h8) | h8) | ⟨⟨h8, -⟩, h9⟩
  · exact acc (.inl h8)
  · exact acc (.inr (.inl h8))
  · exact acc (.inr (.inr h8))
  · have h9 := List.all_eq_true.1 (List.all_eq_true.1 h9 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
    rw [role hil hp h8, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h9
    obtain ⟨hw', h10⟩ := h9
    obtain ⟨p, h11, h12⟩ := List.any_eq_true.1 h10
    rw [Nat.beq_eq] at h12; rw [← h12] at h11
    obtain ⟨o', sc, h13, -⟩ := waits_in hw' (rk_lt t) _ h11
    obtain ⟨-, u0, u1, h14⟩ := stage_wait h13 hil hp rfl hr hv
    obtain ⟨g1, g2, q, hq⟩ := two h14 ⟨_, _, rfl⟩ rfl
    obtain ⟨_, _, _, -, -, -, g3⟩ := stage_is hq hw' h11
    exact ⟨t, decide (wp t = 6), stp W t i % 6, g1, .inl ⟨Nat.mod_lt _ (by decide), g2, q, .inr ⟨_, g3⟩⟩⟩
end World
end Lachesis.MegaMoeEightGpus

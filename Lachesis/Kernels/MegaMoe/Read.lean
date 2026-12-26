import Kernels.MegaMoe.Task5

/-! # What a lane of the consumers holds of its task -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The consumers' first load of a round, a later one, and which word that is. -/
def loadsL : List (Nat × Nat × Nat) := [(2068, 2076, 5), (1379, 1383, 5), (2920, 2929, 3), (2920, 2921, 4), (1379, 1380, 4)]
def loadL (p : Nat) : Bool := match (Instr.dsts (line p).2)[0]? with | some _ => true | none => false
theorem loads_ok : (loadsL.all fun (p0, p1, x) => Nat.ble (headOf p1) p0 && Nat.blt p0 p1 && Nat.blt p1 len && Nat.blt x 8 && loadL p0 && loadL p1 && (infos.any fun y => Nat.beq y.1 p0 && Nat.beq y.2.1 0 && Nat.ble 1 y.2.2.1) && (infos.any fun y => Nat.beq y.1 p1 && Nat.beq y.2.1 x && Nat.ble 1 y.2.2.1) &&
    [laL, lbL, mmL, reL, epL].all fun L => !(Nat.ble p0 L.K && Nat.blt L.K p1)) = true := by decide +kernel

theorem infos_get {p x : Nat} (h : (infos.any fun y => Nat.beq y.1 p && Nat.beq y.2.1 x && Nat.ble 1 y.2.2.1) = true) : ∃ m a, (p, x, m, a) ∈ infos ∧ 1 ≤ m := by
  obtain ⟨⟨q, x', m, a⟩, h1, h2⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at h2
  obtain ⟨⟨rfl, rfl⟩, h3⟩ := h2
  exact ⟨m, a, h1, h3⟩

namespace World
/-- **Two words of a round's task are of one task.** -/
theorem two_words {t : Thread k} {i p0 p1 x : Nat} (hx : (p0, p1, x) ∈ loadsL) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = p1) :
    ∃ n u iu, Told8 W t.1 n 0 (W.ρ t (i + 1) (ans p0 0)) u iu ∧ Told8 W t.1 n x (W.ρ t (i + 1) (ans p1 0)) u iu := by
  have h := List.all_eq_true.1 loads_ok _ hx
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have T := W.way t
  obtain ⟨m1, a1, h7, hm1⟩ := infos_get h7
  obtain ⟨m2, a2, h8, hm2⟩ := infos_get h8
  obtain ⟨c1, c2, c3, c4⟩ := ans_seen W hi hpc h1 h2
  have hpi := hp.mono (Nat.le_succ i)
  obtain ⟨d0, hd0⟩ : ∃ dj, (Instr.dsts (line p0).2)[0]? = some dj := by unfold loadL at h5; split at h5 <;> [exact ⟨_, ‹_›⟩; cases h5]
  obtain ⟨d1, hd1⟩ : ∃ dj, (Instr.dsts (line p1).2)[0]? = some dj := by unfold loadL at h6; split at h6 <;> [exact ⟨_, ‹_›⟩; cases h6]
  obtain ⟨n, y, u, iu, e1, e2, e3⟩ := read_task h7 c1 (hpi _ c2) (hpi.mono c2.le) c3 hm1 hd0 (by decide)
  obtain ⟨n', y', u', iu', f1, f2, f3⟩ := read_task h8 hi (hp i (Nat.lt_succ_self i)) hpi hpc hm2 hd1 (by omega)
  have hrnd : rnd W t i = rnd W t (i - (p1 - p0)) := by
    refine cnt_same (by omega) fun m g1 g2 => ?_
    obtain ⟨-, k2⟩ := T.stretch hi.le hpc h3
    have k3 := k2 (i - m) (by omega)
    rw [show i - (i - m) = m by omega] at k3
    have := lp_ok t (fun L => L ∈ [laL, lbL, mmL, reL, epL]) (by simp)
    have := List.all_eq_true.1 h9 _ this
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, ble_dec, blt_dec, decide_eq_false_iff_not] at this
    rw [k3]; omega
  obtain rfl : n = n' := by omega
  obtain ⟨rfl, rfl⟩ := told_one e3 f3
  refine ⟨n, u, iu, ?_, ?_⟩
  · have g1 : W.ρ t (i + 1) (ans p0 0) = y := by
      rw [keep_ans W hi (by unfold ans; unfold len at h3; omega) (.inl (by rw [hpc]; unfold ans; omega)), c4 0 (by decide), hd0, Option.bind_some, e2]; rfl
    rw [g1]; exact e3
  · have g1 : W.ρ t (i + 1) (ans p1 0) = y' := by
      rw [ans_is W hi (by unfold ans; unfold len at h3; omega) (by rw [hpc]; unfold ans; omega), hpc, Nat.sub_self, hd1, Option.bind_some, f2]; rfl
    rw [g1]; exact f3

/-- What a task's words are to each other. -/
theorem word_rows {N : Nat → Nat} (TN : Lanes W N) {c n y0 y : Nat} {u : Thread k} {iu : Nat} (h0 : Told8 W c n 0 y0 u iu) (h : Told8 W c n 5 y u iu) (hy : y0 ≠ 0) : 1 ≤ y ∧ y ≤ 240 := by
  obtain ⟨a1, a2, -, -, -, -, a3⟩ := h0
  obtain ⟨-, -, -, -, -, -, b3⟩ := h
  rcases a3 with ⟨a4, tm, a5, a6⟩ | ⟨a4, a5⟩
  swap
  · exact absurd a5 hy
  obtain rfl : tm = .var 138404 := (Option.some.inj a5).symm
  rcases b3 with ⟨-, tm, b5, b6⟩ | ⟨b4, -⟩
  swap
  · rw [a4] at b4; cases b4
  obtain rfl : tm = .var 138409 := (Option.some.inj b5).symm
  simp only [Term.eval] at a6 b6
  rcases kind_rows TN iu a1.le a2 with h | h
  · rw [h] at a6; exact absurd a6 hy
  · rw [b6, Nat.mod_eq_of_lt (by omega)]; exact h
theorem word_slice {c n y0 y : Nat} {u : Thread k} {iu : Nat} (h0 : Told8 W c n 0 y0 u iu) (h : Told8 W c n 3 y u iu) (hy : y0 ≠ 0 ∧ y0 ≠ 1) : y ≤ 7 := by
  obtain ⟨a1, a2, -, -, -, -, a3⟩ := h0
  obtain ⟨-, -, -, -, -, -, b3⟩ := h
  rcases a3 with ⟨a4, tm, a5, a6⟩ | ⟨a4, a5⟩
  swap
  · exact absurd a5 hy.1
  obtain rfl : tm = .var 138404 := (Option.some.inj a5).symm
  rcases b3 with ⟨-, tm, b5, b6⟩ | ⟨b4, -⟩
  swap
  · rw [a4] at b4; cases b4
  obtain rfl : tm = .var 138400 := (Option.some.inj b5).symm
  simp only [Term.eval] at a6 b6
  rcases kind_slice iu a1.le a2 with h | h
  · rw [h] at a6; exact absurd a6 hy.2
  · rw [b6]; exact (Nat.mod_le ..).trans h
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.two_words
#print axioms Lachesis.MegaMoe.World.word_rows

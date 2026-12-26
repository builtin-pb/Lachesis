import Kernels.MegaMoe.Wrote
import Kernels.MegaMoe.OthersK
import Kernels.MegaMoe.Life
import Kernels.MegaMoe.SlicesM

/-! # A run that has ended: who has been where, and what is the last write to a word that is cleared -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j : Nat}

/-- Every thread has done all its records and left the text. -/
structure World.Ended (W : World k d C) : Prop where
  past : ∀ t i, W.Past t i
  last : ∀ t : Thread k, W.pc t (W.runs t).length = len

theorem put_lines : (∀ x ∈ putL, x.2.1 < 28 ∨ x.2.1 = 128 ∨ 155357952 ≤ x.2.1 ∨ x.1 ∈ [292, 304, 306, 573, 845, 1287, 1309, 2590, 2612, 4918, 4921, 4938]) ∧
    ([292, 304, 306, 335].all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.blt w 4) = true ∧
    ([1287, 1309, 2590, 2612].all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.beq w 7) = true := by decide +kernel

namespace World
/-- **A run that ends has ended.** -/
theorem ended (hx : (k.prog d).Executes W.runs W.H) (hd : (k.prog d).Complete W.runs) : W.Ended := by
  refine ⟨fun t i j _ => W.done_of hx t j, fun t => ?_⟩
  obtain ⟨z, m, hm, hz, -⟩ := W.exits told_all_right hx hd t
  obtain ⟨m', n, rc, h1, hr, h2⟩ := own_pos hz
  cases h1
  obtain ⟨st, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
  have h5 := ((valid_of_ev hz (by simp) hr).rare h3).1 (List.mem_of_getElem? h4)
  unfold Exited at h5
  rw [List.getElem?_eq_none_iff, W.set.length t] at h5
  rw [← hm]
  refine ((W.tape t).inv (show m + 1 ≤ _ by omega)).1.resolve_right fun h => ?_
  obtain ⟨⟨f, stop, h, -⟩, -⟩ := h
  obtain ⟨-, -, -, h, -⟩ := scan_cases h; omega

namespace Ended
theorem exit (E : W.Ended) (t : Thread k) : ∃ m, m + 1 = (W.runs t).length ∧ W.pc t m = 5923 := by
  obtain ⟨m, h1, h2, -⟩ := (W.way t).nth (left_by told_all_right (E.past t _) (E.last t))
  refine ⟨m, ?_, h2⟩
  have h3 := ((W.way t).nx h1).ended (.inl ((congrArg line h2).trans outs.2.2.2.2))
  by_contra hne
  exact absurd ((W.way t).pc_lt (i := m + 1) (by omega)) (by omega)
/-- A thread that goes none of the ways `X` has been at line `K`, if the table says so of the exit. -/
theorem visits (E : W.Ended) {X : List (Nat × Nat)} {l : List (Nat × Nat × Int)} {m K : Nat} (ok : tabX m X l [(K, 1)] = true) (h1 : tab l 5923 = some 1) (hm : m.testBit (2 * wp t + rk t) = true) (hX : W.Shuns t X) : ∃ i < (W.runs t).length, W.pc t i = K := by
  obtain ⟨m, h2, h3⟩ := E.exit t
  obtain ⟨i, h4, h5, -⟩ := (W.way t).nth (show 0 < cnt (W.st t) K m by rw [cnt_at (a := 1) ok hm hX (by omega) (E.past t m) (by rw [h3]; exact h1)]; exact Nat.one_pos)
  exact ⟨i, by omega, h5⟩
theorem valid (E : W.Ended) (hi : i < (W.runs t).length) : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := done_step hi (W := W) (E.past t (i + 1) i (Nat.lt_succ_self i))
/-- **A line that clears a word has done it.** -/
theorem zero_there (E : W.Ended) (hi : i < (W.runs t).length) {p w v : Nat} {a x : Src Nat} (hpc : W.pc t i = p) (hl : line p = (none, .st .weak (.sp .global) w a [x])) (hx : rd (bankAt p) x = some (.lit 0)) (ha : (W.st t i).val (env k d t) a = some v)
    (h0 : 0 < w) (h1 : bufA k ≤ v) (h2 : v + w ≤ bufA k + 371311872) (h3 : v % w = 0) : ∃ z, W.H.ev z = .own t (t, i) 0 (.acc ⟨gl k v w, .write .weak 0⟩) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h4 := N.rec_st1 (l := gl k v w) ((congrArg line hpc).trans hl) ha (W.set.glBytes t (buf_room W).1 h1 h2 h0 h3) (rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = p from hpc]; exact hx))
  exact E.past t (i + 1) i (Nat.lt_succ_self i) ((own_of (b := 0) (List.getElem?_eq_getElem hi)).2 (by rw [h4]; simp [Term.eval]))
end Ended

/-- What clears one of the blocks' words is behind the farewell. -/
def Cleared (W : World k d C) (l : Loc) : Prop := ∃ (z : W.E) (t : Thread k) (i : Nat) (fp : List Loc), W.H.ev z = .own t (t, i) 0 (.acc ⟨fp, .write .weak 0⟩) ∧ Aft W t i ∧ l ∈ fp

theorem aft_day (hi : i < (W.runs t).length) (hp : W.Past t i) (hw : wp t < 4) (h : tab dayT (W.pc t i) = some 2) : Aft W t i := .inl ⟨hw, by have := day (a := 2) hi hp hw h; omega⟩

theorem plain_put {w : W.E} {b : Access Loc Empty .thread} (hw : W.H.ev w = .own t (t, i) j (.acc b)) (h : Plain b.op) (hwr : W.H.Writes w) : W.H.tcgen05 w = false ∧ W.H.proxy w = .generic := by
  rcases b with ⟨fp, op⟩
  have hn : ∀ fp' v, (Ev.acc ⟨fp, op⟩ : Ev Loc) ≠ .acc ⟨fp', .nc v⟩ := fun fp' v hv => by
    have hv : op = .nc v := by injection hv with hv; injection hv
    subst hv
    simp [Exec.Writes, Exec.acc?, hw, Op.writes, Op.mapR] at hwr
  refine ⟨?_, proxy_own hw hn⟩
  unfold Exec.tcgen05; rw [hw]
  rcases h with h | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
  · cases op <;> first | rfl | cases h
  · rfl
  · rfl

/-- **Whoever writes such a word otherwise is over by then.** -/
theorem put_over {w z : W.E} {i' j' : Nat} {b : Access Loc Empty .thread} {y : Ev Loc} (hw : W.H.ev w = .own t (t, i) j (.acc b)) (hz : W.H.ev z = .own u (u, i') j' y) (ha : Aft W u i') (c1 : W.H.tcgen05 w = false) (c2 : W.H.tcgen05 z = false)
    (h : W.pc t i ∈ [292, 304, 306, 335, 573, 845, 1287, 1309, 2590, 2612, 4918, 4921, 4938]) : W.H.BasePath w z := by
  have hp := past_of hw
  have hi : i < (W.runs t).length := in_run hw
  have at_ : ∀ {L : List Nat} {f : Nat → Bool}, (L.all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || f w) = true → W.pc t i ∈ L → 24 ≤ W.pc t i → f (wp t) = true := fun h1 h2 h3 => by
    have h4 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h1 _ h2) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
    rw [W.role hi hp h3] at h4; simpa using h4
  by_cases h1 : W.pc t i = 573 ∨ W.pc t i = 845
  · exact adds_over hw hz h1 ha c2
  refine grid_cross hw hz ?_ ha c1 c2
  by_cases h2 : W.pc t i ∈ [292, 304, 306, 335]
  · have := at_ put_lines.2.1 h2 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; omega)
    exact fore_low hi (by simpa [blt_dec] using this) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; omega)
  by_cases h3 : W.pc t i ∈ [1287, 1309, 2590, 2612]
  · have := at_ put_lines.2.2 h3 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; omega)
    exact fore_sched (by simpa [Nat.beq_eq] using this) hi hp (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 ⊢; omega)
  · exact fore_epi hi hp (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h h2 h3; omega)

/-- **A byte that is behind the first words is left 0**, if whatever writes it before the farewell is cleared. -/
theorem rests_zero {o : Nat} (h28 : 28 ≤ o) (h128 : o < 128 ∨ 136 ≤ o) (hlow : o < 155357952)
    (H : ∀ {w : W.E} {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread} {rc : Rec}, W.H.ev w = .own t (t, i) j (.acc b) → (W.runs t)[i]? = some rc → Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) → W.Past t i → (∃ st ∈ rc.own, Ev.acc b ∈ st) → MegaMoe.buf o ∈ b.fp →
      ((∃ x ∈ putL, x.1 = W.pc t i ∧ x.2.1 ≤ o ∧ o < x.2.2) ∨ W.pc t i = 335 ∧ 21140224 ≤ o ∧ o < 22246144) → Cleared W (MegaMoe.buf o)) : W.EndsAs (MegaMoe.buf o) 0 := by
  intro w hw
  have ho : k.allocLoc 1 (bufA k + o) = some (MegaMoe.buf o) := W.set.arr_loc .buffer (show o < 371311872 by omega)
  by_cases hi : W.H.IsInit w
  · obtain ⟨l', z, hz⟩ := hi
    obtain rfl : l' = MegaMoe.buf o := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hw.2.1
    have this : (k.prog d).init (MegaMoe.buf o) = _ := KLaunch.Holds.init W.set.admits (W.set.host.words.2 o (by omega) (by omega)) (j := 0) (l := MegaMoe.buf o) (by decide) (by
      rw [show inBuffer k o + 0 = bufA k + o by unfold inBuffer; rfl]; exact ho)
    rw [← W.he.initial_value hz] at this
    subst this
    exact ⟨0, 0, by simp [Exec.fp, hz, Ev.fp], by simp only [Exec.wv, hz, Exec.acc?]; rfl, rfl⟩
  · obtain ⟨t, i, j, b, rc, h1, h2, h3, h4, h5, h6⟩ := writer hw.2.1 hi hw.1 ho hlow
    have hin : MegaMoe.buf o ∈ b.fp := by have := hw.2.1; simp only [Exec.In, Exec.fp, h1, Ev.fp] at this; exact this
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hin
    rcases h6 with ⟨h6, -⟩ | h6
    · obtain ⟨st, h7, h8⟩ := h5
      obtain ⟨sm, h9⟩ := zero_write W h2 h3 h6 h7 h8
      exact ⟨n, 0, by simp only [Exec.fp, h1, Ev.fp]; exact hn, by rcases b with ⟨fp, op⟩; simp only at h9; subst h9; simp [Exec.wv, h1, Exec.acc?, Op.mapR], by simp [bits]⟩
    · obtain ⟨z, u, iz, fp, g1, g2, g3⟩ := H h1 h2 h3 h4 h5 hin h6
      obtain ⟨cz, pz⟩ := write_ordinary g1
      have hwz : W.H.Writes z := by simp [Exec.Writes, Exec.acc?, g1, Op.writes, Op.mapR]
      have hzl : W.H.In z (MegaMoe.buf o) := by simp only [Exec.In, Exec.fp, g1, Ev.fp]; exact g3
      by_cases hne : w = z
      · subst hne
        exact ⟨n, 0, by simp only [Exec.fp, h1, Ev.fp]; exact hn, by simp [Exec.wv, g1, Exec.acc?, Op.mapR], by simp [bits]⟩
      exfalso
      have hl : W.pc t i ∈ [292, 304, 306, 335, 573, 845, 1287, 1309, 2590, 2612, 4918, 4921, 4938] := by
        rcases h6 with ⟨x, m1, m2, m3, m4⟩ | h6
        · rcases put_lines.1 x m1 with h | h | h | h
          · have := (by decide : ∀ x ∈ putL, x.2.1 < 28 → x.2.2 ≤ 28) x m1 h; omega
          · have := (by decide : ∀ x ∈ putL, x.2.1 = 128 → x.2.2 = 136) x m1 h; omega
          · omega
          · rw [m2] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega
        · rw [h6.1]; simp
      have hk : W.H.tcgen05 w = false ∧ W.H.proxy w = .generic := by
        rcases dev_use (told_all_right W) hw.2.1 hi with ⟨t', i', j', b', rc', m1, -, -, -, -, -, m2, -⟩ | ⟨⟨_, _, m1⟩, -⟩
        · exact plain_put m1 m2 hw.1
        · rw [h1] at m1; cases m1
      have hc := W.ha.base_cause (put_over h1 g1 g2 hk.1 cz hl) hk.2 pz
      rcases W.ha.wf.co_total w z hw.1 hwz ⟨_, hw.2.1, hzl⟩ hne with h | h
      · exact hw.2.2 z hwz hzl h
      · exact W.ha.cohCause _ _ (.inr (.inl h)) hc
end World
end Lachesis.MegaMoe

import Kernels.GemmListener.TmemCells

/-! # The uses of a cell are in order -/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded}

namespace World
variable {E : Type} {W : World k d E} {t u : Thread k} {i i' j j' m n c r q v v' : Nat} {x x' : Entry} {y : Ev Loc} {e a b i0 : E}

theorem clu_of_fst (W : World k d E) (hc : c < k.nctas) (h : t.1.val = fst k c) (h' : u.1.val = c) : clu t = clu u := by
  unfold clu; rw [h, h', clu_fst W hc]

theorem cell_space (W : World k d E) : W.H.space (.cell c r q) = .tmem := by rw [(W.place_space _).1]; rfl

/-- **The grant comes before all other uses.** -/
theorem grant_lt (R : W.Right) (hc' : c < k.nctas) {b0 : Nat} {o : Val} (G : W.Do t i grantAt 3 (.acc ⟨cells (fst k c) ++ cells (oth k (fst k c)), .rmw .weak (.alloc b0 16) none o⟩) a) (hw : wp t = 0) (h0 : ln t = 0) (hc : t.1.val = fst k c) (hb : W.Cel c q b) (hne : b ≠ a) : W.H.BaseCause a b := by
  have hG : W.Grant c a := ⟨_, _, _, _, _, _, _, G, hc, hw, h0, by decide⟩
  cases hb with
  | grant D hw' h0' hc'' =>
    obtain rfl := thread_ext (hc''.trans hc.symm) (hw'.trans hw.symm) (h0'.trans h0.symm)
    exact (hne (alloc_one R D G (by decide) (fun h => by
      have a1 : Loc.cell (fst k c) 0 0 ∈ cells (fst k c) ++ cells (oth k (fst k c)) := List.mem_append_left _ (mem_cells.2 ⟨0, by decide, 0, by decide, rfl⟩)
      change cells (fst k c) ++ cells (oth k (fst k c)) = _ at h
      rw [h] at a1; cases List.mem_singleton.1 a1))).elim
  | free D hx hw' h0' hc'' => exact hG.own R D hc'' hw' h0' (end_lt (at_dealloc (R.mem D).1 hx).2.1)
  | @sum t' _ _ _ _ _ _ _ _ _ _ U hx hc'' hv hq hop =>
    obtain ⟨hw', -⟩ := at_mma (R.mem U.doo).1 hx
    have hG' : W.Grant t.1 a := ⟨_, _, _, _, _, _, _, G, by rw [hc, fst_fst W.set hc'], hw, h0, by decide⟩
    obtain ⟨_, q, vq, Q, h⟩ := met_ R U.doo hw' (.inl (by rw [hv]; exact Nat.succ_pos _))
    obtain ⟨_, _, a', _, A, -, hp⟩ := h t (Fin.ext (hc.trans hc''.symm)) hw
    exact (((hG'.own R A rfl hw h0 (lt_line rfl rfl (by decide))).path hp).path (open_mma R U.doo rfl hx Q rfl (.inl (by rw [hv]; exact Nat.succ_pos _)))).path (edge U.ev (by rcases hop with ⟨_, h⟩ | ⟨-, _, h⟩ <;> rw [h] <;> rfl))
  | @load t' _ _ _ _ _ _ _ _ _ _ U hx hc'' hv hq hop =>
    obtain ⟨hw', -⟩ := at_tcld (R.mem U.doo).1 hx
    obtain ⟨g, hg1, hg2, hg3⟩ := W.set.thread (w := 0) (l := 0) hc' (by decide) (by decide)
    obtain ⟨_, q, _, Q, hb, _, _, a', _, A, -, hp⟩ := six R U.doo hw' (.inl (by rw [hv]; exact Nat.succ_pos _)) (hg1.trans hc''.symm) ⟨hg2, hg3⟩
    exact (((hG.own R A hg1 hg2 hg3 (lt_line rfl rfl (by decide))).path hp).path (open_load R U.doo hx Q hb (.inl (by rw [hv]; exact Nat.succ_pos _)))).path (edge U.ev (by rw [hop]; rfl))

/-- **The giving back comes after them.** -/
theorem free_gt (R : W.Right) (hc' : c < k.nctas) {o : Val} (F : W.Do t i x 2 (.acc ⟨cells c, .rmw .weak (.dealloc (rk k c % 2) 0 16) none o⟩) b) (hx : x.act = .dealloc) (hc : t.1.val = c) (ha : W.Cel c q a) (hu : W.IsUnit a) (hl : W.H.In a (.cell c r q)) : W.H.BaseCause a b := by
  cases ha with
  | grant D | free D => obtain ⟨_, _, h⟩ := hu; rw [D.ev] at h; cases h
  | @sum t' _ _ _ _ _ _ _ _ _ _ U hx' hc'' hv hq hop =>
    obtain ⟨hw', -, -, v2, hv2, _, -, -, hp, -⟩ := at_mma (R.mem U.doo).1 hx'
    obtain ⟨g, hg1, hg2, -⟩ := W.set.thread (w := 4) (l := 0) hc' (by decide) (by decide)
    rw [clu_of_fst W hc' hc'' hc] at hv2
    obtain ⟨f, hF, h⟩ := to_free R F hx rfl (hg1.trans hc.symm) (by omega) hv2
    exact (sum_rep R hF (by rw [hg1]; exact hc''.symm) U rfl (by rcases hop with ⟨_, h⟩ | ⟨-, _, h⟩ <;> rw [h] <;> rfl) hx' hp.1).trans (h hl (cell_space W))
  | @load t' _ _ _ _ _ _ _ _ _ _ U hx' hc'' hv hq hop =>
    obtain ⟨hw', v2, hv2, -, -, hp, -⟩ := at_tcld (R.mem U.doo).1 hx'
    have e : clu t' = clu t := by unfold clu; rw [hc'', hc]
    rw [e] at hv2
    obtain ⟨f, hF, h⟩ := to_free R F hx rfl (hc''.trans hc.symm) hw' hv2
    exact (load_rep R hF U hx' hp.1 (by rw [hop]; rfl)).trans (h hl (cell_space W))

/-- Products of a pair are of one thread. -/
theorem mult_ext (R : W.Right) {y y' : Ev Loc} {s a' q0 s1 a1 q1 : Nat} {acc acc1 : Bool} (D : W.Do t i x j y a) (D' : W.Do u i' x' j' y' b) (hx : x.act = .mma s a' acc q0) (hx' : x'.act = .mma s1 a1 acc1 q1) (hc : t.1.val = u.1.val) : t = u := by
  obtain ⟨hw, -, hl, -⟩ := at_mma (R.mem D).1 hx
  obtain ⟨hw', -, hl', -⟩ := at_mma (R.mem D').1 hx'
  exact thread_ext hc (hw.trans hw'.symm) (by rw [(R.mem D).2 hl, (R.mem D').2 hl', el, el, Fin.ext hc, hw, hw'])

/-- Products into one accumulator follow each other in the pipe (S:41190–41206), whether they write or add. -/
theorem sum_sum (R : W.Right) {rc rc' : Rec} {b0 b0' : Access Loc Nat .unit} {i0 i0' : E} {b1 b1' : Access Loc E .unit} {A : Nat × Nat} (U : W.Unit t i x rc n (.mma m A) b0 i0 a b1) (U' : W.Unit t i' x' rc' n' (.mma m A) b0' i0' b b1') (h : x.lt x')
    (hp : pipes (.mma m A, b1.op.operand?) (.mma m A, b1'.op.operand?) = true) : W.H.BaseCause a b :=
  (Pipe.base ⟨i0, i0', .mma m A, .mma m A, ⟨by simp [issueOf, U.ev], by simp [asyncOp, U.issue]⟩, ⟨by simp [issueOf, U'.ev], by simp [asyncOp, U'.issue]⟩, do_po R U.doo U'.doo (.inl h), by simpa [Exec.operand?, acc?, U.ev, U'.ev] using hp, nofun⟩).reach

/-- A square's sums come before the loads of that square, and of a later one of the same accumulator. -/
theorem sum_load (R : W.Right) {rc rc' : Rec} {b0 b0' : Access Loc Nat .unit} {i0 i0' : E} {b1 b1' : Access Loc E .unit} {A : Nat × Nat} {s a' q0 n0 : Nat} {acc : Bool} (U : W.Unit t i x rc n (.mma m A) b0 i0 a b1) (hx : x.act = .mma s a' acc q0) (hv : x.v = v + 1) (ho : b1.op.obj = false)
    (U' : W.Unit u i' x' rc' n' .tcLd b0' i0' b b1') (hx' : x'.act = .tcld n0) (hv' : x'.v = v' + 1) (ho' : b1'.op.obj = false) (hu : fst k u.1 = t.1) (hle : v ≤ v') (h4 : v % 4 = v' % 4) : W.H.BaseCause a b := by
  obtain ⟨hw', v2, hv2, _, -, hp, -⟩ := at_tcld (R.mem U'.doo).1 hx'
  obtain rfl : v2 = v' := by omega
  obtain ⟨n, x0, q, b, Q, h1, h2, h3⟩ := sum_heard R U rfl ho hx hv U'.doo hw' hu hv2 hle h4 ⟨hp.1, .inr (by omega)⟩
  exact (h3.path (open_load R U'.doo hx' Q h2 (.inr ⟨h1.1.trans hp.1.symm, h1.2.1, by omega⟩))).path (edge U'.ev ho')

/-- **Two uses of a cell, one a write, are in order.** -/
theorem cel_order (R : W.Right) (hc : c < k.nctas) (ha : W.Cel c q a) (hb : W.Cel c q b) (hla : W.H.In a (.cell c r q)) (hlb : W.H.In b (.cell c r q)) (hw : W.H.Writes a) (hne : a ≠ b) (hu : ¬W.H.SameUnit a b) : W.H.BaseCause a b ∨ W.H.BaseCause b a := by
  rcases ha.kind with hua | ⟨t, i, b0, o, D, h1, h2, h3⟩ | ⟨t, i, x, o, D, hx, h1, h2, h3⟩
  rotate_left
  · exact .inl (grant_lt R hc D h1 h2 h3 hb hne.symm)
  · rcases hb.kind with hub | ⟨t', i', b0, o, D', h1', h2', h3'⟩ | ⟨t', i', x', o, D', hx', h1', h2', h3'⟩
    · exact .inr (free_gt R hc D hx h3 hb hub hlb)
    · exact .inr (grant_lt R hc D' h1' h2' h3' ha hne)
    · exact (hne (back_one R D D' (.inr ⟨hx, hx'⟩) h2 h2' (h3.trans h3'.symm) fun _ _ _ h => by
        have a1 : Loc.cell c 0 0 ∈ cells c := mem_cells.2 ⟨0, by decide, 0, by decide, rfl⟩
        rw [h] at a1; cases List.mem_singleton.1 a1)).elim
  rcases hb.kind with hub | ⟨t', i', b0, o, D', h1', h2', h3'⟩ | ⟨t', i', x', o, D', hx', h1', h2', h3'⟩
  rotate_left
  · exact .inr (grant_lt R hc D' h1' h2' h3' ha hne)
  · exact .inl (free_gt R hc D' hx' h3' ha hua hla)
  cases ha with
  | grant D | free D => obtain ⟨_, _, h⟩ := hua; rw [D.ev] at h; cases h
  | load U _ _ _ _ hop => simp [Exec.Writes, acc?, U.ev, hop, Op.writes] at hw
  | @sum t i x rc b0 i0 b1 s q0 v acc U hx hct hv hq hop =>
    have hop : b1.op.operand? = none ∧ b1.op.obj = false := by
      rcases hop with ⟨n, h⟩ | ⟨-, o, h⟩
      · rw [h]; exact ⟨rfl, rfl⟩
      · simp [Exec.Writes, acc?, U.ev, h, Op.writes] at hw
    cases hb with
    | grant D | free D => obtain ⟨_, _, h⟩ := hub; rw [D.ev] at h; cases h
    | @sum t' i' x' rc' b0' i0' b1' s' q0' v' acc' U' hx' hct' hv' hq' hop' =>
      have hop' : b1'.op.operand? = none ∨ b1'.op.operand? = some .acc := by rcases hop' with ⟨_, h⟩ | ⟨-, _, h⟩ <;> rw [h] <;> simp [Op.operand?]
      obtain rfl := mult_ext R U.doo U'.doo hx hx' (hct.trans hct'.symm)
      have h4 : v % 4 = v' % 4 := by omega
      rw [← h4] at U'
      by_cases h : x.lt x'
      · exact .inl (sum_sum R U U' h (by rcases hop' with h | h <;> rw [hop.1, h] <;> simp [pipes]))
      by_cases h' : x'.lt x
      · exact .inr (sum_sum R U' U h' (by rcases hop' with h | h <;> rw [hop.1, h] <;> simp [pipes]))
      obtain ⟨rfl, rfl⟩ := R.once U.doo U'.doo (by unfold Entry.lt at h h'; omega)
      exact (hu (U.same U')).elim
    | @load t' i' x' rc' n' b0' i0' b1' v' n0' o' U' hx' hct' hv' hq' hop' =>
      obtain ⟨hw', v2, hv2, -, -, hp, -⟩ := at_tcld (R.mem U'.doo).1 hx'
      obtain rfl : v2 = v' := by omega
      have h4 : v % 4 = v2 % 4 := by omega
      have hf : fst k t'.1 = t.1 := by rw [hct', hct]
      by_cases hle : v ≤ v2
      · exact .inl (sum_load R U hx hv hop.2 U' hx' hp.1 (by rw [hop']; rfl) hf hle h4)
      · right
        obtain ⟨f, hF, h⟩ := to_mma R U.doo rfl hx hv hf hw' (by omega) h4.symm
        exact ((load_rep R hF U' hx' hp.1 (by rw [hop']; rfl)).trans (h hlb (cell_space W))).path (edge U.ev hop.2)
end World
end Lachesis.GemmListener

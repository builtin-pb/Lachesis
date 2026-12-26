import Kernels.MegaMoeEightGpus.Told12
import Kernels.MegaMoeEightGpus.OutAddr
import Kernels.MegaMoeEightGpus.UseR
import Kernels.MegaMoeEightGpus.PlainU
import Kernels.MegaMoeEightGpus.FarewellGeneric

/-! # The words of the blocks' counts, in the launch and at its end -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem grid_wait_lines : line 279 = (none, .asyncWait .grid) ∧ line 6503 = (none, .asyncWait .start) ∧ line 6504 = (none, .bra 0) := by decide +kernel
theorem dom279 : domOk 279 [(280, 6503)] = true := by decide +kernel
theorem head_counts : ∀ x ∈ headT, 768 < x.2.2 → x.2.1 < 3840 → x.1 ∈ [332, 368, 405, 791, 794, 797] ∨ x.1 = 5857 := by decide

namespace World
/-- **The launch reads its own rows' experts as the call has them** (306, 453): it does so behind its wait for the writer. -/
theorem experts (U : W.X.Each Uses) : Experts W := fun {e t i j x w b} h1 h2 h3 h4 h5 h6 => by
  have hi := ev_len h1
  have hlt : W.pc t i < tlen := by
    have h7 := (W.nx (List.getElem?_eq_getElem hi)).lt
    by_contra h8
    have h7 : W.pc t i < 6505 := h7
    have h8 : ¬W.pc t i < 6503 := h8
    obtain ⟨_, n, rc, q1, q2, q3⟩ := own_pos h1
    cases q1
    have hv := valid_of_ev h1 (by simp) q2
    have hl : line (W.st t i).pc = (none, .asyncWait .start) ∨ line (W.st t i).pc = (none, .bra 0) := by
      rcases (show W.pc t i = 6503 ∨ W.pc t i = 6504 by omega) with h | h
      · exact .inl ((congrArg line h).trans grid_wait_lines.2.1)
      · exact .inr ((congrArg line h).trans grid_wait_lines.2.2)
    rcases hl with hl | hl
    · obtain ⟨told, pick, h⟩ := (W.nx q2).step_of hl hv
      simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      obtain ⟨st, q4, q5⟩ := Option.bind_eq_some_iff.1 q3
      rw [List.mem_singleton.1 (List.mem_of_getElem? q4)] at q5
      cases List.mem_singleton.1 (List.mem_of_getElem? q5)
    · obtain ⟨told, pick, h⟩ := (W.nx q2).step_of hl hv
      simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp at q3
  obtain ⟨i0, g1, g2, -⟩ := (W.way t).since_dom dom279 hi.le (by change within _ (W.pc t i) = true; unfold tlen at hlt; simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) hlt
  have hi0 : i0 < (W.runs t).length := by omega
  have N := W.nx (List.getElem?_eq_getElem hi0)
  have hl : line (W.st t i0).pc = (none, .asyncWait .grid) := (congrArg line g2).trans grid_wait_lines.1
  have hs : ∀ told pick, (Instr.asyncWait .grid : Instr Nat).step (env k t) (W.st t i0) told pick = some (⟨[[.asyncWait .grid]], []⟩, (W.st t i0).adv) := fun told pick => by simp only [Instr.step]; rfl
  obtain ⟨told, pick, h7⟩ := N.step_of hl (N.takes (N.valid_of hl (hs ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all)))
  rw [hs] at h7
  obtain ⟨v, hv⟩ := there hi0 (past_of h1 i0 g1) (Prod.mk.inj (Option.some.inj h7)).1.symm
  have hx : ∀ n, b.op ≠ .nc n := fun n => by
    have hin : W.H.In e (none, .heap k.r (At.expert + 8 * x + 0)) := by unfold Exec.In; rw [h6]; exact mem_word.2 ⟨0, by omega, rfl⟩
    rcases lands (mine_own h1) (.inl h3) hin with ⟨t', i', j', a, L⟩ | ⟨t', i', L⟩
    · have ev := L.ev
      rw [h1] at ev
      obtain ⟨-, -, -, e1⟩ := Event.own.inj ev
      cases e1
      obtain ⟨rc, r1, r2, st, r3, r4⟩ := L.has
      obtain ⟨y, hy, -⟩ := L.at_
      have key := List.all_eq_true.1 taps_tap _ (List.mem_range.2 (W.nx r1).lt)
      rw [Bool.or_eq_true] at key
      refine no_nc (W.nx r1) r2 (key.resolve_left fun h => ?_) r3 r4 n
      rw [List.isEmpty_iff.1 h] at hy; cases hy
    · obtain ⟨i0, a, _, h, -⟩ := L.ev
      rw [h1] at h; cases h
  have h8 := expert_own U (mine_own h1) h3 (by rw [proxy_own h1 (by rintro fp v h; injection h with h; exact hx v (h ▸ rfl))]; simp) ⟨v, t, i0, 0, hv, .inl (po hv h1 (.inl g1))⟩ (x := x / 6) (p := x % 6) (n := w) (by omega) (Nat.mod_lt _ (by decide)) (by omega) (by rw [h6, show 6 * (x / 6) + x % 6 = x by omega])
  rw [h8, show 256 ^ w = 2 ^ (8 * w) by rw [pow_mul]; norm_num]; rfl

/-- What a launch does at the 384 words: an add of the count's, or a clear of block 0's. -/
theorem count_words (Kn : Experts W) {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (h : W.H.ev e = .own t (t, i) j y) (hpc : W.pc t i ∈ [332, 368, 405, 791, 794, 797]) {o : Nat} (hl : W.H.In e (buf k o)) (ho : 768 ≤ o ∧ o < 3840) :
    Tells W ((o - 768) / 8) e ∨ W.H.ev e = .own t (t, i) 0 (.acc ⟨bytesOf k k.r (768 + 8 * ((o - 768) / 8)) 8, .write .weak 0⟩) ∧ W.pc t i ∈ [791, 794, 797] := by
  have hi := ev_len h
  have hp := past_of h
  have hpc : (∃ x ∈ turns3, W.pc t i = x.ad) ∨ W.pc t i ∈ [791, 794, 797] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc ⊢
    rcases hpc with h | h | h | h
    exacts [.inl ⟨_, .head _, h⟩, .inl ⟨_, .tail _ (.head _), h⟩, .inl ⟨_, .tail _ (.tail _ (.head _)), h⟩, .inr h]
  have same : ∀ {e'}, W.H.fp e = wordAt k.r (768 + 8 * e') 8 → e' = (o - 768) / 8 := fun {e'} h1 => by
    unfold Exec.In at hl
    rw [h1] at hl
    obtain ⟨q, hq, h2⟩ := mem_word.1 hl
    have := (Front.Loc.heap.inj (Prod.mk.inj h2).2).2; omega
  rcases hpc with ⟨x, hx, hpc⟩ | hpc
  · have T := tells_at Kn hx h hpc
    exact .inl (same T.facts.2.2.2.1 ▸ T)
  · obtain ⟨e', -, hrc⟩ := clears_word hi hp hpc
    obtain ⟨rfl, rfl⟩ := rec_one h (List.getElem?_eq_getElem hi) (by rw [hrc])
    exact .inr ⟨same (fp_word W.set.gpu h) ▸ h, hpc⟩

section
variable (U : W.X.Each Uses) (B : Begins W) (Kn : Experts W)
include U B Kn

/-- An add of the count is before a clear of its word. -/
theorem tell_clear {e : Nat} {a z : W.E} {t : Thread k} {i : Nat} (ha : Tells W e a) (hz : W.H.ev z = .own t (t, i) 0 (.acc ⟨bytesOf k k.r (768 + 8 * e) 8, .write .weak 0⟩)) (hpc : W.pc t i ∈ [791, 794, 797]) : W.H.Cause a z := by
  have f := ha.facts
  obtain ⟨x, hx, u, j, v, h1, h2, h3, h6⟩ := ha
  obtain ⟨r1, -, -, r2⟩ := lane_low (ev_len h6) (past_of h6) hx (by rw [h1]; simp)
  exact W.ha.base_cause (grid_cross U B h6 hz (fore_low (ev_len h6) r1 (by omega)) (clear_aft (ev_len hz) (past_of hz) hpc) f.2.2.2.2.2.2.2.2 (by simp [Exec.tcgen05, hz])) f.2.2.2.2.2.2.2.1 (proxy_own hz (by simp)) (same_addr h6 hz)

/-- **The launch's own uses of the 384 words are in order**: the blocks' adds are atomic with one another and before block 0's clears. `H` says who touches the head of the buffer (`use_head`). -/
theorem counts_neat (H : ∀ {e : W.E} {o : Nat}, W.Mine e → W.H.IsMemOp e → o < 37632 → W.H.In e (buf k o) → HeadUse W e k.r o) : NeatBuf W 768 3840 := fun o h1 h2 => by
  have use : ∀ {e}, W.Mine e → W.H.IsMemOp e → W.H.In e (buf k o) → ∃ (t : Thread k) (i j : Nat) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ W.pc t i ∈ [332, 368, 405, 791, 794, 797] := fun {e} hm hmo hl => by
    obtain ⟨t, i, j, b, g1, y, hy, v, j', hv, hj, hsum, x, hx, g2, g3⟩ := H hm hmo (by omega) hl
    refine ⟨t, i, j, _, g1, ?_⟩
    rcases head_counts x hx (by omega) (by omega) with h | h
    · exact g2 ▸ h
    rw [g2] at h
    obtain ⟨r, hr, ha⟩ := fetch_at Kn (ev_len g1) (past_of g1) h
    rw [h, fetch_tap] at hy
    cases List.mem_singleton.1 hy
    rw [ha] at hv
    have := Option.some.inj hv
    simp only at hj
    omega
  have pr : ¬Shared o := (by unfold Shared At.token At.sharedInner At.size; omega)
  refine ⟨fun {e} hm hmo hl => (U k.κ W.set ⟨e, hm⟩).words hm hmo W.set.gpu (by unfold At.words; omega) hl, fun {a b} ha hb ne wa mb la lb _ => ?_⟩
  obtain ⟨t, i, j, y, a1, a2⟩ := use ha (.inr wa) la
  obtain ⟨u, i', j', y', b1, b2⟩ := use hb mb lb
  rcases count_words Kn a1 a2 la ⟨h1, h2⟩ with A | ⟨A, A'⟩ <;> rcases count_words Kn b1 b2 lb ⟨h1, h2⟩ with B' | ⟨B', B''⟩
  · obtain ⟨-, -, _, _, _, -, -, -, h⟩ := A
    obtain ⟨-, -, _, _, _, -, -, -, h'⟩ := B'
    exact .inl (gpu_atomic h h' rfl rfl)
  · exact .inr (.inl (tell_clear U B Kn A B' B''))
  · exact .inr (.inr (.inl (tell_clear U B Kn B' A A')))
  · refine .inr (.inr (.inr ⟨?_, ?_, ?_, ?_, ?_⟩))
    · simp [Exec.WriteOnly, Exec.Writes, Exec.Reads, Exec.acc?, A, Op.writes, Op.reads]
    · simp [Exec.WriteOnly, Exec.Writes, Exec.Reads, Exec.acc?, B', Op.writes, Op.reads]
    · rw [fp_word W.set.gpu A, fp_word W.set.gpu B']
    · simp [Exec.wv, Exec.acc?, A, B']
    · simp [Exec.wv, Exec.acc?, A]
end
end World
end Lachesis.MegaMoeEightGpus

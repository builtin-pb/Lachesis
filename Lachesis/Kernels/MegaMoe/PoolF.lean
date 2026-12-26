import Kernels.MegaMoe.PoolU
import Kernels.MegaMoe.OwnSaid
import Kernels.MegaMoe.OwnRow2
import Kernels.MegaMoe.OwnRec
import Kernels.MegaMoe.Told4

/-! # What is written there, for which place, by whom -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem poolSt_lines : (pullSt.all fun p => match line p with | (none, .st .weak (.sp .global) 4 _ [_]) => true | _ => false) = true ∧ ((poolLs.all fun p => pullSt.any (Nat.beq p) || !gwr (line p).2) = true) := by decide +kernel

namespace World
/-- One event is all that a thread has of a record of one. -/
theorem sole_ev {t : Thread k} {i j : Nat} {e : W.E} {y z : Ev Loc} (hrec : (W.runs t)[i]? = some ⟨[[z]], []⟩) (he : W.H.ev e = .own t (t, i) j y) : j = 0 ∧ y = z := by
  obtain ⟨i1, n, rc, h1, h2, h3⟩ := own_pos he
  cases h1
  rw [hrec] at h2; cases h2
  match j, n, h3 with
  | 0, 0, h3 => exact ⟨rfl, by simpa using h3.symm⟩
  | 0, n + 1, h3 => simp at h3
  | j + 1, _, h3 => simp at h3

/-- Lane 0 or 1 of a warp tells place `q` in the turn in which its mate `t` does record `i`. -/
def Told (W : World k d C) (t : Thread k) (i q : Nat) : Prop := ∃ (u : Thread k) (j : Nat), Mate u t ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.TellsAt u j ∧ trn W u j = trn W t i ∧ q = plc W u j ∧ (W.pc u j < 575 ↔ W.pc t i < 575) ∧
  (W.pc t i = 537 ∨ W.pc t i = 804 → ln u = 0) ∧ (W.pc t i = 823 → ln u = 1) ∧ (W.pc t i = 496 ∨ W.pc t i = 763 → ln u = ln t / 16) ∧ (W.pc t i ∈ wtSt ∨ (∃ c, (W.pc t i, c) ∈ owSt) → u = t)
/-- Byte `o` of the buffer is one that the line stores for place `q`. -/
def Spot (W : World k d C) (t : Thread k) (i q o : Nat) : Prop :=
  W.pc t i ∈ [537, 804, 823] ∧ (∃ x < 2048, o = 192314112 + 2048 * q + x) ∨ (W.pc t i = 496 ∨ W.pc t i = 763) ∧ (∃ x < 4, o = 235567872 + 4 * (168960 * (ln t % 16) + 256 * (q / 240) + scr (q % 240)) + x) ∨
    W.pc t i ∈ wtSt ∧ (∃ x < 4, o = 246381312 + 4 * q + x) ∨ ∃ c, (W.pc t i, c) ∈ owSt ∧ ∃ x < 4, o = 155357952 + 12 * q + c + x
/-- Event `e` is what a copy or a plain store of record `i` writes. -/
def Put (W : World k d C) (e : W.E) (t : Thread k) (i : Nat) : Prop :=
  W.pc t i ∈ [537, 804, 823] ∧ (∃ (e0 : W.E) (y : Ev Loc) (b : Access Loc W.E .unit), W.H.ev e0 = .own t (t, i) 0 y ∧ W.H.ev e = .unit e0 b) ∨
    W.pc t i ∈ pullSt ∧ ∃ (fp : List Loc) (n : Nat), W.H.ev e = .own t (t, i) 0 (.acc ⟨fp, .write .weak n⟩) ∧ (W.runs t)[i]? = some ⟨[[.acc ⟨fp, .write .weak n⟩]], []⟩

/-- **Whatever is written there is written for a place**, which a lane of the warp tells in the same turn. -/
theorem put_for (TN : Totals W N) {e : W.E} {l : Loc} {o : Nat} (hw : W.H.Writes e) (hi0 : ¬W.H.IsInit e) (hl : W.H.In e l) (ho : k.allocLoc 1 (bufA k + o) = some l) (hR : Pooled o) :
    ∃ t i q, i < (W.runs t).length ∧ W.Past t i ∧ q ≤ 21119 ∧ W.Put e t i ∧ W.Told t i q ∧ W.Spot t i q o := by
  obtain ⟨-, h64, h16⟩ := buf_room W
  obtain rfl : l = .heap 0 o := Option.some.inj (ho.symm.trans (W.set.arr_loc .buffer (show o < Arr.size k .buffer by change o < 371311872; unfold Pooled at hR; omega)))
  rcases dev_use TN hl hi0 with ⟨t, i, j, b, rc, hev, hr, hv, hp, ⟨st, h1, h2⟩, hg, -, hgw, y, g1, v, j', g4, g5, g6, g7⟩ | ⟨⟨i0, b, hev⟩, -⟩
  · have hi := (List.getElem?_eq_some_iff.1 hr).1
    have hvo := KLaunch.allocLoc_inj g7 ho
    have hin := own_who TN hi hp g1 g4 g5 hvo hR
    have hbw : b.op.writes = true := by
      rcases b with ⟨fp, op⟩
      cases op <;> simp [Exec.Writes, Exec.acc?, hev, Op.writes, Op.mapR] at hw ⊢
    have hst : W.pc t i ∈ pullSt := by
      have := List.all_eq_true.1 poolSt_lines.2 _ hin
      rw [hgw hbw, Bool.or_eq_true] at this
      obtain ⟨p, k1, k2⟩ := List.any_eq_true.1 (this.resolve_right (by simp))
      rw [Nat.beq_eq] at k2; rw [show W.pc t i = p from k2]; exact k1
    obtain ⟨a, x0, hln⟩ : ∃ a x, line (W.pc t i) = (none, .st .weak (.sp .global) 4 a [x]) := by
      have := List.all_eq_true.1 poolSt_lines.1 _ hst
      split at this
      · exact ⟨_, _, ‹_›⟩
      · cases this
    have hput : ∀ {v : Nat}, (W.st t i).val (env k d t) a = some v → bufA k ≤ v → v + 4 ≤ bufA k + 371311872 → v % 4 = 0 → W.Put e t i := fun {v} e1 e2 e3 e4 => by
      obtain ⟨tx, -, e5⟩ := (W.nx hr).reads (show line (W.st t i).pc = _ from hln) x0 (by simp [Instr.srcs])
      have hrec := (W.nx hr).rec_st1 (show line (W.st t i).pc = _ from hln) e1 (W.set.glBytes t (buf_room W).1 e2 e3 (by decide) e4) e5
      rw [hrec] at hr
      obtain ⟨rfl, e6⟩ := sole_ev hr hev
      rw [e6] at hev
      exact .inr ⟨hst, _, _, hev, hr⟩
    rw [hln, show gtaps (.st .weak (.sp .global) 4 a [x0]) = [(a, 4)] from rfl, List.mem_singleton] at g1
    subst g1
    have hy : (a, 4) ∈ gtaps (line (W.pc t i)).2 := by rw [hln]; exact .head _
    have fin : ∀ {z}, (W.st t i).val (env k d t) a = some (bufA k + z) → o = z + j' ∧ j' < 4 := fun {z} e1 => by
      rw [g4] at e1; cases e1; exact ⟨by omega, g5⟩
    by_cases hs : W.pc t i = 496 ∨ W.pc t i = 763
    · obtain ⟨u, j2, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := scale_put hi hp hs
      have a9 := (a9 _ hy).2
      have hsc := scr_lt (show plc W u j2 % 240 < 240 from Nat.mod_lt _ (by decide))
      obtain ⟨f1, f2⟩ := fin (z := 235567872 + 4 * (168960 * (ln t % 16) + 256 * (plc W u j2 / 240) + scr (plc W u j2 % 240))) (by rw [a9, Nat.add_assoc])
      refine ⟨t, i, _, hi, hp, a7, hput a9 (by omega) (by omega) (by omega), ⟨u, j2, a1, a3, a4, a5, a6, rfl, ?_, ?_, ?_, fun _ => a2, ?_⟩, .inr (.inl ⟨hs, j', f2, f1⟩)⟩
      · rw [← a8]; omega
      · omega
      · omega
      · rintro (h | ⟨c, h⟩)
        · simp only [wtSt, List.mem_cons, List.not_mem_nil, or_false] at h; omega
        · simp only [owSt, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; omega
    · have hwo : W.pc t i ∈ wtSt ∨ ∃ c, (W.pc t i, c) ∈ owSt := by
        simp only [pullSt, wtSt, owSt, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hst ⊢
        rcases hst with h | h | h | h | h | h | h | h | h | h
        · exact absurd (.inl h) hs
        · exact .inl (.inl h)
        · exact .inr ⟨0, by simp [h]⟩
        · exact .inr ⟨4, by simp [h]⟩
        · exact .inr ⟨8, by simp [h]⟩
        · exact absurd (.inr h) hs
        · exact .inl (.inr h)
        · exact .inr ⟨0, by simp [h]⟩
        · exact .inr ⟨4, by simp [h]⟩
        · exact .inr ⟨8, by simp [h]⟩
      obtain ⟨a1, a2, a3, a4⟩ := plain_at hi hp hwo
      have told : W.Told t i (plc W t i) := ⟨t, i, ⟨rfl, rfl⟩, hi, hp, a1, rfl, rfl, Iff.rfl, fun h => by
        exfalso; simp only [pullSt, List.mem_cons, List.not_mem_nil, or_false] at hst; omega, fun h => by exfalso; simp only [pullSt, List.mem_cons, List.not_mem_nil, or_false] at hst; omega, fun h => absurd h hs, fun _ => rfl⟩
      rcases hwo with h | ⟨c, h⟩
      · have a3 := (a3 h _ hy).2
        obtain ⟨f1, f2⟩ := fin (z := 246381312 + 4 * plc W t i) (by rw [a3, Nat.add_assoc])
        exact ⟨t, i, _, hi, hp, a2, hput a3 (by omega) (by omega) (by omega), told, .inr (.inr (.inl ⟨h, j', f2, f1⟩))⟩
      · have a4 := (a4 c h _ hy).2
        have hc : c ≤ 8 ∧ c % 4 = 0 := (by decide : ∀ x ∈ owSt, x.2 ≤ 8 ∧ x.2 % 4 = 0) _ h
        obtain ⟨f1, f2⟩ := fin (z := 155357952 + 12 * plc W t i + c) (by rw [a4]; congr 1; omega)
        exact ⟨t, i, _, hi, hp, a2, hput a4 (by omega) (by omega) (by omega), told, .inr (.inr (.inr ⟨c, h, j', f2, f1⟩))⟩
  · obtain ⟨t, i, y, h1, hi, hp, ⟨h2, h3⟩ | ⟨h2, -⟩⟩ := pool_copy TN hev hl ho hR
    swap
    · exfalso
      rcases b with ⟨fp, op⟩
      cases op <;> simp [Exec.Writes, Exec.acc?, hev, Op.writes] at hw h2
    obtain ⟨δ, hx⟩ : ∃ δ, (W.pc t i, δ) ∈ pullOut := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h | h | h <;> rw [h]
      · exact ⟨0, by simp [pullOut]⟩
      · exact ⟨0, by simp [pullOut]⟩
      · exact ⟨2048, by simp [pullOut]⟩
    obtain ⟨-, -, -, ls, ld, r, w, u0, vd, c1, c2, c3, -, c4, ⟨u, j', c5, c6, c7, c8⟩, c9⟩ := out_events TN hx h1
    have hew : e = w := (c4 hev).resolve_left fun h => by
      rw [h, c1] at hev
      injection hev with _ hev; subst hev; cases h3
    rw [hew] at hl
    have hl : Loc.heap 0 o ∈ ld := by simp only [Exec.In, Exec.fp, c2] at hl; exact hl
    obtain ⟨x, e1, e2⟩ := (mem_run c9).1 hl
    have e2 := KLaunch.allocLoc_inj ((locGl W.set).1 e2) ho
    have hlow : plc W u j' ≤ 21119 := by unfold plc; split <;> [exact (pool_low j' c7.lt.le).1; exact (pool_low j' c7.lt.le).2]
    have hbody := c7.body
    have hδ : (W.pc t i = 537 ∨ W.pc t i = 804 → δ = 0) ∧ (W.pc t i = 823 → δ ≠ 0) := by
      simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
    have htell : W.TellsAt u j' := by
      rcases hbody with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
      · refine .inl ⟨b1, b2, ?_⟩
        rw [c6, ite_eq_left]
        simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; omega
      · exact .inr ⟨b1, b2, by rw [c6]; split <;> omega⟩
    refine ⟨t, i, _, hi, hp, hlow, .inl ⟨h2, i0, y, b, h1, hev⟩, ⟨u, j', c5, c7.lt, c7.past.mono (Nat.le_succ _), htell, c7.turn, rfl, by omega, fun h => by rw [c6, ite_eq_left (hδ.1 h)], fun h => by rw [c6, ite_eq_right (hδ.2 h)], ?_, ?_⟩, .inl ⟨h2, x, e1, by omega⟩⟩
    · intro h; exfalso; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; omega
    · intro h; exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h with h | ⟨c, h⟩
      · simp only [wtSt, List.mem_cons, List.not_mem_nil, or_false] at h; omega
      · simp only [owSt, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; omega
end World
end Lachesis.MegaMoe

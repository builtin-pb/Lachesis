import Kernels.MegaMoe.Whole
import Kernels.MegaMoe.Wrote
import Kernels.MegaMoe.Places

/-! # What is written of the device's memory -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- **Whatever is written of the device's memory is a number**, where every read of data finds one. -/
theorem written_num (hF : W.H.Fed) {w : W.E} {a x : Nat} (hw : W.H.Writes w) (hl : W.H.In w (.heap a x)) (hi : ¬W.H.IsInit w) : ∃ n, W.H.wv w = .num n := by
  rcases dev_use (told_all_right W) hl hi with ⟨t, i, j, b, rc, hev, -, -, -, -, -, h, -⟩ | ⟨⟨i0, b, hev⟩, -⟩
  · obtain ⟨fp, op⟩ := b
    rcases h with h | ⟨sm, n, rfl⟩ | ⟨sm, o, xs, s, bk, v, rfl⟩
    · exfalso; cases op <;> simp [Exec.Writes, Exec.acc?, hev, Op.writes, Op.mapR] at hw h
    · exact ⟨n, by simp [Exec.wv, hev, Exec.acc?, Op.mapR]⟩
    · obtain ⟨m, hm⟩ := hF.value W.ha (r := w) (by simp [Exec.Reads, Exec.acc?, hev, Op.reads, Op.mapR]) (by simp [Exec.obj, Exec.acc?, hev, Op.obj, Op.mapR, Upd.obj])
      obtain rfl : v = .num m := by simpa [Exec.rv, Exec.acc?, hev, Op.rv?, Op.mapR] using hm
      exact ⟨_, by simp only [Exec.wv, hev, Exec.acc?, Op.mapR, Upd.eval]; rfl⟩
  · obtain ⟨t, n, u, j, rc, b0, y, hr, h1, hi0, -, h4, -, h6, h7, h8, h9⟩ := unit_pos hev
    obtain ⟨hv, un, h10, h11⟩ := unit_valid hr h1
    obtain ⟨fp, op⟩ := b
    have hop : op.writes = true := by cases op <;> simp [Exec.Writes, Exec.acc?, hev, Op.writes] at hw ⊢
    rcases unit_shape W.set (W.nx hr) hv (List.mem_of_getElem? h10) (List.mem_of_getElem? h11) with ⟨_, _, h⟩ | ⟨m, h⟩ | ⟨_, _, _, _, h, -⟩ | ⟨-, -, h⟩
    · rw [show op.writes = b0.op.writes from h7, h] at hop; cases hop
    · have h := (h9 _ _).1 h
      simp only at h; subst h
      exact ⟨m, by simp [Exec.wv, hev, Exec.acc?]⟩
    · cases op with
      | copy q =>
        obtain ⟨b1, i1, o, v, g1, g2⟩ := copy_from hev
        obtain ⟨m, g3⟩ := hF.value W.ha (r := q) (by simp [Exec.Reads, Exec.acc?, g1, g2, Op.reads]) (by simp [Exec.obj, Exec.acc?, g1, g2, Op.obj])
        exact ⟨m, by rw [← g3]; simp [Exec.wv, hev, Exec.acc?]⟩
      | read => cases hop
      | write s m => exact ⟨m, by simp [Exec.wv, hev, Exec.acc?]⟩
      | rmw s q w v => have := h6 s q w v rfl; rw [h] at this; cases this
    · exfalso
      obtain ⟨q, -, v, v', sp, -, -, g3, g4⟩ := h
      obtain ⟨c, o, g5, -, g6⟩ := mb_named W.set g3 g4
      have hin : Loc.heap a x ∈ mb c o := by rw [← g6, ← h4]; simpa only [Exec.In, Exec.fp, hev] using hl
      simp [mb, sm] at hin

/-- **Only the buffer and the output are written.** -/
theorem only_two (hx : (k.prog d).Executes W.runs W.H) {w : W.E} {l : Loc} (hw : W.H.Writes w) (hi : ¬W.H.IsInit w) (hl : W.H.In w l) (hs : W.H.space l = .global) : (∃ j < Arr.size k .buffer, l = .heap 0 j) ∨ ∃ j < Arr.size k .output, l = .heap 1 j := by
  obtain ⟨a, x, rfl⟩ : ∃ a x, l = .heap a x := by
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    obtain ⟨t, i, rc, fp, hr, hv, hh, hlf, -⟩ := source hl hi (w := true) (by simp [hw]) (.inr hw)
    have hp := par_kept W.set (W.nx hr) hv hh hlf
    rw [hsp] at hs
    match l, hs, hp with
    | .heap a x, _, _ => exact ⟨a, x, rfl⟩
    | .byte n none b, _, hp => exact absurd ⟨n, b, rfl⟩ hp
    | .byte _ (some (_, some _)) _, hs, _ => cases hs
    | .byte _ (some (_, none)) _, hs, _ => cases hs
  have at0 : ∀ {o}, o < Arr.size k .buffer → k.allocLoc 1 (bufA k + o) = some (.heap a x) → Loc.heap a x = .heap 0 o := fun h1 h2 => Option.some.inj (h2.symm.trans (W.set.arr_loc .buffer h1))
  rcases heap_event (told_all_right W) hl hi with ⟨o, h1, h2⟩ | ⟨j, h1, h2⟩ | ⟨⟨-, h⟩, -⟩
  · exact .inl ⟨o, common_lt h1, at0 (common_lt h1) h2⟩
  · exact .inr ⟨j, h1, Option.some.inj (h2.symm.trans (W.set.arr_loc .output h1))⟩
  · exact absurd hw h
end World
end Lachesis.MegaMoe

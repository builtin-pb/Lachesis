import Kernels.MegaMoeEightGpus.PlainU

/-! # A kernel's accesses of no place, and of a barrier's words -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- **An access of no place, a tile's part beyond its map's end, is one of data.** -/
theorem use_nowhere (hF : W.H.Fed) {e : W.E} (hM : W.Mine e) (hmo : W.H.IsMemOp e) (hfp : W.H.fp e = []) : W.H.Data e ∧ (W.H.Writes e → (W.H.wv e).owed = false) := by
  obtain ⟨t, i, rc, hr, hv, hp, ⟨j, b, hev, ⟨st, h1, h2⟩, hf⟩ | ⟨i0, b, un, b0, hev, h1, h2, hf, h4, h6, h7, h8, h9⟩⟩ := hM.access hmo
  · exact absurd (List.map_eq_nil_iff.1 (hf.symm.trans hfp)) (own_shape W.set (W.nx hr) hv h1 h2).1
  · have hb : b0.fp = [] := List.map_eq_nil_iff.1 (hf.symm.trans hfp)
    rcases unit_shape W.set (W.nx hr) hv h1 h2 with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩
    · have h := (h8 _ _ _).1 h
      obtain ⟨fp, op⟩ := b; simp only at h; subst h
      exact ⟨.unit_read hev, by simp [Exec.Writes, Exec.acc?, hev, Op.writes]⟩
    · have h := (h9 _ _).1 h
      obtain ⟨fp, op⟩ := b; simp only at h; subst h
      exact ⟨.unit_write hev, fun _ => by simp [Exec.wv, Exec.acc?, hev, Val.owed]⟩
    · obtain ⟨fp, op⟩ := b
      have hw : op.writes = true := by rw [show op.writes = b0.op.writes from h7, h]; rfl
      cases op with
      | copy q =>
        obtain ⟨b1, i1, o, v, g1, g2⟩ := copy_from hev hM
        obtain ⟨m, g3⟩ := hF.value W.ha (r := q) (by simp [Exec.Reads, Exec.acc?, g1, g2, Op.reads]) (by simp [Exec.obj, Exec.acc?, g1, g2, Op.obj])
        have g4 : W.H.wv e = W.H.rv q := by simp [Exec.wv, hev, Exec.acc?]
        exact ⟨.copy hev, fun _ => by rw [g4, g3]; rfl⟩
      | read => cases hw
      | write s m => have := (h9 s m).2 rfl; rw [h] at this; cases this
      | rmw s q w v => have := h6 s q w v rfl; rw [h] at this; cases this
    · exact absurd hb h

/-- **A barrier's update is at a word among the barriers.** -/
theorem use_update {a : W.E} (hM : W.Mine a) (h : W.H.mbUpdate a) : ∃ c o, 229440 ≤ o ∧ o < 229760 ∧ W.H.In a (sm k c o) := by
  have hu : ∃ u, W.H.upd? a = some u ∧ mbI u = true := by
    rcases h with ⟨_, _, h⟩ | h
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩
  obtain ⟨u, hu, hmb⟩ := hu
  have hmo : W.H.IsMemOp a := by
    obtain ⟨t, ⟨i, j, x, hev⟩ | ⟨i0, b, n, x, hev, -⟩⟩ := hM.cases
    · cases x with
      | acc b => obtain ⟨_, op⟩ := b; cases op <;> simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev, Op.mapR, Op.reads, Op.writes]
      | _ => simp [Exec.upd?, Exec.acc?, hev] at hu
    · obtain ⟨_, op⟩ := b; cases op <;> simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev, Op.reads, Op.writes]
  have fin : ∀ {c o : Nat} {fp : List Loc}, sm k c o ∈ fp → W.H.fp a = fp.map k.byte → W.H.In a (sm k c o) := fun {c o fp} h1 h2 => by
    unfold Exec.In; rw [h2]
    exact List.mem_map.2 ⟨_, h1, by rw [sm_def]; exact byteOf_own (S := k.S) (l := .byte smem (some (c, none)) o) (by intro _ _ h; cases h)⟩
  obtain ⟨t, i, rc, hr, hv, hp, ⟨j, b, hev, ⟨st, h1, h2⟩, hf⟩ | ⟨i0, b, un, b0, hev, h1, h2, hf, h4, h6, -⟩⟩ := hM.access hmo
  · obtain ⟨sm', w, v, hop⟩ : ∃ sm' w v, b.op = .rmw sm' u w v := by
      obtain ⟨fp, op⟩ := b
      cases op <;> simp [Exec.upd?, Exec.acc?, hev, Op.mapR] at hu ⊢
      exact hu
    obtain ⟨c, o, h3, h4, h5⟩ := named_at (List.getElem?_eq_some_iff.1 hr).1 hp ((own_shape W.set (W.nx hr) hv h1 h2).2 _ _ _ _ hop hmb)
    exact ⟨c, o, h3, h4, fin h5 hf⟩
  · obtain ⟨sm', w, v, hop⟩ : ∃ sm' w v, b.op = .rmw sm' u w v := by
      obtain ⟨fp, op⟩ := b
      cases op <;> simp [Exec.upd?, Exec.acc?, hev] at hu ⊢
      exact hu
    have hop := h6 _ _ _ _ hop
    rcases unit_shape W.set (W.nx hr) hv h1 h2 with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h, -⟩ | ⟨-, -, h⟩
    · rw [hop] at h; cases h
    · rw [hop] at h; cases h
    · rw [hop] at h; cases h
    · obtain ⟨c, o, h3, h4', h5⟩ := named_at (List.getElem?_eq_some_iff.1 hr).1 hp h
      exact ⟨c, o, h3, h4', fin h5 hf⟩
end World
end Lachesis.MegaMoeEightGpus

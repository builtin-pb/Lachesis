import Kernels.MegaMoe.RingT
import Kernels.MegaMoe.Reads

/-! # Who reads a word of the ring of tasks -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem waits_late : ((List.range len).all fun p => match (line p).2 with | .waitLoop .. => Nat.ble 242 p | _ => true) = true := by decide +kernel

namespace World

/-- **Who reads a word of the ring as a barrier's**: a thread past the opening, or what one issued. -/
theorem ring_reader {b : W.E} {w : TW} {o : Nat} (hs : w.s < 2) (hl : W.H.In b (sm w.c o)) (ho : w.off ≤ o ∧ o < w.off + 8) (hi : ¬W.H.IsInit b) (hr : W.H.Reads b) (hob : W.H.obj b ∨ W.H.blocks b) (hc : w.fill = false → w.c % 2 = 0) :
    W.H.obj b = true ∧ ∃ (t : Thread k) (i j : Nat) (e0 : W.E) (y : Ev Loc), W.H.ev e0 = .own t (t, i) j y ∧ 242 ≤ W.pc t i ∧ ld t.1 = ld w.c ∧
      ((b = e0 ∧ ∃ fp, (∃ s u v, y = .acc ⟨fp, .read s u v⟩) ∨ ∃ s a x u v, y = .acc ⟨fp, .rmw s (.mb a x) u v⟩) ∨ W.H.issueOf b = some e0 ∧ y = .issue .elem) := by
  have hoff : 205904 ≤ w.off ∧ w.off + 8 ≤ 205936 := by unfold TW.off; split <;> omega
  by_cases hw : W.H.Writes b
  · rcases ring_hit hs hl ho hi hw hc with ⟨p, n0, n1, u, iz, n, -, -, -, -, -, h⟩ | ⟨m, p, -, t, i, i0, hp, hil, h⟩
    · simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr
    · split at h
      · obtain ⟨h1, h2, h3, h4, h5⟩ := h
        have hld : ld t.1 = ld w.c := by rw [← h1]; unfold ld; omega
        have hpc : 242 ≤ W.pc t i := by
          have : ∀ p, fillA p = true ∨ fillS p = true → 242 ≤ p := fun p hp => by
            simp only [fillA, fillS, Bool.or_eq_true, Nat.beq_eq] at hp; omega
          exact this _ (h4.elim (fun h => .inl h.2.1) fun h => .inr h.2.1)
        obtain ⟨j, y, hroot⟩ := h5.root
        have hu : ∃ a x, (if p = 0 then Upd.mb 1 32 else .mb 0 (-16)) = .mb a x := by split <;> exact ⟨_, _, rfl⟩
        obtain ⟨a, x, hu⟩ := hu
        rw [hu] at h5
        rcases h5.upd with ⟨rfl, sm, w', v, h6, -⟩ | ⟨v, h6⟩
        · exact ⟨by simp [Exec.obj, Exec.acc?, h6, Op.obj, Upd.obj], t, i, _, _, _, h6, hpc, hld, .inl ⟨rfl, _, .inr ⟨_, _, _, _, _, rfl⟩⟩⟩
        · have hp0 : p ≠ 0 := by
            rintro rfl
            rcases h4 with h4 | h4
            · obtain ⟨-, -, rfl⟩ := h4; rw [h6] at hroot; cases hroot
            · omega
          have h7 := (h4.resolve_left fun h => hp0 h.1).2.2
          exact ⟨by simp [Exec.obj, Exec.acc?, h6, Access.signal, Op.obj, Upd.obj], t, i, 0, i0, _, h7, hpc, hld, .inr ⟨by simp [Exec.issueOf, h6], rfl⟩⟩
      · obtain ⟨h1, h2, h3, h4, -, rfl, h5⟩ := h
        have hpc : 242 ≤ W.pc t i := by rw [h3]; exact lp_ok t (fun L => 242 ≤ L.A) ⟨by decide, by decide, by decide, by decide, by decide⟩
        rcases h5.upd with ⟨-, sm, w', v, h6, -⟩ | ⟨v, h6⟩
        · exact ⟨by simp [Exec.obj, Exec.acc?, h6, Op.obj, Upd.obj], t, i, _, _, _, h6, hpc, by rw [← h2]; unfold ld; omega, .inl ⟨rfl, _, .inr ⟨_, _, _, _, _, rfl⟩⟩⟩
        · obtain ⟨j, y, h7⟩ := h5.root; rw [h6] at h7; cases h7
  · cases hev : W.H.ev b with
    | init l v => exact absurd ⟨_, _, hev⟩ hi
    | unit i0 x =>
      exfalso
      obtain ⟨fp, op⟩ := x
      cases op with
      | read s u v => cases u; simp [Exec.obj, Exec.blocks, Exec.acc?, hev, Op.obj, Op.blocks] at hob
      | _ => simp [Exec.Writes, Exec.Reads, Exec.acc?, hev, Op.writes, Op.reads] at hw hr
    | own t r0 j y =>
      obtain ⟨i, n, rc, rfl, hrc, hy⟩ := own_pos hev
      cases y with
      | acc x =>
        have hil : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hrc).1
        have N := W.nx hrc
        have hv := valid_of_ev hev (by simp) hrc
        have hxl : sm w.c o ∈ x.fp := by have h := hl; unfold Exec.In Exec.fp at h; rw [hev] at h; exact h
        have hxw : x.op.writes = false := by
          unfold Exec.Writes at hw; rw [hev] at hw; simpa [Exec.acc?, hev] using hw
        obtain ⟨st, hs1, hs2⟩ := Option.bind_eq_some_iff.1 hy
        have hs1 := List.mem_of_getElem? hs1
        have hs2 := List.mem_of_getElem? hs2
        obtain ⟨g, i1, hln⟩ : ∃ g i1, line (W.pc t i) = (g, i1) := ⟨_, _, rfl⟩
        have hg : g = none := bare N hv hln hs1
        subst hg
        rcases own_reads W.set N hv hln hs1 hs2 hxw hxl with ⟨o0, sc, d0, a, ph, q, body, p0, pos, hint, rfl⟩ | ⟨sem, w0, ds, n0, a, rfl⟩ | ⟨a, n0, v, j0, rfl, h1, h2, h3⟩
        · have hlate := List.all_eq_true.1 waits_late _ (List.mem_range.2 N.lt)
          rw [show line (W.st t i).pc = _ from hln, ble_dec, decide_eq_true_eq] at hlate
          obtain ⟨v, l, vq, u0, u1, h1, h2, -, rfl⟩ := N.rec_wait hln hv
          have hx : ∃ s u v, x = ⟨l, .read s u v⟩ ∧ (∃ c, (u = .test (.parity c) ∨ u = .wait (.parity c))) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs1
            rcases hs1 with rfl | rfl <;> (injection List.mem_singleton.1 hs2 with h; subst h)
            · exact ⟨_, _, _, rfl, _, .inl rfl⟩
            · exact ⟨_, _, _, rfl, _, .inr rfl⟩
          obtain ⟨s, u, v', rfl, c', hu⟩ := hx
          obtain ⟨j1, -, h4⟩ := mem_bytes h2 hxl
          obtain ⟨o', -, -, h5⟩ := W.set.own_inv t h4
          obtain ⟨h6, -⟩ := sm_inj h5
          refine ⟨?_, t, i, j, b, _, hev, hlate, by rw [h6], .inl ⟨rfl, _, .inl ⟨_, _, _, rfl⟩⟩⟩
          rcases hu with rfl | rfl <;> simp [Exec.obj, Exec.acc?, hev, Op.obj, Cond.obj]
        · exfalso
          obtain ⟨v, ls, u, pk, -, -, rfl, -⟩ := N.rec_ld hln hv
          rw [List.mem_singleton.1 hs1] at hs2
          obtain ⟨_, -, h6⟩ := List.mem_map.1 hs2
          injection h6 with h6; subst h6
          simp [Exec.obj, Exec.blocks, Exec.acc?, hev, Op.obj, Op.blocks] at hob
        · exfalso
          have h4 := List.all_eq_true.1 spins_global _ (List.mem_range.2 N.lt)
          rw [show line (W.st t i).pc = _ from hln] at h4
          simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h4
          have h5 := val hil (past_of hev) rfl h4.2 _ _ h4.1 (fun _ => rfl)
          rw [h5] at h1; cases h1
          obtain ⟨o', -, h6, h7⟩ := W.set.own_inv t h3
          obtain ⟨-, rfl⟩ := sm_inj h7
          rw [adr_def] at h6; unfold sa at h6; have := rk_lt t; unfold rk at h6; omega
      | _ => simp [Exec.Reads, Exec.acc?, hev] at hr

end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.ring_reader

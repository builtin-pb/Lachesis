import Kernels.MegaMoeEightGpus.FarewellSites

/-! # What a kernel that has ended leaves in the grid's two words and in the count of the calls -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {o p : Nat}

namespace World
section
variable (U : W.X.Each Uses) (B : Begins W)
include U B

/-- The last wait of a launch that has ended: a read at 1082 by block 0's first thread. -/
theorem last_read (ov : Over W) : ∃ (u : Thread k) (i : Nat) (e : W.E) (y : Ev Loc), W.H.ev e = .own u (u, i) 0 y ∧ W.H.tcgen05 e = false ∧ W.pc u i = 1082 ∧ u.1.val = 0 ∧ wp u = 0 := by
  obtain ⟨u, i, hi, hp, hpc⟩ := last_1082 ov
  obtain ⟨g1, g2, c, u0, u1, hr, -⟩ := at1082 U B hi (hp.mono (Nat.le_succ i)) hpc
  obtain ⟨e, he⟩ := hp i (Nat.lt_succ_self i) ((own_of (runs := W.X.all) (List.getElem?_eq_getElem hi)).2 (by rw [hr]; rfl) : ownAt W.X.all u i 0 0 = some (.acc ⟨bytesOf k k.r (At.signal (C.turn k.j)) 4, .read (.strong .acquire .sys) (.test c) u0⟩))
  exact ⟨u, i, e, _, he, by simp [Exec.tcgen05, he], hpc, g1, (low_warp (by omega)).1⟩

/-- In a launch that has ended every block has added to the word. -/
theorem all_added (ov : Over W) (hg : (o, p) ∈ gates) : ∀ b < 148, ∃ a ∈ W.adds o, (W.H.ctaOf a).2 = b := by
  obtain ⟨u, i, e, y, he, ce, hpc, -, hw⟩ := last_read U B ov
  have hi := in_run he
  obtain ⟨z, m, a1, a2, a3⟩ : ∃ (z : Thread k) (m : Nat), m < (W.runs z).length ∧ W.Past z (m + 1) ∧ W.pc z m = p + 1 := by
    rcases gate_o hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨z, m, a1, a2, a3, -⟩ := first_poll_held he ⟨by omega, by omega, by omega⟩ ce
      exact ⟨z, m, a1, a2, a3⟩
    · obtain ⟨z, m, a1, a2, a3, -⟩ := aft_poll he (.inl ⟨by omega, (phase1 hi (by rw [hpc]; decide)).trans (by rw [hpc]; rfl)⟩) ce
      exact ⟨z, m, a1, a2, a3⟩
  obtain ⟨_, _, _, -, h⟩ := gate_heard U hg B a1 a2 a3
  intro b hb
  obtain ⟨t, j, v, a, b1, b2, b3, b4, b5, -⟩ := h b hb
  exact ⟨a, (gate_adds hg).2 ⟨t, j, v, b5, b4, b2, b3⟩, by rw [cta_own b5]; exact b1⟩

open Classical in
/-- **The next call finds each of the grid's words with its bit turned**: the last block's add has left it so. -/
theorem ends_gate (ov : Over W) (hg : (o, p) ∈ gates) : Ends W o 4 (bit C (k.j + 1)) := by
  have hall := all_added U B ov hg
  -- the last of the adds
  obtain ⟨a0, h0, -⟩ := hall 0 (by decide)
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (W.adds o) (fun a => ((W.adds o).filter (W.H.co · a)).card) ⟨a0, h0⟩
  have meet : ∀ {x y}, x ∈ W.adds o → y ∈ W.adds o → x ≠ y → W.H.co x y ∨ W.H.co y x := fun {x y} hx hy ne => by
    obtain ⟨-, -, x3, -, x5⟩ := inA hg hx
    obtain ⟨-, -, y3, -, y5⟩ := inA hg hy
    exact W.ha.wf.co_total x y x3 y3 ⟨_, x5 0 (by decide), y5 0 (by decide)⟩ ne
  have last : ∀ x ∈ W.adds o, x = a ∨ W.H.co x a := fun x hx => by
    by_contra h
    push Not at h
    have hc := (meet hx ha h.1).resolve_left h.2
    have : (W.adds o).filter (W.H.co · a) ⊂ (W.adds o).filter (W.H.co · x) := by
      refine Finset.ssubset_iff_of_subset (fun y hy => ?_) |>.2 ⟨a, Finset.mem_filter.2 ⟨ha, hc⟩, fun h => W.ha.wf.co_irrefl a (Finset.mem_filter.1 h).2⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_filter.2 ⟨h1, W.ha.wf.co_trans _ _ _ h2 hc ⟨_, (inA hg h1).2.2.2.2 0 (by decide), (inA hg hx).2.2.2.2 0 (by decide)⟩⟩
    exact absurd (hmax x hx) (by simpa using Finset.card_lt_card this)
  have hS : insert a ((W.adds o).filter (W.H.co · a)) = W.adds o := by
    ext x
    refine ⟨fun h => (Finset.mem_insert.1 h).elim (· ▸ ha) fun h => (Finset.mem_filter.1 h).1, fun h => ?_⟩
    rcases last x h with rfl | h1
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h, h1⟩)
  obtain ⟨-, hv⟩ := gate_holds U hg B ha
  have hsum : ∑ e ∈ W.adds o, inc (W.H.ctaOf e).2 = 2 ^ 31 := by
    have h1 : (W.adds o).image (fun e => (W.H.ctaOf e).2) = Finset.range 148 := by
      ext c
      rw [Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨e, h, h'⟩ => h' ▸ adds_cta hg h, fun h => hall c h⟩
    rw [← Finset.sum_image (f := inc) (g := fun e => (W.H.ctaOf e).2) (fun x hx y hy h => adds_one hg hx hy h), h1]
    decide +kernel
  have hv : W.H.wv a = .num (bit C (k.j + 1)) := by
    rw [hv]
    congr 1
    rw [← turned_all]
    congr 1
    convert hsum using 2
  obtain ⟨m1, -, w1, f1, -⟩ := inA hg ha
  intro b hb
  refine ⟨a, m1, ⟨w1, by change _ ∈ W.H.fp a; rw [f1]; exact gate_in b hb, fun j hj => ?_⟩, fun w hw ww hin => last w ((gate_adds hg).2 (gate_writer hg hw ww hb hin))⟩
  obtain ⟨h8, h9⟩ := word_get (f1 ▸ hj)
  obtain rfl : j = b := by have h9 := (Prod.mk.inj h9).2; injection h9 with _ h9; omega
  change (W.H.wv a).part 8 j = _
  rw [hv]; exact part_eight _ _

/-- **and the count of the calls one higher.** -/
theorem ends_calls (ov : Over W) : Ends W 16 4 ((C.before + (k.j + 1)) % 2 ^ 32) := by
  obtain ⟨a, ha⟩ := step_ended ov
  have := W.X.ends_of_add (κ := k.κ) U W.set (v := (C.before + k.j) % 2 ^ 32) (n := 4) (o := 16) (m := 1) B.calls (Nat.mod_lt _ (by decide)) (fun b hb => by unfold Shared At.token At.sharedInner; omega) (mine_act ha.1) ha.2
    fun x hx hw b hb hin => by
      obtain ⟨t, i, u, h1, h2⟩ := writes16 (W := W) hx hw hb hin
      exact step_once (W := W) (step_at (W := W) h1 h2) ha
  rwa [show ((C.before + k.j) % 2 ^ 32 + 1) % 256 ^ 4 = (C.before + (k.j + 1)) % 2 ^ 32 by omega] at this
end
end World
end Lachesis.MegaMoeEightGpus

import Kernels.MegaMoeEightGpus.RingS
import Kernels.MegaMoeEightGpus.Start

/-! # A round of the ring of tasks hands its slot on -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- A loop's fence between the reads of its task and the slot's release. -/
def fen (L : World.Lp) : Nat := bif Nat.beq L.K 1221 then 1289 else bif Nat.beq L.K 1636 then 1642 else bif Nat.beq L.K 2099 then 2110 else bif Nat.beq L.K 2490 then 2500 else 3460

namespace World

theorem cta_own {e : W.E} {t : Thread k} {r : k.Th × Nat} {j : Nat} {x : Ev Loc} (h : W.H.ev e = .own t r j x) : W.H.ctaOf e = (k.κ.val, t.1.val) := W.he.own_cta h

theorem home_sm (W : World k C) (c o : Nat) : W.H.home (sm k c o) = (k.κ.val, c) ∧ W.H.space (sm k c o) = .shared := by
  obtain ⟨_, _, _, _, _, hct, hcl, hsp, hh, -⟩ := id W.he
  refine ⟨by rw [hh, sm_def]; rfl, ?_⟩
  rw [hsp, sm_def]
  change ((some k.κ.val).bind (k.S.launches[·]?)).elim Space.global (·.d.V.spaceOf (.byte smem (some (c, none)) o)) = _
  rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]
  rfl

/-- A unit's access of a block's shared memory is performed there. -/
theorem cta_unit {a i0 : W.E} {t : Thread k} {r : k.Th × Nat} {j c o : Nat} {y : Ev Loc} {b : Access Loc W.E .unit} {l : List Loc} (h : W.H.ev a = .unit i0 b) (hi : W.H.ev i0 = .own t r j y) (hf : b.fp = sm k c o :: l) : W.H.ctaOf a = (k.κ.val, c) := by
  obtain ⟨hh, hs⟩ := home_sm W c o
  have ht : W.H.thOf a = some (k.th t) := by unfold Exec.thOf; rw [h]; simp only [hi]
  unfold Exec.ctaOf
  rw [ht, h]
  simp only [hf]
  rw [List.find?_cons_of_pos (by simpa using hs), Option.map_some, Option.getD_some, hh]
theorem mb_cons {c o : Nat} : mb k c o = sm k c o :: ((List.range 7).map fun j => sm k c (o + (j + 1))) := by unfold mb; simp [List.range_succ_eq_map]
/-- A fence before an event of its thread is there. -/
theorem fence_there {t : Thread k} {i i1 j : Nat} {e : W.E} {y : Ev Loc} {f : Fence} (he : W.H.ev e = .own t (t, i) j y) (hlt : i1 < i) (hl : line (W.pc t i1) = (none, .fence f)) : ∃ e', W.H.ev e' = .own t (t, i1) 0 (.fence f) := by
  have hi : i < (W.runs t).length := by obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos he; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  have hr := List.getElem?_eq_getElem (show i1 < (W.runs t).length by omega)
  have N := W.nx hr
  have hstep : ∀ told pick, (Instr.fence f : Instr Nat).step (env k t) (W.st t i1) told pick = some (⟨[[.fence f]], []⟩, (W.st t i1).adv) := fun _ _ => rfl
  have hv := N.takes (N.valid_of hl (hstep ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all))
  obtain ⟨told, pick, h7⟩ := N.step_of hl hv
  rw [hstep] at h7
  have hrc := (Prod.mk.inj (Option.some.inj h7)).1.symm
  exact past_of he i1 hlt ((own_of hr).2 (by rw [hrc]; rfl) : ownAt W.X.all t i1 0 0 = some (.fence f))

/-- **What a returned wait of the ring has heard**, a relaxed one by observation. -/
theorem heard_free {c s m : Nat} {q : W.E} (hq : (taskP W).wait ⟨false, c, s⟩ m q) {j : Nat} (hj : j < m) {t : Thread k} (hcon : Con t) (hc : ld t.1 = c) :
    ∃ (i : Nat) (a : W.E) (v : Val), i < (W.runs t).length ∧ W.pc t i = (lp t).A ∧ cnt (W.st t) (lp t).A i = 2 * j + s ∧ W.H.ev a = .own t (t, i) 0 (.acc ⟨mb k c (229744 + 8 * s), .rmw (.strong (.relaxed, .relaxed) .cluster) (.mb 1 0) (some .ret) v⟩) ∧ W.H.Before a q ∧ W.H.Obs a q := by
  obtain ⟨a, ha, hb, hsync⟩ := ((W.rules.good W.ha q).wait hq).reached j hj (seat t) (seat_lt W hcon)
  obtain ⟨hs, t', i, i0, hpa, hi, hcon', hc', h2, h1, h3, rfl, hh⟩ := arr_free.1 ha
  obtain rfl := seat_inj W hcon hcon' (hc.trans hc'.symm) h3
  obtain ⟨-, u, iu, n, v, -, huc, -, -, -, hqe⟩ := wait_free.1 hq
  rcases hh.upd with ⟨-, sm, w', v', h6, -⟩ | ⟨v', h6⟩
  · obtain ⟨n', u', g1, g2, g3⟩ := cons_arr hi h2 hpa (List.getElem?_eq_getElem hi) (valid_of_ev h6 (by simp) (List.getElem?_eq_getElem hi))
    obtain ⟨i', n1, rc, k1, k2, k3⟩ := own_pos h6
    cases k1
    rw [List.getElem?_eq_getElem hi] at k2
    rw [← Option.some.inj k2, g3] at k3
    have h6' : W.H.ev a = .own t (t, i) 0 (.acc ⟨mb k c (229744 + 8 * s), .rmw (.strong (.relaxed, .relaxed) .cluster) (.mb 1 0) (some .ret) v'⟩) := by
      match n1, k3 with
      | 0, k3 => rw [h6]; simp at k3; obtain ⟨-, rfl, rfl, rfl⟩ := k3; rfl
      | n1 + 1, k3 => simp at k3
    have hldu : ld u.1 = ld t.1 := by rw [huc, ← hc]; unfold ld; omega
    refine ⟨i, a, v', hi, h2, h1, h6', hb, (hsync (.of_acc h6' hqe (.inr ⟨?_, ?_⟩))).1⟩
    · simp [ScopeIncludes, scope?, acc?, h6', Op.scope?, clu_own h6', clu_own hqe, hldu]
    · simp [ScopeIncludes, scope?, acc?, hqe, Op.scope?, clu_own h6', clu_own hqe, hldu]
  · obtain ⟨j', y', h7⟩ := hh.root; rw [h6] at h7; cases h7
end World
end Lachesis.MegaMoeEightGpus

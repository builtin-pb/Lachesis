import Kernels.MegaMoeEightGpus.Reach
import Kernels.MegaMoeEightGpus.Free
import Kernels.MegaMoeEightGpus.Init
import Kernels.MegaMoeEightGpus.Waits

/-! # The ring of tasks: its words, who arrives and who waits -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The lines that write a word of the ring of tasks. -/
def ringW : List Nat := [268, 271, 273, 275] ++ [1293, 1646, 2114, 2504, 3464] ++ fillsA ++ fillsS
theorem ringW_ok : (ctl.all fun p => ringW.any (Nat.beq p) || Nat.blt p 24 || [4911, 5685, 6495, 6500].any (Nat.beq p) || (taps (line p).2).all fun x => !x.wr || awayFrom 229728 229760 p x) = true := by decide +kernel
theorem ring_far : ((List.range len).all fun p => match line p with
    | (_, .commit a _) => Nat.ble 24 p && Nat.blt p 6503 && (rd (bankAt p) a).any fun t => tryAt p t fun _ _ _ _ v => Nat.blt v (2 ^ 25) && outside 229728 229760 8 v
    | (_, .cpBulk _ _ _ _ _ (some q) _ _) => Nat.ble 24 p && Nat.blt p 6503 && awayFrom 229728 229760 p ⟨q, 8, false, true⟩
    | _ => true) = true := by decide +kernel

/-- The lines behind a turn's stores, up to its end. -/
def tails : List (Nat × Nat) := [(1204, 1211), (2708, 2715), (3110, 3118), (3208, 3215), (3232, 3249), (6486, 6487)]
theorem onceA : onceIn schedTurns fillsA ([(1193, 1204), (2697, 2708), (3103, 3110), (3197, 3208), (3224, 3232)] ++ tails) = true := by decide +kernel
theorem onceS0 : onceIn schedTurns [1199, 2703, 3107, 3203, 3229] ([(1200, 1204), (2704, 2708), (3108, 3110), (3204, 3208), (3230, 3232)] ++ tails) = true := by decide +kernel
theorem onceS1 : onceIn schedTurns [1203, 2707, 3109, 3207, 3231] tails = true := by decide +kernel

namespace World
/-- The block's word at `o` of the ring is written by its lines only. -/
theorem ring_write {e : W.E} {c o : Nat} (hl : W.H.In e (sm k c o)) (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) (h1 : 229728 ≤ o) (h2 : o < 229760) :
    ∃ (t : Thread k) (i : Nat) (rc : Rec), (W.runs t)[i]? = some rc ∧ Valid (env k t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧ (∃ e0 j y, W.H.ev e0 = .own t (t, i) j y ∧ (e0 = e ∨ W.H.issueOf e = some e0)) ∧ ld c = ld t.1 ∧ W.pc t i ∈ ringW ∧ (24 ≤ W.pc t i ∧ W.pc t i < 6503) ∧ i < (W.runs t).length := by
  have ho : o < smBytes := by unfold smBytes; omega
  obtain ⟨t, i, rc, hr, hv, hp, hroot, hld, h⟩ := World.control hl hi hw (by omega) h2
  have hil : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have far := List.all_eq_true.1 ring_far _ (List.mem_range.2 N.lt)
  refine ⟨t, i, rc, hr, hv, hp, hroot, hld, ?_⟩
  rcases h with ⟨h3, x, hx, hxw, v, j, hval, hj, he, -⟩ | ⟨a, m, v, v', p, j, hln, hval, hj, hm, he⟩ | ⟨dw, sw, dst, src, sz, q, v, j, hln, hval, hj, he⟩
  · obtain ⟨p, hp', h4⟩ := List.any_eq_true.1 h3
    rw [Nat.beq_eq] at h4
    have h5 := List.all_eq_true.1 ringW_ok _ hp'
    rw [← h4] at h5 hp'
    have h24 : 24 ≤ W.pc t i ∧ W.pc t i < 6503 := (by decide : ∀ p ∈ ctl, 24 ≤ p ∧ p < 6503) _ hp'
    simp only [Bool.or_eq_true, blt_dec, decide_eq_true_eq] at h5
    rcases h5 with ((h5 | h5) | h5) | h5
    · obtain ⟨q, h6, h7⟩ := List.any_eq_true.1 h5
      rw [Nat.beq_eq] at h7
      exact ⟨h7 ▸ h6, h24, hil⟩
    · omega
    · exfalso
      obtain ⟨p', h6, h7⟩ := List.any_eq_true.1 h5
      rw [Nat.beq_eq] at h7
      have key : ∀ a b y sm n tx, (p', a, b, y) ∈ freeL → (line p').2 = .arrive sm .cluster n (.disp y 32 0) (.imm 1) tx → False := fun a b y sm' n tx h8 h9 => by
        have h10 := free_at hil hp h7 h8
        rw [h7, h9] at hx
        obtain rfl := List.mem_singleton.1 hx
        rw [show _ = _ from hval] at h10
        cases h10
        rw [adr_def] at he
        simp only at hj; omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
      rcases h6 with rfl | rfl | rfl | rfl
      · exact key _ _ _ _ _ _ (.tail _ (.head _)) rfl
      · exact key _ _ _ _ _ _ (.tail _ (.tail _ (.tail _ (.head _)))) rfl
      · exact key _ _ _ _ _ _ (.head _) rfl
      · exact key _ _ _ _ _ _ (.tail _ (.tail _ (.head _))) rfl
    · exfalso
      have h6 := List.all_eq_true.1 h5 x hx
      rw [hxw, Bool.not_true, Bool.false_or] at h6
      have h7 := List.all_eq_true.1 (List.all_eq_true.1 taps_small _ (List.mem_range.2 N.lt)) x hx
      rw [ble_dec, decide_eq_true_eq] at h7
      exact outside_no (apart hil hp h24 h6 hval) (by omega) hj he h1 h2 ho
  · exfalso
    rw [show line (W.st t i).pc = _ from hln] at far
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Option.any_eq_true] at far
    obtain ⟨h24, tm, h4, h5⟩ := far
    obtain ⟨σ, h6, -⟩ := tried hil hp h24 h5
    have h7 := rd_ok N.win N.lt32 N.on.2 h4
    rw [hval] at h7
    rw [← Option.some.inj h7, Bool.and_eq_true, decide_eq_true_eq] at h6
    have h8 : p < 2 := by by_contra h; rw [W.set.mapa_none t (by omega)] at hm; cases hm
    rw [W.set.hmap t _ _ h6.1 h8] at hm
    cases hm
    refine outside_no (v := p * 2 ^ 24 + v % 2 ^ 24) ?_ (show 8 ≤ 1024 + 229728 by decide) hj he h1 h2 ho
    have h9 := h6.2
    simp only [outside, Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h9 ⊢
    omega
  · exfalso
    rw [show line (W.st t i).pc = _ from hln] at far
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at far
    exact outside_no (apart hil hp far.1 far.2 hval) (by decide) hj he h1 h2 ho
end World
end Lachesis.MegaMoeEightGpus

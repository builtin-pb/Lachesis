import Kernels.MegaMoeEightGpus.Free
import Kernels.MegaMoeEightGpus.Col0

/-! # Only the allocation writes the word that tells where the columns are

So whoever reads it behind the opening reads 0 (`Trap`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- Of the control words' lines only the epilogue's four that give Tensor Memory back are not seen to be apart from it by their operands alone. -/
theorem ctl_ptr : (ctl.all fun p => [4911, 5685, 6495, 6500].any (Nat.beq p) || (taps (line p).2).all fun x => !x.wr || awayFrom 229760 229764 p x) = true := by decide +kernel
/-- The copies' and the commits' barriers. -/
theorem sig_ptr : ((List.range len).all fun p => match line p with
  | (_, .cpBulk _ _ _ _ _ (some q) _ _) => awayFrom 229760 229764 p ⟨q, 8, true, true⟩
  | (_, .commit a (some _)) => awayFrom 229760 229764 p ⟨a, 8, true, true⟩
  | _ => true) = true := by decide +kernel

theorem map_low (h : Setup k C) {t : Thread k} {v p v' : Nat} (hm : (env k t).mapa v p = some v') : v' % 2 ^ 24 = v % 2 ^ 24 := by
  rw [env_mapa] at hm
  change mapaOf (PTX.vol k.ℓ.cluster) v p = some v' at hm
  unfold mapaOf at hm
  split at hm
  · have := Option.some.inj hm
    rw [← this]
    change (p * 2 ^ 24 + v % 2 ^ 24) % 2 ^ 24 = _
    omega
  · cases hm

namespace World
/-- **Who writes the word that tells where the columns are**: the allocation, 0. -/
theorem ptr_write {e : W.E} {c o : Nat} (hl : W.H.In e (sm k c o)) (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) (h1 : 229760 ≤ o) (h2 : o < 229764) :
    ∃ (t : Thread k) (i j : Nat), W.pc t i = 146 ∧ W.H.ev e = .own t (t, i) j (.acc (colA k t.1 0)) := by
  have ho : o < smBytes := by unfold smBytes; omega
  obtain ⟨t, i, rc, hr, hv, hp, ⟨e0, j0, y0, he0, hroot⟩, hld, h⟩ := reach hl hi hw (by omega) h2
  have hil : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  rcases h with ⟨h3, x, hx, hxw, v, j, hval, hj, he, -⟩ | ⟨a, m, v, v', p, j, hln, h4, h5, h6, h7⟩ | ⟨dw, sw, dst, src, sz, q, v, j, hln, h4, h5, h6⟩ | ⟨hpc, -⟩
  · exfalso
    have h24 := in_text N.lt rfl (.inl ⟨x, hx⟩)
    obtain ⟨p, h4, h5⟩ := List.any_eq_true.1 h3
    rw [Nat.beq_eq] at h5
    have h6 := List.all_eq_true.1 ctl_ptr _ (h5 ▸ h4)
    rw [Bool.or_eq_true] at h6
    rcases h6 with h6 | h6
    · obtain ⟨p', h6, h7⟩ := List.any_eq_true.1 h6
      rw [Nat.beq_eq] at h7
      have key : ∀ a b y sm n tx, (p', a, b, y) ∈ freeL → (line p').2 = .arrive sm .cluster n (.disp y 32 0) (.imm 1) tx → False := fun a b y sm' n tx h8 h9 => by
        have h10 := free_at hil hp h7 h8
        rw [show W.pc t i = p' from h7, h9] at hx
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
    have h6 := List.all_eq_true.1 h6 x hx
    rw [Bool.or_eq_true, Bool.not_eq_true', hxw] at h6
    have h7 := apart hil hp h24 (h6.resolve_left (by simp)) hval
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 taps_small _ (List.mem_range.2 N.lt)) x hx
    rw [ble_dec, decide_eq_true_eq] at h5
    exact outside_no h7 (by omega) hj he h1 h2 ho
  · exfalso
    have h15 := List.all_eq_true.1 sig_ptr _ (List.mem_range.2 N.lt)
    rw [show line (W.st t i).pc = _ from hln] at h15
    have h16 := apart hil hp (in_text N.lt hln (.inr rfl)) h15 h4
    have h17 : v' % 2 ^ 24 = v % 2 ^ 24 := map_low W.set h6
    have h18 : outside 229760 229764 8 v' = true := by unfold outside at h16 ⊢; rw [h17]; exact h16
    exact outside_no h18 (by decide) h5 h7 h1 h2 ho
  · exfalso
    have h13 := List.all_eq_true.1 sig_ptr _ (List.mem_range.2 N.lt)
    rw [show line (W.st t i).pc = _ from hln] at h13
    exact outside_no (apart hil hp (in_text N.lt hln (.inr rfl)) h13 h4) (by decide) h5 h6 h1 h2 ho
  · refine ⟨t, i, j0, hpc, ?_⟩
    rcases hroot with rfl | hroot
    · cases y0 with
      | acc b => rw [he0, col_zero he0 hpc ((in_own he0).1 hl)]
      | _ => simp [Exec.Writes, Exec.acc?, he0] at hw
    · exfalso
      obtain ⟨b, hb⟩ : ∃ b, W.H.ev e = .unit e0 b := by
        unfold Exec.issueOf at hroot; split at hroot
        · rename_i b hb; cases hroot; exact ⟨b, hb⟩
        · cases hroot
      obtain ⟨t2, n2, u2, j2, rc', b0, x, q1, q2, q3, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, he0⟩)
      rw [he0] at q3; cases q3
      obtain rfl := Option.some.inj (hr.symm.trans q1)
      rw [no_unit hr hv (.inl hpc)] at q2; simp at q2
end World
end Lachesis.MegaMoeEightGpus

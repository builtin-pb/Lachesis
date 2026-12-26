import Kernels.MegaMoe.EpiW3

/-! # Who touches the epilogue's bytes: the epilogue, in its tasks, or whoever comes after them -/

namespace Lachesis.MegaMoe.Epi
open Lachesis.MegaMoe Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k}

theorem commit_num {v v' j o p : Nat} {c : Nat} (hv : v / 2 ^ 24 < 2) (hv' : v' = p * 2 ^ 24 + v % 2 ^ 24) (hj : j < 8) (h : v' + j = c % 2 * 2 ^ 24 + 1024 + o) (ho : o < 205940) : v + j = (v / 2 ^ 24) % 2 * 2 ^ 24 + 1024 + o := by omega

/-- **Whatever touches one of these bytes** is done by one of the epilogue's lines, or by one after the block's last barrier but one. -/
theorem touched (TN : Totals W N) {e : W.E} {c o : Nat} (hl : W.H.In e (sm c o)) (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) (ho : Ours o) :
    ∃ (t : Thread k) (i : Nat) (rc : Rec), (W.runs t)[i]? = some rc ∧ Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧ (∃ e0 j y, W.H.ev e0 = .own t (t, i) j y ∧ (e0 = e ∨ W.H.issueOf e = some e0)) ∧ (inUse (W.pc t i) = true ∨ (within lateL (W.pc t i) = true ∧ o < 37888)) := by
  classical
  obtain ⟨t, i, rc, fp, hr, hv, hh, hlo, hp, hroot⟩ := source hl hi (w := decide (W.H.Writes e)) (by simp) hm
  refine ⟨t, i, rc, hr, hv, hp, hroot, ?_⟩
  clear hroot hl hi hm
  generalize decide (W.H.Writes e) = w at hh
  have hil := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have hlen : W.pc t i < len := N.lt
  have hs : smBytes = 205940 := rfl
  obtain ⟨g, i', hln⟩ : ∃ g i', line (W.pc t i) = (g, i') := ⟨_, _, rfl⟩
  have use : ∀ {q : Src Nat} {n v j c' : Nat}, (q, n) ∈ spans (W.pc t i) → (W.st t i).val (env k d t) q = some v → j < n → v + j = adr c' o → inUse (W.pc t i) = true ∨ (within lateL (W.pc t i) = true ∧ o < 37888) := fun h1 h2 h3 h4 => clear_of hil hp h1 h2 h3 h4 ho
  cases hk : special i' with
  | false =>
    obtain ⟨x, hx, -, v, j, hval, hj, he, -, -⟩ := tap_ok W.set N hln hk hh hlo
    exact use (q := x.src) (n := x.n) (List.mem_append_left _ (by rw [hln]; exact List.mem_map.2 ⟨x, hx, rfl⟩)) hval hj he
  | true =>
    have hg : g = none := by
      have h0 := List.all_eq_true.1 special_plain _ (List.mem_range.2 hlen)
      rw [hln] at h0
      simpa [hk] using h0
    subst hg
    have hkk := List.all_eq_true.1 special_kinds _ (List.mem_range.2 hlen)
    rw [hln] at hkk
    simp only [hk, Bool.not_true, Bool.false_or] at hkk
    have hstm := List.all_eq_true.1 uses_stm _ (List.mem_range.2 hlen)
    rw [hln] at hstm
    have hwf := List.all_eq_true.1 wr_forms _ (List.mem_range.2 hlen)
    rw [hln] at hwf
    cases i' with
    | cpBulk dw sw dst src sz mb cm g =>
      cases cm with
      | some _ => cases hwf
      | none =>
      cases g with
      | true => cases hwf
      | false => exact copy_at hr hp hv hln hh hlo ho
    | stmatrix n tr a xs => exact .inl hstm
    | commit a m =>
      cases w with
      | true =>
        obtain ⟨-, q, vm, v, p, j, rfl, h4, h5, h6, h7, v', h8, h9⟩ := sm_special W.set N hv hln hk hh hlo
        obtain ⟨c', o', h10, h11, h12, h13, h14⟩ := W.set.both_inv t h9
        obtain ⟨rfl, rfl⟩ := sm_inj h14
        have hp2 : p < 2 := by by_contra h; rw [W.set.mapa_none t (by omega)] at h8; cases h8
        change mapaOf (PTX.vol k.cluster) v p = some v' at h8
        rw [W.set.vol] at h8
        unfold mapaOf at h8
        split at h8
        swap
        · cases h8
        rename_i hva
        refine use (n := 8) (c' := v / 2 ^ 24) (List.mem_append_right _ (by rw [hln]; exact .head _)) h5 h7 ?_
        rw [adr_def] at h13 ⊢
        exact commit_num hva.1 (Option.some.inj h8).symm h7 h13 (by omega)
      | false =>
        exfalso
        obtain ⟨m, rfl⟩ : ∃ m', m = some m' := by cases m with | none => cases hwf | some m => exact ⟨m, rfl⟩
        obtain ⟨v, vm, us, -, -, h1, h2⟩ := N.rec_commit hln hv
        rcases hh with ⟨st, h3, b, h4, -, -⟩ | ⟨un, h3, b, h4, -, h5⟩
        · rw [h2] at h3; rw [List.mem_singleton.1 h3] at h4
          obtain ⟨_, -, h5⟩ := List.mem_map.1 h4; cases h5
        · obtain ⟨⟨⟨dw, ad⟩, u⟩, -, h6⟩ := mapM_mem h1 _ h3
          replace h6 := bind_iff.1 h6; obtain ⟨a1, -, h6⟩ := h6
          replace h6 := bind_iff.1 h6; obtain ⟨l1, -, h6⟩ := h6
          cases h6
          rw [List.mem_singleton.1 h4] at h5
          have := h5.1 rfl; cases this
    | alloc a n =>
      cases w with
      | true =>
        obtain ⟨-, v, j, h4, h5, h6⟩ := sm_special W.set N hv hln hk hh hlo
        obtain ⟨o', h7, h8, h9⟩ := W.set.own_inv t h6
        obtain ⟨rfl, rfl⟩ := sm_inj h9
        exact use (n := 4) (List.mem_append_right _ (by rw [hln]; exact .head _)) h4 h5 h8
      | false =>
        rcases hh with ⟨st, h3, b, h4, rfl, h5⟩ | ⟨un, h3, -⟩
        · rcases own_reads W.set N hv hln h3 h4 (by simpa using h5) hlo with ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨a', n', v, j, h, h6, h7, h8⟩
          · cases h
          · cases h
          · cases h
            obtain ⟨o', h9, h10, h11⟩ := W.set.own_inv t h8
            obtain ⟨rfl, rfl⟩ := sm_inj h11
            exact use (n := 4) (List.mem_append_right _ (by rw [hln]; exact .head _)) h6 h7 h10
        · exfalso
          obtain ⟨told, pick, h⟩ := N.step_of hln hv
          simp only [Instr.step] at h
          replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
          replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
          replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
          replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
          replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
          replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
          obtain ⟨rs, -, h⟩ := tcStep_iff h
          rw [meet_unit h] at h3; cases h3
    | mma kd a o1 x aT b1 i1 ms sc en =>
      exfalso
      cases w with
      | true => exact (sm_special W.set N hv hln hk hh hlo).2
      | false =>
        rcases hh with ⟨st, h3, b, h4, rfl, h5⟩ | ⟨un, h3, b, h4, rfl, h5⟩
        · rcases own_reads W.set N hv hln h3 h4 (by simpa using h5) hlo with ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h, -⟩ <;> cases h
        · exact unit_mid TN hr hp hv hln rfl h3 h4 (by simpa using h5) hlo ho
    | tcCp sh a o1 q =>
      exfalso
      cases w with
      | true => exact (sm_special W.set N hv hln hk hh hlo).2
      | false =>
        rcases hh with ⟨st, h3, b, h4, rfl, h5⟩ | ⟨un, h3, b, h4, rfl, h5⟩
        · rcases own_reads W.set N hv hln h3 h4 (by simpa using h5) hlo with ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h, -⟩ <;> cases h
        · exact unit_mid TN hr hp hv hln rfl h3 h4 (by simpa using h5) hlo ho
    | tcLd sh pk ds a o1 hh0 =>
      exfalso
      cases w with
      | true => exact (sm_special W.set N hv hln hk hh hlo).2
      | false =>
        rcases hh with ⟨st, h3, b, h4, rfl, h5⟩ | ⟨un, h3, b, h4, rfl, h5⟩
        · rcases own_reads W.set N hv hln h3 h4 (by simpa using h5) hlo with ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h, -⟩ <;> cases h
        · cases pk with
          | true => cases hwf
          | false =>
          obtain ⟨v, ls, u, r1, -, h6, rfl, -⟩ := N.rec_tcLd hln hv
          rw [List.mem_singleton.1 h3] at h4
          obtain ⟨⟨l, j⟩, h7, rfl⟩ := List.mem_map.1 h4
          have h8 : sm c o = l := List.mem_singleton.1 hlo
          have h9 := List.fst_mem_of_mem_zipIdx h7
          rw [← h8] at h9
          unfold Env.tcCells at h6
          obtain ⟨b, -, h10⟩ := mapM_mem h6 _ h9
          dsimp only at h10
          split at h10
          · exact tmem_ns h10 _ _ rfl
          · cases h10
    | dealloc a n =>
      exfalso
      cases w with
      | true => exact (sm_special W.set N hv hln hk hh hlo).2
      | false =>
        rcases hh with ⟨st, h3, b, h4, rfl, h5⟩ | ⟨un, h3, -⟩
        · rcases own_reads W.set N hv hln h3 h4 (by simpa using h5) hlo with ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h, -⟩ <;> cases h
        · obtain ⟨told, pick, h⟩ := N.step_of hln hv
          simp only [Instr.step] at h
          replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
          replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
          replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
          replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
          obtain ⟨rs, -, h⟩ := tcStep_iff h
          rw [meet_unit h] at h3; cases h3
    | prefetchMap a =>
      exfalso
      obtain ⟨told, pick, h1⟩ := N.step_of hln hv
      simp only [Instr.step] at h1
      replace h1 := bind_iff.1 h1; obtain ⟨_, -, h1⟩ := h1
      replace h1 := bind_iff.1 h1; obtain ⟨_, -, h1⟩ := h1
      have h1 := (Prod.mk.inj (Option.some.inj h1)).1
      rw [← h1] at hh
      rcases hh with ⟨_, h, -⟩ | ⟨_, h, -⟩ <;> cases h
    | _ => cases hkk
end Lachesis.MegaMoe.Epi
#print axioms Lachesis.MegaMoe.Epi.touched

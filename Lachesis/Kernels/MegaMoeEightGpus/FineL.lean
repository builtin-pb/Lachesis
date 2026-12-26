import Kernels.MegaMoeEightGpus.UnitV
import Kernels.MegaMoeEightGpus.FineA
import Kernels.MegaMoeEightGpus.Plain
import Kernels.MegaMoeEightGpus.Polls
import Kernels.MegaMoeEightGpus.SValid
import Kernels.MegaMoeEightGpus.TileV
import Kernels.MegaMoeEightGpus.Store
import Kernels.MegaMoeEightGpus.Commit
import Kernels.MegaMoeEightGpus.Quiet
import Kernels.MegaMoeEightGpus.Bytes

/-! # Each line that meets nobody has its step -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- The other kinds of lines. -/
def restK : Instr Nat → Bool
  | .ld _ (.sp .param) .. | .cpBulk .. | .commit .. | .tcCp .. | .mma .. | .trap | .spin .. => true
  | _ => false
theorem kinds_all : ((List.range len).all fun p => (line p).2.mask.isSome || plainK (line p).2 || gK (line p).2 || !(taps (line p).2).isEmpty || restK (line p).2) = true := by decide +kernel
theorem last_plain : plainK (line 6503).2 = true ∧ plainK (line 6504).2 = true := by decide +kernel
/-- A copy goes into the pair's shared memory, or out of the block's own. -/
theorem bulk_forms : ((List.range len).all fun p => match (line p).2 with
  | .cpBulk dw sw _ _ sz _ cm g => cm.isNone && !g && (match sz with | .im2col .. => false | .tile _ => decide (dw = .cluster) && decide (sw = .sp .global) || decide (dw = .sp .global) && decide (sw = .sp .shared) | _ => true)
  | _ => true) = true := by decide +kernel
theorem spins_global : ((List.range len).all fun p => match (line p).2 with | .spin _ sp .. => decide (sp = .sp .global) | _ => true) = true := by decide +kernel
theorem trap_at : ((List.range len).all fun p => match (line p).2 with | .trap => Nat.beq p 3256 | _ => true) = true := by decide +kernel
theorem byHand_all : ∀ p ∈ byHand, p = 623 ∨ p = 821 ∨ p ∈ rowLs.map (·.1) ∨ p ∈ outLs ∨ ∃ q ∈ clears, q.1 = p := by decide

/-- **Every address in the device's buffer is where it should be.** -/
theorem gaddr_all {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (T : Told' W t i) (hl : W.pc t i < 6503) (ho : W.pc t i ∉ outLs) : ∀ x ∈ gtaps (line (W.pc t i)).2, ∃ v, (W.st t i).val (env k t) x.1 = some v ∧ InBuf k C v x.2 := by
  intro x hx
  obtain ⟨-, -, h128⟩ := buf_room W W.set.gpu
  have own : ∀ {o n : Nat}, o + n ≤ At.size → o % n = 0 → n = 4 ∨ n = 8 → InBuf k C (C.buffer k.r k.r + o) n := fun {o n} h1 h2 h3 =>
    ⟨k.r, W.set.gpu, by omega, by omega, by rcases h3 with rfl | rfl <;> omega, by omega⟩
  have hsz : At.size = 3699186432 := rfl
  cases hb : byHand.any (Nat.beq (W.pc t i)) with
  | false => exact gaddr hi hp T.owed hl hb hx
  | true =>
    obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 hb
    rw [Nat.beq_eq] at h2
    rw [← h2] at h1
    rcases byHand_all _ h1 with h | h | h | h | ⟨⟨p', v, c, o, two⟩, h3, h4⟩
    · have hr := T.rank (.inl h)
      have hw := T.row h
      obtain ⟨e, he, hv⟩ := pull_in hi hp T.owed h hr hw hx
      refine ⟨_, hv, ?_⟩
      rw [e]; unfold At.slot
      exact own (by omega) (by omega) (.inl rfl)
    · obtain ⟨e, b, h3, hv⟩ := slices_at hi hp h hx
      refine ⟨_, hv, ?_⟩
      rw [e, Nat.add_assoc]; exact own (by omega) (by omega) (.inl rfl)
    · obtain ⟨n, e, he, q, hq, s, hs, hv⟩ := World.rows_at hi hp h hx
      refine ⟨_, hv, ?_⟩
      rw [n]; unfold At.slot
      exact own (by omega) (by omega) (.inl rfl)
    · exact absurd h ho
    · have hc : (W.pc t i, v, c, o, two) ∈ clears := h4 ▸ h3
      obtain ⟨e, hv⟩ := clears_at hi hp hc hx
      refine ⟨_, hv, ?_⟩
      have ho : o ≤ 16814848 ∧ o % 8 = 0 := (by decide : ∀ q ∈ clears, q.2.2.2.1 ≤ 16814848 ∧ q.2.2.2.1 % 8 = 0) _ hc
      have hm : W.ρ t i v % 2 ^ 32 % 640 < 640 := Nat.mod_lt _ (by decide)
      rw [e, Nat.add_assoc]
      cases two
      · simp only [Bool.false_eq_true, ite_false]; exact own (by omega) (by omega) (.inl rfl)
      · simp only [ite_true]; exact own (by omega) (by omega) (.inr rfl)

/-- **A line that meets nobody has its step.** -/
theorem line_valid {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (T : Told' W t i) (hm : (line (W.pc t i)).2.mask.isSome = false) : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hk := List.all_eq_true.1 kinds_all _ (List.mem_range.2 N.lt)
  simp only [Bool.or_eq_true] at hk
  change ((((line (W.pc t i)).2.mask.isSome = true ∨ plainK (line (W.pc t i)).2 = true) ∨ gK (line (W.pc t i)).2 = true) ∨ (!(taps (line (W.pc t i)).2).isEmpty) = true) ∨ restK (line (W.pc t i)).2 = true at hk
  by_cases hlt : W.pc t i < 6503
  swap
  · have : W.pc t i < 6505 := N.lt
    refine plain_valid hi hp ?_
    rcases (by omega : W.pc t i = 6503 ∨ W.pc t i = 6504) with h | h
    · rw [h]; exact last_plain.1
    · rw [h]; exact last_plain.2
  rcases hk with (((h | h) | h) | h) | h
  · rw [hm] at h; cases h
  · exact plain_valid hi hp h
  · by_cases ho : W.pc t i ∈ outLs
    · obtain ⟨g, i1, hl⟩ : ∃ g i1, line (W.st t i).pc = (g, i1) := ⟨_, _, rfl⟩
      have hs := List.all_eq_true.1 (by decide +kernel : (outLs.all fun p => (line p).1.isNone && match (line p).2 with | .st _ (.sp .global) .. => true | _ => false) = true) _ ho
      rw [show line (W.pc t i) = _ from hl, Bool.and_eq_true] at hs
      obtain rfl := Option.isNone_iff_eq_none.1 hs.1
      have hs := hs.2
      cases i1 with
      | st sm sp w a xs =>
        cases sp with
        | sp z =>
          cases z <;> first | (exfalso; cases hs; done) | skip
          obtain ⟨v, m, h1, h2, h3, h4⟩ := outs_in hi hp ho (x := (a, w * xs.length)) (by rw [show line (W.pc t i) = _ from hl]; exact List.mem_singleton_self _)
          obtain ⟨ls, h6⟩ := outs_elems W (t := t) h3 h4 h2
          obtain ⟨vs, h7⟩ := Option.isSome_iff_exists.1 (Front.mapM_isSome (l := xs) (f := (W.st t i).val (env k t)) fun b hb => by obtain ⟨tm, -, hv⟩ := N.reads hl b (List.mem_append_right _ (List.mem_cons_of_mem _ hb)); rw [hv]; rfl)
          obtain ⟨q, hq⟩ : ∃ q, (Instr.st sm (.sp .global) w a xs).step (env k t) (W.st t i) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := ⟨_, bind_eq h1 (bind_eq h6 (bind_eq h7 rfl))⟩
          exact N.takes (N.valid_of hl hq)
        | _ => cases hs
      | _ => cases hs
    · exact g_valid hi h (gaddr_all hi hp T hlt ho)
  · exact s_valid hi hp hlt (by simpa using h) fun x hx => saddr_all hi hp T.owed hlt hx
  · obtain ⟨g, i1, hl⟩ : ∃ g i1, line (W.pc t i) = (g, i1) := ⟨_, _, rfl⟩
    have h : restK i1 = true := by rw [hl] at h; exact h
    cases i1 with
    | ld sm sp w ds a =>
      cases sp with
      | sp z => cases z <;> first | (exfalso; cases h; done) | exact param_valid hi hp hl
      | _ => cases h
    | cpBulk dw sw dst src sz mb cm gg =>
      have hf := List.all_eq_true.1 bulk_forms _ (List.mem_range.2 N.lt)
      rw [show line (W.st t i).pc = _ from hl] at hf
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at hf
      obtain ⟨⟨rfl, rfl⟩, hz⟩ := hf
      cases sz with
      | bytes n => exact bytes_valid hi hp T.owed hl
      | tile bs =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hz
        rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact tile_valid hi hp T.named hl
        · exact (store_valid hi hp T.owed hl).1
      | im2col => cases hz
    | commit a m => exact commit_valid hi hp T.owed hl
    | tcCp sh a o b => exact cp_valid hi hp hl
    | mma k o a aT b i' ms sc en => exact mma_valid hi hp T.height hl
    | trap =>
      exfalso
      have h1 := List.all_eq_true.1 trap_at _ (List.mem_range.2 N.lt)
      rw [show line (W.st t i).pc = _ from hl] at h1
      exact T.col0 (Nat.beq_eq.symm ▸ h1 : W.pc t i = 3256)
    | spin sm sp w u a body x pos =>
      have hs := List.all_eq_true.1 spins_global _ (List.mem_range.2 N.lt)
      rw [show line (W.st t i).pc = _ from hl] at hs
      obtain rfl := of_decide_eq_true hs
      have ho : W.pc t i ∉ outLs := fun ho => by
        have hs := List.all_eq_true.1 (by decide +kernel : (outLs.all fun p => match (line p).2 with | .st .. => true | _ => false) = true) _ ho
        rw [hl] at hs; cases hs
      exact poll_valid hi hp hlt hl (gaddr_all hi hp T hlt ho (a, w) (by rw [hl]; exact List.mem_singleton_self _))
    | _ => cases h

/-- The address of a tile's map names one. -/
theorem tile_map {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (T : Told' W t i) {g : Guard Nat} {dw sw : Win} {dst src : Src Nat} {bs : List (List (Src Nat))} {mb cm : Option (Src Nat)} {gg : Bool} (hl : line (W.pc t i) = (g, .cpBulk dw sw dst src (.tile bs) mb cm gg)) :
    ((env k t).tmap ((W.st t i).num (env k t) (if sw = .sp .global then src else dst))).isSome := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hf := List.all_eq_true.1 bulk_forms _ (List.mem_range.2 N.lt)
  rw [show line (W.st t i).pc = _ from hl] at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
  rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  swap
  · rw [ite_eq_right (by simp)]; exact (store_valid hi hp T.owed hl).2
  have h := List.all_eq_true.1 tiles_ok _ (List.mem_range.2 N.lt)
  change tileOk (W.pc t i) = true at h
  unfold tileOk at h
  rw [hl] at h
  split at h
  rotate_left
  · cases h
  · rename_i hne; exact absurd rfl (hne _ _ _ _ _ _ _)
  rename_i c cs mb heq
  cases heq
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h
  obtain ⟨⟨-, hlt⟩, h⟩ := h
  split at h
  swap
  · cases h
  rename_i v L n R hk
  unfold tileK at hk
  split at hk
  swap
  · cases hk
  rename_i v' hmv
  obtain ⟨x, hkv, hx⟩ := Option.map_eq_some_iff.1 hk
  cases hx
  have hnum := tile_num hi T.named (by rw [blt_dec, decide_eq_true_eq] at hlt; exact hlt) h hkv
  obtain ⟨m, hm, -, -, hsmall⟩ := kind_map (k := k) (C := C) (tileC_kind h) hkv hnum
  obtain ⟨ts, s1, s2⟩ := Option.bind_eq_some_iff.1 (show (rd (bankAt (W.pc t i)) src).bind mapT = some v from hmv)
  rw [ite_eq_left rfl, TState.num_of_val (rd_ok N.win N.lt32 N.on.2 s1), (mapT_ok s2 (W.ρ t i)).2 hsmall.1, Setup.tmap (t := t) W.set hm]; rfl

end World
end Lachesis.MegaMoeEightGpus

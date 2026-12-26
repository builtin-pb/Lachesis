import Kernels.MegaMoe.OwnTail
import Kernels.MegaMoe.OwnOld
import Kernels.MegaMoe.OwnGapT
import Kernels.MegaMoe.ToldO
import Kernels.MegaMoe.EpiO8
import Kernels.MegaMoe.LoadM

/-! # The first use of a block's first 65,536 bytes, put together

The sixteen counters, the warps' places for rows, the epilogue's rows and scales, and the loaders' stages of tokens. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}
namespace World

theorem old_new {e : W.E} (h : Old W e) : ¬W.H.IsInit e := let ⟨_, _, h, _⟩ := h; Epi.of_not_init h
/-- Whose an event is. -/
theorem of_any {e : W.E} (h : ¬W.H.IsInit e) : ∃ t i, W.Of e t i := by
  cases he : W.H.ev e with
  | init l v => exact absurd ⟨_, _, he⟩ h
  | own t r j y => obtain ⟨i, n, rc, rfl, -⟩ := own_pos he; exact ⟨t, i, e, j, y, he, .inl rfl⟩
  | unit i0 b => obtain ⟨t, n, u, j, rc, b0, x, -, -, h4, -⟩ := unit_pos he; exact ⟨t, n, i0, _, _, h4, .inr (by simp [Exec.issueOf, he])⟩

/-- **Nobody uses bytes 64 to 1,023 before the last copy.** -/
theorem gap_old (TN : Totals W N) {e : W.E} {c o : Nat} (h : Old W e) (hm : W.H.IsMemOp e) (hl : W.H.In e (sm c o)) (h1 : 64 ≤ o) (h2 : o < 1024) : False := by
  rcases shut TN gapL le_rfl (by decide) hl (old_new h) hm h1 h2 with ⟨t, i, hil, hp, hpc, e0, j, y, he0, hroot⟩ | ⟨i0, b, hev, hbw⟩
  · obtain ⟨t', i', hof, h0⟩ := h
    obtain ⟨rfl, rfl⟩ : t' = t ∧ i' = i := by
      rcases hroot with rfl | hroot
      · obtain ⟨i0, j', y', h3, h4 | h4⟩ := hof
        · rw [← h4, he0] at h3; cases h3; exact ⟨rfl, rfl⟩
        · simp [Exec.issueOf, he0] at h4
      · obtain ⟨b, hb⟩ := issue_unit hroot
        exact of_unit hb he0 hof
    have := (W.way t').dom c5430 hil.le (by have := (by decide : ∀ p ∈ lastUse, within [(5431, 5873)] p = true) _ hpc; exact this) ((W.way t').pc_lt hil)
    omega
  · have hsm := hl
    unfold Exec.In Exec.fp at hsm; rw [hev] at hsm
    obtain ⟨t, i, y, g1, g2, g3, g4, g5 | g5⟩ := feeds TN hev hbw hsm
    · obtain ⟨δ, hx⟩ : ∃ δ, (W.pc t i, δ) ∈ pullOut := by
        simp only [rowOuts, List.mem_cons, List.not_mem_nil, or_false] at g5
        rcases g5 with h | h | h <;> rw [h]
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨2048, by decide⟩
      obtain ⟨-, -, -, ls, ld, r, w', u0, vd, k1, k2, k3, -, k5, -, k7⟩ := out_events TN hx g1
      rcases k5 hev with rfl | rfl
      · rw [hev] at k1; cases k1
        obtain ⟨o', h4, h5, h6⟩ := k3 _ hsm
        obtain ⟨-, rfl⟩ := sm_inj h4
        unfold rowAt at h5; omega
      · rw [k2] at hev; cases hev; cases hbw
    · omega

/-- **The first use of these bytes is safe.** -/
theorem all_old (hx : (k.prog d).Executes W.runs W.H) (TN : Totals W N) (c o : Nat) (ho : o < 65536) : SafeOld W c o := by
  by_cases h1 : o < 64
  · exact safe_old_counts W c o h1
  by_cases h2 : o < 1024
  · have no : ∀ {e : W.E}, Old W e → W.H.IsMemOp e → W.H.In e (sm c o) → False := fun h hm hl => gap_old TN h hm hl (by omega) h2
    exact ⟨fun h hm hl => (no h hm hl).elim, fun h _ _ hw _ hl _ _ => (no h (.inr hw) hl).elim, fun h hr hl => (no h (.inl hr) hl).elim, fun _ _ h hr => (no h hr.1 hr.2.1).elim, fun h hm hl _ _ _ _ _ => (no h hm hl).elim⟩
  by_cases h3 : o < 17408
  · exact row_old TN c o (by omega) h3
  by_cases h4 : o < 37888
  · exact Epi.safe_old TN (by omega) h4
  · exact safe_old_tokens hx (by omega) ho

/-- **Such a use is in the generic proxy, or any proxy fence for shared memory of its block is a fence of it.** -/
theorem old_fenced (TN : Totals W N) {e f : W.E} {c o : Nat} {t' : Thread k} {r' : Thread k × Nat} {j' : Nat} (h : Old W e) (hm : W.H.IsMemOp e) (hl : W.H.In e (sm c o)) (ho : o < 65536) (hf : W.H.ev f = .own t' r' j' (.fence (.proxy (.sp .shared)))) (hc : t'.1.val = c) :
    W.H.proxy e = .generic ∨ W.H.ProxyFence f f e := by
  have hfc : W.H.ctaOf f = c := (cta_own hf).trans hc
  have mem : ∀ {i0 : W.E} {b : Access Loc W.E .unit}, W.H.ev e = .unit i0 b → W.H.proxy e = .async ∧ W.H.ctaOf e = c → (∀ l ∈ b.fp, ∃ o', l = sm c o') → W.H.ProxyFence f f e := fun hev hp hs =>
    ProxyFence.shared hf hp.1 (hp.2.trans hfc.symm) fun l hl => by
      obtain ⟨o', rfl⟩ := hs l (by unfold Exec.In Exec.fp at hl; rw [hev] at hl; exact hl)
      exact ⟨(home_sm W c o').2.1, by rw [hfc]; exact (home_sm W c o').1⟩
  by_cases h1 : o < 64
  · obtain ⟨t, i, U, -⟩ := old_use W h hm hl h1
    exact .inl U.facts.2.2.1
  by_cases h2 : o < 1024
  · exact (gap_old TN h hm hl (by omega) h2).elim
  by_cases h3 : o < 17408
  · obtain ⟨wr, e0, t, i, δ, b, U⟩ := row_use TN h hm hl (by omega) h3
    exact .inr (mem U.mem.ev ⟨U.mem.proxy, U.mem.cta⟩ U.mem.fp)
  by_cases h4 : o < 37888
  · obtain ⟨t', i', h5, h6⟩ := id h
    obtain ⟨t, i, p, kd, r, a, U⟩ := Epi.use_of TN hl (old_new h) hm (.inl ⟨by omega, h4⟩) (.inl fun t i h7 => by obtain ⟨rfl, rfl⟩ := Epi.of_one h5 h7; exact h6)
    by_cases h8 : kd < 7
    · obtain ⟨_, _, -, -, g⟩ := U.ordinary h8; exact .inl g
    · obtain rfl := U.kind7 h8
      obtain ⟨jf, f0, -, -, -, hf0, -, g⟩ := U.fenced
      have hc0 : W.H.ctaOf f0 = W.H.ctaOf f := (cta_own hf0).trans (U.cta.trans hfc.symm)
      right
      unfold ProxyFence at g ⊢
      rw [hf0] at g; rw [hf, ← hc0]
      exact ⟨g.1, rfl, g.2.2⟩
  · have U := stage_use TN hl (old_new h) hm (by omega) (by omega) fun _ => h
    obtain ⟨j', -, ⟨_, _, _, _, _, -, -, F⟩ | ⟨_, _, _, _, _, _, _, -, -, -, T⟩⟩ := U
    · exact .inr (mem F.ev (fill_px F hl) F.fp)
    · exact .inr (mem T.ev (take_px T hl) T.fp)

/-- What stands in a block's array before the launch is no barrier's. -/
theorem init_sm {w : W.E} {c o : Nat} (hi : W.H.IsInit w) (hl : W.H.In w (sm c o)) : (W.H.wv w).obj = false := by
  obtain ⟨l, v, hw⟩ := hi
  obtain rfl : l = sm c o := by simpa [Exec.In, Exec.fp, hw, eq_comm] using hl
  simp only [Exec.wv, hw, W.he.initial_value hw, Exec.acc?]
  exact KLaunch.init_byte_obj k d (l := sm c o) (p := some (c, none)) (by rw [sm_def]; simp [Loc.ByteAt])

/-- **What is written there is a number**, by the last copy as before it. -/
theorem low_num (TN : Totals W N) (R : SafeBuf W 300532992 371311872) : ∀ e : W.E, ¬W.H.IsInit e → W.H.Writes e → (∃ c o, o < 65536 ∧ W.H.In e (sm c o)) → ∃ n, W.H.wv e = .num n := by
  intro e
  refine Ring.before_induction (G := W.H) W.ha W.he.finite_noninitial (P := fun e => ¬W.H.IsInit e → W.H.Writes e → (∃ c o, o < 65536 ∧ W.H.In e (sm c o)) → ∃ n, W.H.wv e = .num n) (fun e ih hi hw ⟨c, o, ho, hl⟩ => ?_) e
  by_cases h1 : 1024 ≤ o
  · exact bytes_num TN e hi hw ⟨_, hl, .inr ⟨c, o, h1, by omega, rfl⟩⟩
  obtain ⟨t, i, hof⟩ := of_any hi
  by_cases h0 : cnt (W.st t) 5430 i = 0
  swap
  · obtain ⟨wr, U⟩ := late_use TN R hof h0 hi (.inr hw) hl ho
    obtain rfl := U.writes.1.1 hw
    have h := U.how
    simp only [ite_true] at h
    obtain ⟨-, e0, b, -, M, r, hb, n, hn⟩ := h
    have hev := M.ev
    rcases b with ⟨fp, op⟩
    subst hb
    exact ⟨n, by simp only [Exec.wv, hev, Exec.acc?]; exact hn⟩
  have hold : Old W e := ⟨t, i, hof, h0⟩
  by_cases h2 : 64 ≤ o
  · exact (gap_old TN hold (.inr hw) hl h2 (by omega)).elim
  obtain ⟨t, i, U, -, -⟩ := old_use W hold (.inr hw) hl (by omega)
  refine ((safe_old_counts W c o (by omega)).data hold (.inr hw) hl).2.2 hw fun hr => (W.ha.wf.rv_wf e hr).number fun w l hrf => ?_
  obtain ⟨hw', -, hl1, hl2⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨⟨op, he⟩, -⟩ := U.facts
  have hl2 : l ∈ cword c (o / 4) := by simpa only [Exec.In, Exec.fp, he, Ev.fp] using hl2
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl2
  rw [List.mem_range] at hj
  by_cases hiw : W.H.IsInit w
  · exact init_sm hiw hl1
  · obtain ⟨n, hn⟩ := ih w (.single (.inr (.inr ⟨_, hrf⟩))) hiw hiw hw' ⟨c, _, by omega, hl1⟩
    rw [hn]; rfl
end World
end Lachesis.MegaMoe

import Kernels.MegaMoe.PoolH
import Kernels.MegaMoe.LoadN

/-! # The pool of rows, their scales, weights and origins are safe

Every byte there is written once, for a place that one row has (`put_one`); its writer is done with it when the row's lane adds the row to its block's count (`put_heard`); and whoever reads a byte of that block has heard the add (`take_heard`). Bytes for which there is no row are written by nobody, and hold the host's numbers. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- A write there is a store or a copy, of a number. -/
theorem put_data {N : Nat → Nat} (TN : Totals W N) {e : W.E} {t : Thread k} {i : Nat} (h : W.Put e t i) (hw : W.H.Writes e) : W.H.Data e ∧ (W.pc t i ∈ [537, 804, 823] → W.H.IsBulk e) := by
  rcases h with ⟨h1, e0, y, b, h2, h3⟩ | ⟨h1, fp, n, h2, -⟩
  · obtain ⟨δ, hx⟩ : ∃ δ, (W.pc t i, δ) ∈ pullOut := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h | h | h <;> rw [h]
      · exact ⟨0, by simp [pullOut]⟩
      · exact ⟨0, by simp [pullOut]⟩
      · exact ⟨2048, by simp [pullOut]⟩
    obtain ⟨-, rfl, -, ls, ld, r, w, u0, vd, c1, c2, -, -, c4, -⟩ := out_events TN hx h2
    have hew : e = w := (c4 h3).resolve_left fun h => by
      rw [h] at hw; simp [Exec.Writes, Exec.acc?, c1, Op.writes] at hw
    rw [hew]
    exact ⟨.copy c2, fun _ => ⟨e0, by simp [Exec.issueOf, c2], by simp only [Exec.asyncOp, h2]; rfl⟩⟩
  · exact ⟨.write h2, fun h => absurd h1 ((by decide : ∀ p ∈ [537, 804, 823], p ∉ pullSt) _ h)⟩

/-- **A byte of the pool, of its scales or weights, or of the origins, is safe.** -/
theorem safe_pooled (W : World k d C) {o : Nat} {l : Loc} (ho : k.allocLoc 1 (bufA k + o) = some l) (hR : Pooled o) : Safe W l := by
  have TN := told_all_right W
  have hsz : o < Arr.size k .buffer := by change o < 371311872; unfold Pooled at hR; omega
  obtain rfl : l = .heap 0 o := Option.some.inj (ho.symm.trans (W.set.arr_loc .buffer hsz))
  have hsp : W.H.space (.heap 0 o) = .global := by
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    rw [hsp]; rfl
  have num : ∀ {w}, W.H.Writes w → W.H.In w (.heap 0 o) → ∃ n, W.H.wv w = .num n := fun {w} hw hl => by
    by_cases hi : W.H.IsInit w
    · obtain ⟨l', z, hz⟩ := hi
      obtain rfl : l' = .heap 0 o := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hl
      obtain ⟨n, hn⟩ := W.set.arr_num (x := .buffer) (by decide) hsz
      have := W.he.initial_value hz
      exact ⟨n, by simp only [Exec.wv, hz]; exact this.trans hn⟩
    · obtain ⟨t, i, q, hi', hp, -, h, -⟩ := put_for TN hw hi hl ho hR
      rcases h with ⟨-, e0, y, b, h2, h3⟩ | ⟨-, fp, n, h2, -⟩
      · exact bytes_num TN _ hi hw ⟨_, hl, .inl ⟨_, _, rfl⟩⟩
      · exact ⟨n, by simp [Exec.wv, Exec.acc?, h2, Op.mapR]⟩
  -- a write and a read
  have order : ∀ {a b}, W.H.Writes a → ¬W.H.Writes b → ¬W.H.IsInit a → ¬W.H.IsInit b → W.H.In a (.heap 0 o) → W.H.In b (.heap 0 o) → W.H.Cause a b := fun {a b} hw hb hi hi' hl hl' => by
    have hne : a ≠ b := fun h => hb (h ▸ hw)
    obtain ⟨t, i, q, hit, hp, hq, h, ht, hs⟩ := put_for TN hw hi hl ho hR
    obtain ⟨u, j, -, a2, a3, a4, -, a6, -⟩ := id ht
    obtain ⟨P, f, hseat, -⟩ := seat_of TN.toLanes a2 a3 a4
    rw [← a6] at hseat
    obtain ⟨v, iv, x, d1, d2⟩ := (take_heard hb hi' hl' ho hR).2 hseat ⟨t, i, hs⟩
    rcases put_heard TN h ht d1 with ⟨p1, p2⟩ | ⟨p0, f, p1, p2, p3⟩
    · rcases d2 with ⟨d0, -, d2⟩ | ⟨g, g1, g2, g3⟩
      · exact W.ha.base_cause (p2.trans d2) p1 d0
      · exact .inl (.cross hne (Exec.BasePath.reach (p2.trans g1)) (.inl p1) (.inr g2) g3)
    · rcases d2 with ⟨-, d3, -⟩ | ⟨g, g1, g2, g3⟩
      · exfalso
        rcases hs with ⟨-, x, x1, x2⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨c, h, -⟩
        · omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at p0; omega
        · exact (by decide : ∀ p ∈ [537, 804, 823], p ∉ wtSt) _ p0 h
        · exact (by decide : ∀ p ∈ [537, 804, 823], ∀ x ∈ owSt, x.1 ≠ p) _ p0 _ h rfl
      · have hbk := (put_data TN h hw).2 p0
        exact .inl ⟨hne, .inr ⟨f, ⟨f, .single (.inl p1), .refl⟩, .inr (.inr (.inr ⟨hbk, p1, .inr p2⟩)), .inr ⟨g, g, g2, .inl ⟨by simp, Exec.BasePath.along (p3.trans g1) a⟩, .refl, Exec.BasePath.along g3 a⟩⟩⟩
  have data : ∀ {e}, ¬W.H.IsInit e → W.H.In e (.heap 0 o) → W.H.Data e := fun {e} hi hl => by
    by_cases hw : W.H.Writes e
    · obtain ⟨t, i, q, -, -, -, h, -⟩ := put_for TN hw hi hl ho hR
      exact (put_data TN h hw).1
    · exact (take_heard hw hi hl ho hR).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hne hw hm hi hi' hl hl' hu
    by_cases hb : W.H.Writes b
    · exfalso
      obtain ⟨t, i, q, h1, h2, h3, h4, h5, h6⟩ := put_for TN hw hi hl ho hR
      obtain ⟨t', i', q', h1', h2', h3', h4', h5', h6'⟩ := put_for TN hb hi' hl' ho hR
      obtain ⟨rfl, rfl, -⟩ := put_one TN.toLanes h1 h1' h2 h2' h3 h3' h5 h5' h6 h6'
      exact (put_same TN h4 h4').elim hne (not_unit hu hb)
    · exact .inr (.inl (order hw hb hi hi' hl hl'))
  · intro r w _ _ _ _ hw hl
    exact .inl (num hw hl)
  · intro hf e hi _ hl op hop
    obtain ⟨d1, -, d2⟩ := data hi hl
    exact d2 op hop fun hr => hf.value W.ha hr d1
  · intro a b hco _ hob _ _ hl _
    obtain ⟨n, hn⟩ := num (W.ha.wf.co_wf _ _ hco).1 hl
    rw [hn] at hob; cases hob
  · intro _ e _ _ _ _; rw [hsp]; decide
  · intro _ e hr
    rcases hr.2.2.1 with h | h <;> rw [hsp] at h <;> cases h
  · intro _ _ a hw _ hl _
    obtain ⟨n, hn⟩ := num hw hl
    rw [hn]; rfl

/-- **Whose row is at each place of the pool.** -/
theorem safe_owners (W : World k d C) : SafeBuf W 155357952 155611392 := fun _ _ h1 h2 h3 => safe_pooled W h3 (.inl ⟨h1, h2⟩)
/-- **The pool's rows.** -/
theorem safe_pool (W : World k d C) : SafeBuf W 192314112 235567872 := fun _ _ h1 h2 h3 => safe_pooled W h3 (.inr ⟨h1, h2.trans (by decide)⟩)
/-- **Their scales.** -/
theorem safe_poolScales (W : World k d C) : SafeBuf W 235567872 246381312 := fun _ _ h1 h2 h3 => safe_pooled W h3 (.inr ⟨le_trans (by decide) h1, h2.trans (by decide)⟩)
/-- **Their weights.** -/
theorem safe_poolWeights (W : World k d C) : SafeBuf W 246381312 246465792 := fun _ _ h1 h2 h3 => safe_pooled W h3 (.inr ⟨le_trans (by decide) h1, h2⟩)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.safe_pool

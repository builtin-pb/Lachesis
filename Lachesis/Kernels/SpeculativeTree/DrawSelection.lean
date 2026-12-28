import Kernels.SpeculativeTree.Coarse
import Kernels.SpeculativeTree.DrawResidual
import Kernels.SpeculativeTree.DrawPiece

/-! # Read the two strict crossings of the kernel's draw

Up to the cap on the rounded threshold a coarse chunk must cross.
It contains a positive token, so the prefix fallback in that chunk
is its own last positive token. -/

namespace Lachesis.SpeculativeTree.Draw

variable {r : Nat → Nat} {v m c z : Nat}

private theorem preceding {p : Nat → Bool} (h : (List.range m).find? p = some (c+1)) :
    ¬p c := by
  have hl := List.mem_range.mp (List.mem_of_find?_eq_some h)
  obtain ⟨_,xs,ys,hs,hno⟩ := List.find?_eq_some_iff_append.mp h
  have hm : c ∈ List.range m := List.mem_range.mpr (by omega)
  have ord := List.pairwise_lt_range (n := m)
  rw [hs] at hm ord
  have hx : c ∈ xs := by
    rcases List.mem_append.mp hm with hh|hh
    · exact hh
    rcases List.mem_cons.mp hh with h'|h'
    · omega
    have := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 c h'
    omega
  simpa using hno c hx

private theorem fallback (hn : active r v c ≠ []) :
    ((List.range (min v (4096*(c+1)))).reverse.find? fun z => below 0 (r z)).getD (v-1) =
      (active r v c).getLast?.getD 0 := by
  let stop := min v (4096*(c+1))
  have h : 4096*c ≤ stop := by
    by_contra! h
    exact hn (by simp [active,show min v (4096*(c+1)) - 4096*c = 0 from Nat.sub_eq_zero_of_le h.le])
  have he : List.range stop = List.range (4096*c) ++ List.range' (4096*c) (stop - 4096*c) := by
    rw [List.range_eq_range',List.range_eq_range']
    symm
    simpa [Nat.add_sub_of_le h] using
      (List.range'_append_1 (s := 0) (m := 4096*c) (n := stop - 4096*c))
  rw [←List.getLast?_filter,he,List.filter_append,List.getLast?_append]
  change ((active r v c).getLast?.or _).getD (v-1) = _
  cases h' : (active r v c).getLast? with
  | none => exact (hn (List.getLast?_eq_none_iff.mp h')).elim
  | some j => rfl

private theorem local_pick {y a : Nat} (hn : active r v c ≠ []) :
    ((List.range' (4096*c) (min v (4096*(c+1))-4096*c)).find? fun z =>
      below 0 (r z) && below y (fp .add a (inclusive r z))).getD
      (((List.range (min v (4096*(c+1)))).reverse.find? fun z => below 0 (r z)).getD (v-1)) =
      pick (proposal r a) y (active r v c) := by
  rw [fallback hn,pick]
  congr 1
  rw [active,List.find?_filter]
  congr 1

theorem selection {n b : Nat} (hu : ∀ i, r i < 0x7f800000)
    (pad : ∀ i, v ≤ i → r i = 0)
    (hd : Coarse r v m) (hm : m = (v+4095)/4096) (hpos : 0 < m)
    (hb : b < 0x7f800000) (hle : value b ≤ value (sequential (chunkSum r) m))
    (u : Fin (n+1) → ℝ) (hx : u (Fin.last n) ∈ Set.Ico 0 1)
    (htest : below ((ideal u).scale (sequential (chunkSum r) m)) b) :
    let y := (ideal u).scale (sequential (chunkSum r) m)
    ∃ c < m, active r v c ≠ [] ∧
      ¬below y (sequential (chunkSum r) c) ∧ below y (sequential (chunkSum r) (c+1)) ∧
      draw r v (ideal u) =
        pick (proposal r (sequential (chunkSum r) c)) y (active r v c) := by
  let T := sequential (chunkSum r) m
  let y := (ideal u).scale T
  let before := fun j : Nat =>
    ((List.range m).scanl (fun a i => fp .add a (chunkSum r i)) 0)[j]?.getD 0
  have ht := hd.unsigned m le_rfl
  have hy : y < 0x7f800000 := rounded_unsigned
    (mul_nonneg (unsigned_fin ht).2 hx.1)
    ((mul_le_of_le_one_right (unsigned_fin ht).2 hx.2.le).trans ((hd.upper m le_rfl).trans (by norm_num)))
  have hcross : below y T := by
    rw [below_iff (unsigned_fin hy).1 (unsigned_fin ht).1]
    exact ((below_iff (unsigned_fin hy).1 (unsigned_fin hb).1).mp htest).trans_le hle
  cases he : (List.range m).find? (fun i => below y (before (i+1))) with
  | none =>
    have h := List.find?_eq_none.mp he (m-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hpos, show before m = T from scan_at r le_rfl] at h
    exact (h hcross).elim
  | some c =>
    have hc := List.mem_range.mp (List.mem_of_find?_eq_some he)
    have hhi : below y (sequential (chunkSum r) (c+1)) := by
      rw [← scan_at r hc]
      exact List.find?_some (p := fun i => below y (before (i+1))) he
    have hlo : ¬below y (sequential (chunkSum r) c) := by
      cases c with
      | zero => exact scale_nonneg (mul_nonneg (unsigned_fin ht).2 hx.1)
      | succ c =>
        rw [← scan_at r hc.le]
        exact preceding (p := fun i => below y (before (i+1))) he
    have hn : active r v c ≠ [] := by
      intro hn
      have heq := active_sum (c := c) hu pad (fun j => value (r j)) (fun j h => h)
      rw [hn,List.map_nil,List.sum_nil] at heq
      rw [below_iff (unsigned_fin hy).1 (unsigned_fin (hd.unsigned _ hc.le)).1] at hlo
      rw [below_iff (unsigned_fin hy).1 (unsigned_fin (hd.unsigned _ hc)).1,
        hd.empty c hc heq.symm] at hhi
      exact hlo hhi
    refine ⟨c,hc,hn,hlo,hhi,?_⟩
    rw [draw,←hm]
    dsimp only
    rw [scan_at r (m := m) le_rfl]
    unfold y T before at he
    rw [he]
    dsimp only
    rw [scan_at r hc.le]
    exact local_pick hn

end Lachesis.SpeculativeTree.Draw

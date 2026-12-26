import Kernels.MegaMoe.Numbers
import Kernels.MegaMoe.PoolN
import Kernels.MegaMoe.FillV

/-! # What a thread reads of the host's rows -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j : Nat}

/-- A byte of the buffer when the kernel starts. -/
theorem byte_low (h : Setup k d C) {off : Nat} (ho : off < 371311872) : ∃ n < 256, k.init d (MegaMoe.buf off) = .num n ∧ byte k d (inBuffer k off) = n := by
  obtain ⟨n, hn⟩ := h.arr_num (x := .buffer) (by decide) (j := off) ho
  have hinit : k.init d (.heap 0 off) = .num n := hn
  refine ⟨n, ?_, hinit, ?_⟩
  · change (match (k.allocs[0]?).bind (·.init off) with | some n => Val.num n.val | none => .leftover) = _ at hn
    split at hn
    · rename_i z _; cases hn; exact z.isLt
    · cases hn
  · unfold byte
    rw [show k.allocLoc 1 (inBuffer k off) = some (.heap 0 off) from h.arr_loc .buffer ho, Option.map_some, hinit]

/-- A number whose four bytes are the buffer's is what stands there. -/
theorem number_is {n off : Nat} (hn : n < 2 ^ 32) (h : ∀ b < 4, bits n (8 * b) 8 = byte k d (inBuffer k (off + b))) : number k d (inBuffer k off) = n := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have e : ∀ b, inBuffer k off + b = inBuffer k (off + b) := fun b => by unfold inBuffer; omega
  unfold number
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, e, ← h0, ← h1, ← h2, ← h3, bits]
  omega

namespace World
/-- **The host's part of the buffer stays as it is**: whoever reads it finds the first bytes. -/
theorem rows_source {q w2 : W.E} {off : Nat} (h1 : 155611392 ≤ off) (h2 : off < 192314112) (hrf : W.H.rf w2 (MegaMoe.buf off) q) : ∃ j, (W.H.fp w2)[j]? = some (MegaMoe.buf off) ∧ (W.H.wv w2).part 8 j = some (byte k d (inBuffer k off)) := by
  obtain ⟨hw, -, hl2, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have hloc : k.allocLoc 1 (bufA k + off) = some (MegaMoe.buf off) := W.set.arr_loc .buffer (show off < 371311872 by omega)
  have hi : W.H.IsInit w2 := by
    by_contra hi
    rcases heap_event (told_all_right W) hl2 hi with ⟨o, g1, g2⟩ | ⟨j, g1, g2⟩ | ⟨g1, -⟩
    · have := KLaunch.allocLoc_inj g2 hloc
      exact common_host g1 (by omega)
    · have h3 := W.set.arr_loc .output g1
      rw [g2] at h3; cases h3
    · exact g1.2 hw
  obtain ⟨l', v, hz⟩ := hi
  have hfp : W.H.fp w2 = [l'] := by simp only [Exec.fp, hz]
  obtain rfl : l' = MegaMoe.buf off := by simpa [Exec.In, hfp, eq_comm] using hl2
  obtain ⟨n, h3, h4, h5⟩ := byte_low W.set (off := off) (by omega)
  refine ⟨0, by rw [hfp]; rfl, ?_⟩
  have hwv : W.H.wv w2 = .num n := by simp only [Exec.wv, hz]; rw [W.he.initial_value hz]; exact h4
  rw [hwv, h5]
  simp [Val.part, bits, Nat.mod_eq_of_lt h3]

/-- **A load of a word of the host's gives its four bytes.** -/
theorem host_word (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) {x : Nat} {a : Src Nat} (hl : line (W.pc t i) = (none, .ld .weak (.sp .global) 4 [x] a)) {off : Nat} (ha : (W.st t i).val (env k d t) a = some (bufA k + off)) (h1 : 155611392 ≤ off) (h2 : off + 4 ≤ 192314112) (h4 : off % 4 = 0) :
    ∃ n < 2 ^ 32, (W.st t (i + 1)).regs x = some n ∧ ∀ b < 4, bits n (8 * b) 8 = byte k d (inBuffer k (off + b)) := by
  obtain ⟨hB, h64, h16⟩ := buf_room W
  obtain ⟨e, n, he, hr⟩ := ld_head hi hp hl ha (Nat.le_add_right _ _) (by omega) (by omega) (by decide)
  refine ⟨n % 2 ^ 32, Nat.mod_lt _ (by decide), hr, fun b hb => ?_⟩
  obtain ⟨-, hg⟩ := gl_at W (v := bufA k + off) (w := 4) (by omega) (by omega)
  obtain ⟨l, g1, g2⟩ := hg b hb
  rw [Nat.add_assoc, show k.allocLoc 1 (bufA k + (off + b)) = some (MegaMoe.buf (off + b)) from W.set.arr_loc .buffer (show off + b < 371311872 by omega)] at g2
  cases g2
  obtain ⟨f1, f2, f3⟩ := read_facts he
  have hin : W.H.In e (MegaMoe.buf (off + b)) := by unfold Exec.In; rw [f1]; exact List.mem_of_getElem? g1
  obtain ⟨w2, hrf⟩ := W.ha.wf.rf_total e _ f2 hin
  obtain ⟨j, g3, g4⟩ := rows_source (by omega) (by omega) hrf
  have := read_part hrf ⟨n, f3⟩ (gl_bits W (List.mem_of_getElem? g1)) (by rw [f1]; exact g1) g3 g4
  rw [f3] at this
  have h5 : bits n (8 * b) 8 = byte k d (inBuffer k (off + b)) := by simpa [Val.part, Nat.mul_comm] using this
  rw [← h5]; unfold bits; interval_cases b <;> omega
end World
end Lachesis.MegaMoe

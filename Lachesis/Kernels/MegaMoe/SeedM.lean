import Kernels.MegaMoe.SeedQ
import Kernels.MegaMoe.Life

/-! # The numbers of the pool: what stands at a place that a row was put at -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j p x iu : Nat} {a : W.E}

namespace World
/-- **A word that a lane stores there by itself is all that is written there.** -/
theorem wrote_word {o n : Nat} {w : W.E} (hw : W.H.ev w = .own u (u, i) 0 (.acc ⟨gl k (bufA k + o) 4, .write .weak n⟩)) (hR : ∀ b < 4, Pooled (o + b)) : ∀ b < 4, W.Wrote (MegaMoe.buf (o + b)) (bits n (8 * b) 8) := fun b hb => by
  have ho := hR b hb
  have h0 := hR 0 (by decide)
  have h3 := hR 3 (by decide)
  have hlow : o + 4 ≤ 371311872 := by unfold Pooled at h3; omega
  obtain ⟨-, hg⟩ := gl_at W (v := bufA k + o) (w := 4) (by omega) (by omega)
  have hloc : ∀ {c}, c < 4 → k.allocLoc 1 (bufA k + (o + c)) = some (MegaMoe.buf (o + c)) := fun {c} hc => W.set.arr_loc .buffer (show o + c < 371311872 by omega)
  have fp : W.H.fp w = gl k (bufA k + o) 4 := by simp only [Exec.fp, hw, Ev.fp]
  have at_ : ∀ {q}, (W.H.fp w)[q]? = some (MegaMoe.buf (o + b)) → q = b := fun {q} hq => by
    rw [fp] at hq
    obtain ⟨hlen, -⟩ := gl_at W (v := bufA k + o) (w := 4) (by omega) (by omega)
    have h1 := (List.getElem?_eq_some_iff.1 hq).1
    obtain ⟨l, h2, h4⟩ := hg q (by omega)
    rw [h2] at hq; cases hq
    have := KLaunch.allocLoc_inj h4 (hloc hb); omega
  obtain ⟨l, h1, h2⟩ := hg b hb
  rw [Nat.add_assoc, hloc hb] at h2; cases h2
  have hin : W.H.In w (MegaMoe.buf (o + b)) := by unfold Exec.In; rw [fp]; exact List.mem_of_getElem? h1
  have hww : W.H.Writes w := by simp [Exec.Writes, Exec.acc?, hw, Op.writes, Op.mapR]
  refine ⟨⟨w, hww, not_init_own hw, hin⟩, fun w' q h3 h4 h5 => ?_⟩
  obtain rfl := lone_put W hw hww hin h3 h4 (List.mem_of_getElem? h5) (hloc hb) ho
  obtain rfl := at_ h5
  exact ⟨n, by simp [Exec.wv, hw, Exec.acc?, Op.mapR], rfl⟩

/-- **The row**, byte by byte: whatever is written at its place in the pool. -/
theorem row_leaves_all (A : W.At p x) {z : Nat} (hz : z < 2048) : W.Leaves (MegaMoe.buf (192314112 + 2048 * p + z)) (byte k d (inBuffer k (155611392 + 2048 * x + z))) := fun w q hw hi hq => by
  obtain ⟨-, -, hlow⟩ := A.low
  have hR : Pooled (192314112 + 2048 * p + z) := .inr (by omega)
  obtain ⟨t, i, q', h1, h2, h3, h4, h5, h6⟩ := put_for (told_all_right W) hw hi (List.mem_of_getElem? hq) (W.set.arr_loc .buffer (show 192314112 + 2048 * p + z < 371311872 by omega)) hR
  have hpc : W.pc t i ∈ [537, 804, 823] := by
    rcases h6 with ⟨h, -⟩ | ⟨-, y, hy, h⟩ | ⟨-, y, hy, h⟩ | ⟨c, hc, y, hy, h⟩
    · exact h
    · have := scr_lt (show q' % 240 < 240 from Nat.mod_lt _ (by decide)); omega
    · omega
    · have := (by decide : ∀ x ∈ owSt, x.2 ≤ 8) _ hc; simp only at this; omega
  obtain ⟨-, e0, y, b, g1, g2⟩ := h4.resolve_right fun h => by
    have := (by decide : ∀ p ∈ pullSt, p ∉ [537, 804, 823]) _ h.1; exact this hpc
  obtain ⟨δ, hx⟩ : ∃ δ, (W.pc t i, δ) ∈ pullOut := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
    rcases hpc with h | h | h <;> rw [h]
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2048, by decide⟩
  obtain ⟨-, -, -, ls, ld, r, w', u0, vd, k1, k2, -, -, k3, -, k5⟩ := out_events (told_all_right W) hx g1
  rcases k3 g2 with rfl | rfl
  · exact absurd hw (by simp [Exec.Writes, Exec.acc?, k1, Op.writes])
  have hf : W.H.fp w = ld := by simp only [Exec.fp, k2]
  rw [hf] at hq
  have hlen : ld.length = 2048 := by rw [(Front.mapM_getElem? k5).1, List.length_range]
  obtain ⟨rfl, n, h7, h8⟩ := row_leaves hx g1 k2 A hz (by have := (List.getElem?_eq_some_iff.1 hq).1; omega) hq
  exact ⟨n, h7, h8⟩

/-- **What stands in the pool for the row that an add counts**: the row, its scales, its weight and its number, each as the host gave it. -/
theorem seeded (hd : W.AddOf p u iu a) (A : W.At p x) :
    (∀ z < 2048, W.Wrote (MegaMoe.buf (192314112 + 2048 * p + z)) (byte k d (inBuffer k (155611392 + 2048 * x + z)))) ∧
    (∀ c < 64, W.Wrote (MegaMoe.buf (scaleAt 235567872 p c)) (byte k d (inBuffer k (191000832 + 4 * (16 * x + c / 4) + c % 4)))) ∧
    (∀ b < 4, W.Wrote (MegaMoe.buf (246381312 + 4 * p + b)) (bits (number k d (inBuffer k (192244992 + 4 * x))) (8 * b) 8)) ∧
    ∀ b < 4, W.Wrote (MegaMoe.buf (155357952 + 12 * p + 4 + b)) (bits x (8 * b) 8) := by
  obtain ⟨-, hx, hlow⟩ := A.low
  refine ⟨fun z hz => ⟨?_, row_leaves_all A hz⟩, fun c hc => ?_, ?_, ?_⟩
  · obtain ⟨d1, d2, y0, d3⟩ := id hd
    obtain ⟨⟨v, iv, e0, w, r, fp, -, -, -, -, g1, -, g2⟩, -⟩ := pulled (told_all_right W) d3 d1
    obtain ⟨l, g3, g4⟩ := g2 z hz
    rw [d2, Nat.add_assoc, show k.allocLoc 1 (bufA k + (192314112 + 2048 * p + z)) = some (MegaMoe.buf (192314112 + 2048 * p + z)) from W.set.arr_loc .buffer (show 192314112 + 2048 * p + z < 371311872 by omega)] at g4
    cases g4
    exact ⟨w, by simp [Exec.Writes, Exec.acc?, g1, Op.writes], unit_new g1, by simp only [Exec.In, Exec.fp, g1]; exact g3⟩
  · obtain ⟨w, t, m, n, h1, h2, h3⟩ := scale_stored hd A (c := c / 4) (by omega)
    have hs := scr_lt (show p % 240 < 240 from Nat.mod_lt _ (by decide))
    rw [Nat.add_assoc] at h2
    have := wrote_word h2 (fun b hb => .inr (by omega)) (c % 4) (Nat.mod_lt _ (by decide))
    rw [h3 _ (Nat.mod_lt _ (by decide))] at this
    have e : scaleAt 235567872 p c = 235567872 + 4 * (168960 * (c / 4) + 256 * (p / 240) + scr (p % 240)) + c % 4 := by unfold scaleAt MegaMoe.turn scr; omega
    rw [e]; exact this
  · obtain ⟨w, m, n, h1, h2, h3⟩ := weight_put hd A
    rw [Nat.add_assoc] at h2
    rw [number_is h1 h3]
    exact wrote_word h2 (fun b hb => .inr (by omega))
  · obtain ⟨x', w, m, h1, h2, h3, -⟩ := origin_put W hd hlow
    obtain rfl := h1.one A
    rw [Nat.add_assoc] at h3
    rw [show 155357952 + 12 * p + 4 = 155357956 + 12 * p by omega]
    exact wrote_word h3 (fun b hb => .inl (by omega))

/-- **So in a run that ends**, for every row that was put into the pool. -/
theorem seeded_all (hx : (k.prog d).Executes W.runs W.H) (hc : (k.prog d).Complete W.runs) (A : W.At p x) :
    (∀ z < 2048, W.Wrote (MegaMoe.buf (192314112 + 2048 * p + z)) (byte k d (inBuffer k (155611392 + 2048 * x + z)))) ∧
    (∀ c < 64, W.Wrote (MegaMoe.buf (scaleAt 235567872 p c)) (byte k d (inBuffer k (191000832 + 4 * (16 * x + c / 4) + c % 4)))) ∧
    (∀ b < 4, W.Wrote (MegaMoe.buf (246381312 + 4 * p + b)) (bits (number k d (inBuffer k (192244992 + 4 * x))) (8 * b) 8)) ∧
    ∀ b < 4, W.Wrote (MegaMoe.buf (155357952 + 12 * p + 4 + b)) (bits x (8 * b) 8) := by
  obtain ⟨R, f, e, s, seat, -⟩ := A.listed
  obtain ⟨v, v1, v2, v3⟩ := W.thread 0 0 0 (by decide) (by decide) (by decide)
  obtain ⟨z, m, hz, haft⟩ := last_exit told_all_right hx hc v2
  obtain ⟨u, iu, a, y, h1, h2, h3, -⟩ := add_over (told_lanes W) hz haft (by simp [Exec.tcgen05, hz]) seat
  exact seeded ⟨h1, h2, y, h3⟩ A
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.seeded_all

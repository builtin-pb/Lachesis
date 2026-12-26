import Kernels.MegaMoe.Commit

/-! # The copies of rows have their step, if their side in the device's memory lies in the buffer -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The shared side, its room and its barrier. -/
def bytesOk (p : Nat) : Bool := match line p with
  | (g, .cpBulk dw sw dst src (.bytes n) mb cm gg) => g.isNone && cm.isNone && !gg && Nat.ble 118 p && [2048, 4096].any fun z => ((rd (bankAt p) n).any fun t => sameT (strip t) (.lit z)) &&
    (decide (dw = .cluster) && decide (sw = .sp .global) && ((rd (bankAt p) dst).any fun t => tryAt p t fun _ r _ _ v => side128 z r v) && (match mb with | some mb => (rd (bankAt p) mb).any fun t => tryAt p t fun _ r _ _ v => inSm 8 false r v | none => false) ||
      decide (dw = .sp .global) && decide (sw = .sp .shared) && mb.isNone && ((rd (bankAt p) src).any fun t => tryAt p t fun _ r _ _ v => side128 z r v))
  | _ => true
theorem bytes_ok : ((List.range len).all bytesOk) = true := by decide +kernel

/-- What the lanes that copy rows are owed: the row that they were told lies in the buffer. -/
def Rows (W : World k d C) (t : Thread k) (i : Nat) : Prop := ∀ dw sw dst src n mb cm gg, (line (W.pc t i)).2 = .cpBulk dw sw dst src (.bytes n) mb cm gg →
  ∃ v z, (W.st t i).val (env k d t) (if dw = .cluster then src else dst) = some v ∧ (W.st t i).val (env k d t) n = some z ∧ bufA k ≤ v ∧ v + z ≤ bufA k + 371311872 ∧ v % 16 = 0

/-- **A copy of global rows into the device's memory steps.** -/
theorem copyOut {e : Env Nat Loc} {s : State} {dst src n : Src Nat} {vd vs z : Nat} (h1 : s.val e dst = some vd) (h2 : s.val e src = some vs) (h3 : s.val e n = some z) (hz : z < 2 ^ 32) (hz' : z % 16 = 0)
    (hs : (e.bytes (.sp .shared) 16 z vs).isSome) (hd : (e.bytes (.sp .global) 16 z vd).isSome) :
    ∃ q, (Instr.cpBulk (.sp .global) (.sp .shared) dst src (.bytes n) none none false).step e s ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := by
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨ld, hld⟩ := Option.isSome_iff_exists.1 hd
  simp [Env.bytes, Option.bind_eq_some_iff] at hls hld
  obtain ⟨hs, hls⟩ := hls
  obtain ⟨hd, hld⟩ := hld
  have hm : z % 2 ^ 32 = z := Nat.mod_eq_of_lt hz
  have hm' : z % 4294967296 = z := hm
  simp [Instr.step, Env.dests, Env.copies, Option.or_none, copies_some, copies_none, Function.comp_def, h1, h2, h3, hm', hz', hs, hd, hls, hld, guard]

namespace World
/-- **Every copy of rows has its step.** -/
theorem bytes_valid {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : Rows W t i) {g : Guard Nat} {dw sw : Win} {dst src n : Src Nat} {mb cm : Option (Src Nat)} {gg : Bool} (hl : line (W.pc t i) = (g, .cpBulk dw sw dst src (.bytes n) mb cm gg)) :
    Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 bytes_ok _ (List.mem_range.2 N.lt)
  change bytesOk (W.pc t i) = true at h
  unfold bytesOk at h
  rw [hl] at h
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h118⟩, h⟩ := h
  obtain ⟨z, hz, h⟩ := List.any_eq_true.1 h
  have hz2 : z = 2048 ∨ z = 4096 := by simpa using hz
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨tn, n1, n2⟩ := (Option.any_eq_true _ _).1 h1
  have vn : (W.st t i).val (env k d t) n = some z := by rw [rd_ok N.win N.lt32 N.on.2 n1, ← strip_eval, sameT_eq n2]; rfl
  obtain ⟨v, z', g1, g2, g3, g4, g5⟩ := hr _ _ _ _ _ _ _ _ (congrArg Prod.snd hl)
  obtain rfl := Option.some.inj (g2.symm.trans vn)
  have hsm : smBytes = 205940 := rfl
  have hB := (buf_room W).1
  have glob : ∃ l, (env k d t).bytes (.sp .global) 16 z' v = some l := by
    obtain ⟨l, f1, -⟩ := W.set.allocAt hB (a := v) (al := 16) g3 (by omega) (by decide) g5
    simp only [Env.bytes, W.set.global, f1, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, (W.set.gl_get hB g3 g4).1]
    exact ⟨_, rfl⟩
  rw [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨⟨⟨rfl, rfl⟩, h3⟩, h4⟩ := h2
    split at h4
    swap
    · cases h4
    rename_i mb
    obtain ⟨td, d1, d2⟩ := (Option.any_eq_true _ _).1 h3
    obtain ⟨tb, b1, b2⟩ := (Option.any_eq_true _ _).1 h4
    obtain ⟨_, d3, -⟩ := tried hi hp (by omega) d2
    obtain ⟨_, b3, -⟩ := tried hi hp (by omega) b2
    obtain ⟨o, d4, d5, d6⟩ := side128_ok d3
    obtain ⟨c', o', c1, -, c2, c3, c4, -⟩ := inSm_ok b3
    obtain rfl := c1 rfl
    have vd := rd_ok N.win N.lt32 N.on.2 d1
    have vb := rd_ok N.win N.lt32 N.on.2 b1
    rw [d4] at vd; rw [c2] at vb
    rw [ite_eq_left rfl] at g1
    obtain ⟨ls, hls⟩ := glob
    have hm : z' % 2 ^ 32 = z' := Nat.mod_eq_of_lt (by rcases hz2 with h | h <;> rw [h] <;> decide)
    have isS : ∀ x ∈ [dst, src, n, mb], ((W.st t i).val (env k d t) x).isSome := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> [rw [vd]; rw [g1]; rw [vn]; rw [vb]] <;> rfl
    have hz16 : z' % 16 = 0 := by rcases hz2 with h | h <;> rw [h]
    refine N.takes (N.valid_of hl (step_cpBulk_some (dw := .cluster) (sw := .sp .global) (dst := dst) (src := src) (k := n) (mb := mb) (ls := ls) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all
      (by rw [TState.num_of_val vn, hm]; exact hz16) (by simp) (by rw [TState.num_of_val vn, hm, TState.num_of_val g1]; exact hls)
      (by rw [TState.num_of_val vn, hm, TState.num_of_val vd]; exact W.set.bytesBoth t rfl d6 (by omega) (by omega) (by decide))
      (by rw [TState.num_of_val vb]; exact W.set.bytesBoth t rfl c3 (by decide) c4 (by decide)) isS))
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h2
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h3⟩ := h2
    obtain ⟨ts, d1, d2⟩ := (Option.any_eq_true _ _).1 h3
    obtain ⟨_, d3, -⟩ := tried hi hp (by omega) d2
    obtain ⟨o, d4, d5, d6⟩ := side128_ok d3
    have vs := rd_ok N.win N.lt32 N.on.2 d1
    rw [d4] at vs
    rw [ite_eq_right (by simp)] at g1
    obtain ⟨ls, hls⟩ := glob
    obtain ⟨q, hq⟩ := copyOut g1 vs vn (by rcases hz2 with h | h <;> rw [h] <;> decide) (by rcases hz2 with h | h <;> rw [h]) (by rw [W.set.bytesOwn t (o := o) (by omega) (by omega) (by omega) (by decide)]; rfl) (by rw [hls]; rfl)
    exact N.takes (N.valid_of hl hq)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.bytes_valid

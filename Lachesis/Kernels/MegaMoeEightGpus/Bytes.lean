import Kernels.MegaMoeEightGpus.TileV

/-! # The copies of rows have their step: out of its owner's buffer, into the ring, and the results' in the last part -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- A row's bytes in the device's memory: they lie in a rank's buffer. -/
def rowIn (p : Nat) (a : Src Nat) : Bool := (rd (bankAt p) a).any fun t => (rngAt (knownAt facts (ranges ++ owed) p) p [] t).any fun i => (Nat.beq i.b 1 || Nat.beq i.b 4) && i.le ⟨i.b, 0, At.size - 7168, 16, 0⟩
/-- In the last part, half a row of a copy of the results: the copy is the lowest of those that a mask has left, or the seventh. -/
def copyT (m : Nat) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.add 64) (.binary (.add 64) (.binary (.mulWide 32 false) (.binary (.shr 32 false) (.var 164000) (.lit 1)) (.lit 14336)) (.binary (.mulWide 32 false) (.binary (.and 32) (.var 3) (.lit 1)) (.lit 7168))) (.binary (.mulWide 32 false) (.ternary .selp (.unary (.bfind 32 false true) (.unary (.brev 32) (.var m))) (.lit 6) (.binary (.setp .lt 32 false) (.var m) (.lit 64))) (.lit 247726080)))) (.lit 1965103872)) 64 0
/-- The two lines that copy so: their masks, and the branches that ask whether any is left. -/
def copies : List (Nat × Nat × Nat × Nat × Nat) := [(5892, 46868, 5862, 5208, 5898), (6047, 165394, 6019, 5355, 6053)]
def copyIn (p : Nat) (a : Src Nat) : Bool := copies.any fun (p', m, q, r, z) => Nat.beq p p' && ((rd (bankAt p) a).any fun t => sameT (strip t) (copyT m)) && decide (line q = (some (r, true), .bra z)) && decide (look (bankAt q) r = some (.binary (.setp .eq 32 false) (.var m) (.lit 0))) && Nat.ble (headOf p) q
/-- The shared side, its room and its barrier. -/
def bytesOk (p : Nat) : Bool := match line p with
  | (g, .cpBulk dw sw dst src (.bytes n) mb cm gg) => g.isNone && cm.isNone && !gg && Nat.ble 118 p && Nat.blt p 6503 && ((rd (bankAt p) n).any fun t => sameT (strip t) (.lit 7168)) &&
    (decide (dw = .cluster) && decide (sw = .sp .global) && ((rd (bankAt p) dst).any fun t => tryAt p t fun _ r _ _ v => side128 7168 r v) && (rowIn p src || copyIn p src) && (match mb with | some mb => (rd (bankAt p) mb).any fun t => tryAt p t fun _ r _ _ v => inSm 8 false r v | none => false) ||
      decide (dw = .sp .global) && decide (sw = .sp .shared) && mb.isNone && rowIn p dst && ((rd (bankAt p) src).any fun t => tryAt p t fun _ r _ _ v => side128 7168 r v))
  | _ => true
theorem bytes_ok : ((List.range len).all bytesOk) = true := by decide +kernel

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
theorem row_in {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : W.Owed t i) (hl : 118 ≤ W.pc t i ∧ W.pc t i < 6503) {a : Src Nat} (h : rowIn (W.pc t i) a = true) : ∃ v ls, (W.st t i).val (env k t) a = some v ∧ (env k t).bytes (.sp .global) 16 7168 v = some ls := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hs := starts_ok W t
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨r, h3, h4⟩ := (Option.any_eq_true _ _).1 h2
  rw [Bool.and_eq_true, Bool.or_eq_true, beq_dec, beq_dec, decide_eq_true_eq, decide_eq_true_eq] at h4
  obtain ⟨s, y, e0, e1, e2, e3, e4⟩ := le_ok ((known_at hi hp hg hl).at_ hs (by simp) h3) h4.2
  have h5 : ∃ q < 8, s = C.buffer k.r q := by rcases h4.1 with hb | hb <;> rw [hb] at e0 <;> [exact ⟨k.r, W.set.gpu, e0⟩; exact e0]
  obtain ⟨q, hq, rfl⟩ := h5
  obtain ⟨hB, h6, h7⟩ := buf_room W hq
  rw [show wrap r.b = 0 by rcases h4.1 with hb | hb <;> rw [hb] <;> exact wrap_off (by decide) (by decide), Nat.modEq_zero_iff] at e1
  have e3 : y ≤ At.size - 7168 := e3
  have e4 : y % 16 = 0 := e4
  have hsz : At.size = 3699186432 := rfl
  obtain ⟨l, f1, -⟩ := W.set.allocAt hB (a := C.buffer k.r q + y) (al := 16) (by omega) (by omega) (by decide) (by omega)
  have h8 : ((env k t).bytes (.sp .global) 16 7168 (tm.eval (W.ρ t i))).isSome := by
    rw [e1]
    simp only [Env.bytes, W.set.global, f1, Option.map_some, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    refine Front.mapM_isSome fun j hj => ?_
    rw [List.mem_range] at hj
    obtain ⟨l', f2, -⟩ := W.set.allocAt hB (a := C.buffer k.r q + y + j) (al := 1) (by omega) (by omega) (by decide) (Nat.mod_one _)
    rw [f2]; rfl
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 h8
  exact ⟨_, ls, rd_ok N.win N.lt32 N.on.2 h1, hls⟩

theorem _root_.Lachesis.MegaMoeEightGpus.brev_low (r : Nat) : AluOp.apply (.brev 32) [r] = AluOp.apply (.brev 32) [r % 2 ^ 32] := by
  have key : ∀ (l : List Nat) (a : Nat), l.foldl (fun acc i => if r.testBit (32 - 1 - i) then acc + 2 ^ i else acc) a = l.foldl (fun acc i => if (r % 2 ^ 32).testBit (32 - 1 - i) then acc + 2 ^ i else acc) a := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons i l ih =>
      intro a
      simp only [List.foldl_cons]
      have e : (r % 2 ^ 32).testBit (32 - 1 - i) = r.testBit (32 - 1 - i) := by rw [Nat.testBit_mod_two_pow, decide_eq_true (show 32 - 1 - i < 32 by omega), Bool.true_and]
      rw [e]
      exact ih _
  exact key (List.range 32) 0
/-- A copy that a mask has left is one of seven. -/
theorem _root_.Lachesis.MegaMoeEightGpus.pick_le {r : Nat} (h : r % 2 ^ 32 ≠ 0) : AluOp.apply .selp [AluOp.apply (.bfind 32 false true) [AluOp.apply (.brev 32) [r]], 6, AluOp.apply (.setp .lt 32 false) [r, 64]] ≤ 6 := by
  rw [op_sel, op_lt, brev_low]
  by_cases h1 : r % 2 ^ 32 < 64 % 2 ^ 32
  swap
  · rw [ite_eq_right h1, ite_eq_left rfl]
  · rw [ite_eq_left h1, ite_eq_right (by decide)]
    have h2 : r % 2 ^ 32 < 64 := h1
    have key : ∀ x < 64, x ≠ 0 → AluOp.apply (.bfind 32 false true) [AluOp.apply (.brev 32) [x]] ≤ 6 := by decide +kernel
    exact key _ h2 h
theorem _root_.Lachesis.MegaMoeEightGpus.copy_num {B x h c : Nat} (h64 : B + 3699186432 ≤ 2 ^ 64) (hB : B % 128 = 0) (hx : x ≤ 4095) (hh : h ≤ 1) (hc : c ≤ 6) :
    ∃ y ≤ 3699186432 - 7168, y % 16 = 0 ∧ ((B + ((x % 2 ^ 32 / 2 ^ 1 % 2 ^ 32 * (14336 % 2 ^ 32) + h % 2 ^ 32 * (7168 % 2 ^ 32)) % 2 ^ 64 + c % 2 ^ 32 * (247726080 % 2 ^ 32)) % 2 ^ 64) % 2 ^ 64 + 1965103872) % 2 ^ 64 = B + y :=
  ⟨1965103872 + x / 2 * 14336 + h * 7168 + c * 247726080, by omega, by omega, by
    rw [show x % 2 ^ 32 / 2 ^ 1 % 2 ^ 32 = x / 2 by omega, show h % 2 ^ 32 = h by omega, show c % 2 ^ 32 = c by omega, show (14336 : Nat) % 2 ^ 32 = 14336 by decide, show (7168 : Nat) % 2 ^ 32 = 7168 by decide, show (247726080 : Nat) % 2 ^ 32 = 247726080 by decide]
    have : x / 2 ≤ 2047 := by omega
    generalize x / 2 = z at *
    rw [Nat.mod_eq_of_lt (show z * 14336 + h * 7168 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show z * 14336 + h * 7168 + c * 247726080 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show B + (z * 14336 + h * 7168 + c * 247726080) < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    omega⟩
theorem copy_in {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : W.Owed t i) (hl : 118 ≤ W.pc t i ∧ W.pc t i < 6503) {a : Src Nat} (h : copyIn (W.pc t i) a = true) : ∃ v ls, (W.st t i).val (env k t) a = some v ∧ (env k t).bytes (.sp .global) 16 7168 v = some ls := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hs := starts_ok W t
  obtain ⟨⟨p, m, q, r, z⟩, h0, h1⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, ble_dec] at h1
  obtain ⟨⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩, h5⟩ := h1
  obtain ⟨tm, h6, h7⟩ := (Option.any_eq_true _ _).1 h2
  have key : ∀ y ∈ copies, y.2.2.1 < y.1 ∧ y.2.2.2.2 ≠ y.2.2.1 + 1 ∧ (y.2.1 < ans y.2.2.1 0 ∨ ans y.1 8 ≤ y.2.1) := by decide
  obtain ⟨k1, k2, k3⟩ := key _ h0
  simp only at k1 k2 k3
  have c := passed_br (q := q) (r := r) (z := z) (c := .binary (.setp .eq 32 false) (.var m) (.lit 0)) hi.le rfl N.lt h5 k1 h3 h4 (by simp only [Term.avoids, Bool.and_true, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; exact k3) k2
  simp only [Term.eval, op_eq] at c
  have c := ite01 c
  have hc := pick_le (r := W.ρ t i m) (by rwa [Nat.zero_mod] at c)
  have hx : W.ρ t i 164000 ≤ 4095 := (inIv_zero hs ((wide facts_ok ranges_ok owed_ok hi.le hp hg.1 fun j hj => hg.2 j hj.le).1 (164000, ⟨0, 0, 4095, 1, 0⟩) (List.mem_append_left _ (by unfold ranges; find))) rfl).2.1
  have hh : (W.ρ t i 3 &&& 1) % 2 ^ 32 ≤ 1 := (Nat.mod_le _ _).trans Nat.and_le_right
  have hb := buf_at hi.le hp hl.1 hl.2
  obtain ⟨hB, h8, h9⟩ := buf_room W W.set.gpu
  have hsz : At.size = 3699186432 := rfl
  obtain ⟨y, y1, y2, y3⟩ := copy_num (h64 := by rw [← hsz]; exact h8) (Nat.mod_eq_zero_of_dvd h9) hx hh hc
  have e1 : tm.eval (W.ρ t i) = C.buffer k.r k.r + y := by
    rw [← strip_eval, sameT_eq h7, copyT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_add, op_wide32, op_and, op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), hb]
    rw [y3, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨l, f1, -⟩ := W.set.allocAt hB (a := C.buffer k.r k.r + y) (al := 16) (by omega) (by omega) (by decide) (by omega)
  have h8 : ((env k t).bytes (.sp .global) 16 7168 (tm.eval (W.ρ t i))).isSome := by
    rw [e1]
    simp only [Env.bytes, W.set.global, f1, Option.map_some, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    refine Front.mapM_isSome fun j hj => ?_
    rw [List.mem_range] at hj
    obtain ⟨l', f2, -⟩ := W.set.allocAt hB (a := C.buffer k.r k.r + y + j) (al := 1) (by omega) (by omega) (by decide) (Nat.mod_one _)
    rw [f2]; rfl
  obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 h8
  exact ⟨_, ls, rd_ok N.win N.lt32 N.on.2 h6, hls⟩

/-- **Every copy of rows has its step.** -/
theorem bytes_valid {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : W.Owed t i) {g : Guard Nat} {dw sw : Win} {dst src n : Src Nat} {mb cm : Option (Src Nat)} {gg : Bool} (hl : line (W.pc t i) = (g, .cpBulk dw sw dst src (.bytes n) mb cm gg)) :
    Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 bytes_ok _ (List.mem_range.2 N.lt)
  change bytesOk (W.pc t i) = true at h
  unfold bytesOk at h
  rw [hl] at h
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h118⟩, hlt⟩, h1⟩, h2⟩ := h
  obtain ⟨tn, n1, n2⟩ := (Option.any_eq_true _ _).1 h1
  have vn : (W.st t i).val (env k t) n = some 7168 := by rw [rd_ok N.win N.lt32 N.on.2 n1, ← strip_eval, sameT_eq n2]; rfl
  have hsm : smBytes = 229764 := rfl
  rw [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨⟨⟨⟨rfl, rfl⟩, h3⟩, h5⟩, h4⟩ := h2
    rw [Bool.or_eq_true] at h5
    obtain ⟨v, ls, g1, hls⟩ := h5.elim (row_in hi hp hg ⟨h118, hlt⟩) (copy_in hi hp hg ⟨h118, hlt⟩)
    split at h4
    swap
    · cases h4
    rename_i mb
    obtain ⟨td, d1, d2⟩ := (Option.any_eq_true _ _).1 h3
    obtain ⟨tb, b1, b2⟩ := (Option.any_eq_true _ _).1 h4
    obtain ⟨_, d3, -⟩ := tried hi hp ⟨by omega, hlt⟩ d2
    obtain ⟨_, b3, -⟩ := tried hi hp ⟨by omega, hlt⟩ b2
    obtain ⟨o, d4, d5, d6⟩ := side128_ok d3
    obtain ⟨c', o', c1, -, c2, c3, c4, -⟩ := inSm_ok b3
    obtain rfl := c1 rfl
    have vd := rd_ok N.win N.lt32 N.on.2 d1
    have vb := rd_ok N.win N.lt32 N.on.2 b1
    rw [d4] at vd; rw [c2] at vb
    have hm : 7168 % 2 ^ 32 = 7168 := by decide
    have isS : ∀ x ∈ [dst, src, n, mb], ((W.st t i).val (env k t) x).isSome := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> [rw [vd]; rw [g1]; rw [vn]; rw [vb]] <;> rfl
    have hz16 : 7168 % 16 = 0 := by decide
    refine N.takes (N.valid_of hl (step_cpBulk_some (dw := .cluster) (sw := .sp .global) (dst := dst) (src := src) (k := n) (mb := mb) (ls := ls) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all
      (by rw [TState.num_of_val vn, hm]) (by simp) (by rw [TState.num_of_val vn, hm, TState.num_of_val g1]; exact hls)
      (by rw [TState.num_of_val vn, hm, TState.num_of_val vd]; exact W.set.bytesBoth t rfl d6 (by omega) (by omega) (by decide))
      (by rw [TState.num_of_val vb]; exact W.set.bytesBoth t rfl c3 (by decide) c4 (by decide)) isS))
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h2
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h5⟩, h3⟩ := h2
    obtain ⟨v, ls, g1, hls⟩ := row_in hi hp hg ⟨h118, hlt⟩ h5
    obtain ⟨ts, d1, d2⟩ := (Option.any_eq_true _ _).1 h3
    obtain ⟨_, d3, -⟩ := tried hi hp ⟨by omega, hlt⟩ d2
    obtain ⟨o, d4, d5, d6⟩ := side128_ok d3
    have vs := rd_ok N.win N.lt32 N.on.2 d1
    rw [d4] at vs
    obtain ⟨q, hq⟩ := copyOut g1 vs vn (by decide) (by decide) (by rw [W.set.bytesOwn t (o := o) (by omega) (by omega) (by omega) (by decide)]; rfl) (by rw [hls]; rfl)
    exact N.takes (N.valid_of hl hq)
end World
end Lachesis.MegaMoeEightGpus

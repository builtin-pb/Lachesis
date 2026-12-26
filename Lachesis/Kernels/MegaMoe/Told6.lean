import Kernels.MegaMoe.Told5

/-! # A block's count of an expert's rows is right -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The rows of expert `e` that block `c` counts. -/
def cellRows (C : Call) (n c e : Nat) : Finset Nat := (Finset.range n).filter fun r => r / 128 = c ∧ C.expert r = e

theorem edges278 : predT 278 = [256, 277] ∧ predT 274 = [262, 268, 273] ∧ headOf 280 = 278 ∧ headOf 277 = 274 ∧ headOf 256 = 246 ∧
    (line 256 = (some (179, true), .bra 278) ∧ look (bankAt 256) 179 = some (.binary (.setp .ge 32 false) (.binary (.add 32) (.binary (.shl 32) (.var 284) (.lit 5)) (.binary (.shl 32) (.unary .mov (.var 3)) (.lit 7))) (.var 2084))) := by decide +kernel
theorem edges240' : predT 240 = [126, 137, 142, 147, 149, 154, 239] ∧ (∀ p ∈ [126, 137, 142, 147, 154, 239], p ≠ 154 → ∀ q < 2, (roleAt p).testBit (2 * 0 + q) = false) ∧ headOf 154 ≤ 153 ∧ headOf 153 = 148 ∧ (line 149 = (some (118, true), .bra 240) ∧ look (bankAt 149) 118 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 15))) := by decide +kernel

namespace World
/-- At a line that a thread comes to once. -/
theorem only_once {p : Nat} (h : onceOk len [p] [(p + 1, len)] = true) {t : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs t).length) (h1 : W.pc t i = p) (h2 : W.pc t j = p) : i = j := by
  have T := W.way t
  have zero : ∀ i ≤ (W.runs t).length, cnt (W.st t) len i = 0 := fun i => by
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro h; simp only [cnt, ih (by omega), ite_eq_right (T.pc_lt (show i < (W.runs t).length by omega)).ne]
  exact T.once_eq h hi hj (by rw [show (W.st t i).pc = p from h1]; exact .head _) (by rw [show (W.st t j).pc = p from h2]; exact .head _) ((zero i hi.le).trans (zero j hj.le).symm)

theorem word_bytes (W : World k d C) {t : Thread k} (hl : ln t < 16) : (env k d t).bytes (.sp .shared) 4 4 (rk t * 2 ^ 24 + 1024 + 4 * ln t) = some (cword t.1 (ln t)) := by
  have := W.set.bytesOwn t (al := 4) (n := 4) (o := 4 * ln t) (by unfold smBytes; omega) (by decide) (by omega) (by decide)
  rwa [adr_def] at this

/-- Line 153: the count is 0. -/
theorem at153 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 153) : wp t = 0 ∧ ln t < 16 ∧ (W.runs t)[i] = ⟨[[.acc ⟨cword t.1 (ln t), .write .weak 0⟩]], []⟩ := by
  obtain ⟨σ, h1, -⟩ := tried hi hp (by omega) (by rw [hpc]; exact few_lanes.2)
  rw [Bool.and_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at h1
  exact ⟨h1.1, h1.2, (W.nx (List.getElem?_eq_getElem hi)).rec_st1 (y := 0) ((congrArg line hpc).trans word_lines.1) (val hi hp hpc (by decide) _ _ word_ops.1 (fun _ => rfl)) (word_bytes W h1.2) rfl⟩

/-- Line 293: the buffer's word, for the second pass. -/
theorem at293 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 293) : wp t = 0 ∧ ln t < 16 ∧ (W.runs t)[i] = ⟨[[.acc ⟨cword t.1 (ln t), .write .weak (W.ρ t i 2436 % 2 ^ (8 * 4))⟩]], []⟩ := by
  obtain ⟨σ, h1, -⟩ := tried hi hp (by omega) (by rw [hpc]; exact List.all_eq_true.1 few_lanes.1 293 (by decide))
  rw [Bool.and_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at h1
  have N := W.nx (List.getElem?_eq_getElem hi)
  exact ⟨h1.1, h1.2, N.rec_st1 ((congrArg line hpc).trans word_lines.2.2) (val hi hp hpc (by decide) _ _ word_ops.2.2 (fun _ => rfl)) (word_bytes W h1.2) (rd_ok N.win N.lt32 N.on.2 (a := .reg 208) (t := .var 2436) (by rw [show (W.st t i).pc = 293 from hpc]; decide +kernel))⟩

/-- Line 287: a lane reads its expert's count. -/
theorem at287 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 287) :
    wp t = 0 ∧ ln t < 16 ∧ ∃ u pk, (W.runs t)[i] = ⟨[[.acc ⟨cword t.1 (ln t), .read .weak .ret u⟩]], []⟩ ∧ (W.st t (i + 1)).regs 203 = some (u.loaded 4 pk) := by
  obtain ⟨σ, h1, -⟩ := tried hi hp (by omega) (by rw [hpc]; exact List.all_eq_true.1 few_lanes.1 287 (by decide))
  rw [Bool.and_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at h1
  refine ⟨h1.1, h1.2, ?_⟩
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hl : line (W.st t i).pc = _ := (congrArg line hpc).trans word_lines.2.1
  have ha := val hi hp hpc (by decide) _ _ word_ops.2.1 (fun _ => rfl)
  have he : (env k d t).elems (.sp .shared) 4 [203].length (rk t * 2 ^ 24 + 1024 + 4 * ln t) = some [cword t.1 (ln t)] := by rw [List.length_singleton, Env.elems_one, word_bytes W h1.2]; rfl
  have hv : Valid (env k d t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
    obtain ⟨q, hq⟩ : ∃ q, (Instr.ld .weak (.sp .shared) 4 [203] (.disp 202 32 0)).step (env k d t) (W.st t i) ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all = some q := bind_ex ha (bind_ex he ⟨_, rfl⟩)
    exact N.takes (N.valid_of hl hq)
  obtain ⟨v', ls, u, pk, g1, g2, g3, g4⟩ := N.rec_ld hl hv
  rw [ha] at g1; cases g1
  rw [he] at g2; cases g2
  refine ⟨u 0, pk 0, g3, ?_⟩
  rw [g4]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, TState.adv, set_regs, ite_true]

/-- **A count is 0 before any lane is past the opening**, by its one store there. -/
theorem zeroed {x : W.E} {t : Thread k} {i j e : Nat} {y : Ev Loc} (hx : W.H.ev x = .own t (t, i) j y) (htc : W.H.tcgen05 x = false) (h : 242 ≤ W.pc t i) (he : e < 16) :
    ∃ (z : W.E) (u : Thread k) (iz : Nat), u.1.val = t.1.val ∧ wp u = 0 ∧ ln u = e ∧ W.pc u iz = 153 ∧ W.H.ev z = .own u (u, iz) 0 (.acc ⟨cword t.1 e, .write .weak 0⟩) ∧ W.H.BasePath z x := by
  obtain ⟨u, h1, h2, h3⟩ := thread W t.1 0 e (W.set.cta t) (by decide) (by omega)
  obtain ⟨a, b, iu, it, v, v', h4, h5, h6, h7, h8, -, h9⟩ := dawned hx h (u := u) (by rw [h1])
  have hpa := past_of h7
  have hiu := ev_len h7
  obtain ⟨m, rfl⟩ : ∃ m, iu = m + 1 := by
    cases iu with
    | zero => exact absurd ((W.way u).pc0.symm.trans h5) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs u).length := by omega
  have hpr := came_from W hm h5 (by decide) (by decide +kernel)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := edges240'
  rw [a1] at hpr
  have h154 : W.pc u m = 154 := by
    by_contra hc
    by_cases h149 : W.pc u m = 149
    · have hb := (took_br hm h149 a5 a6).1 (by rw [h5]; decide)
      simp only [Term.eval, op_gt, op_mov, ln_num hm.le, h3] at hb
      rw [ite_eq_right (by omega)] at hb; exact hb rfl
    have h24 : 24 ≤ W.pc u m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr; omega
    have hrole := role hm (hpa.mono (Nat.le_succ m)) h24
    have hmem : W.pc u m ∈ [126, 137, 142, 147, 154, 239] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr ⊢; tauto
    rw [h2, a2 _ hmem hc _ (rk_lt u)] at hrole; cases hrole
  obtain ⟨m1, m2, m3, -⟩ := (W.way u).at_ (q := 153) hm.le h154 (by decide) a3 (by decide)
  have hlt : m - (154 - 153) < m + 1 := by omega
  have hr := List.getElem?_eq_getElem m3
  have hrc := (at153 m3 (hpa.mono hlt.le) m2).2.2
  rw [h1, h3] at hrc
  obtain ⟨z, hz⟩ := hpa _ hlt ((own_of hr).2 (by rw [hrc]; rfl) : ownAt W.runs u _ 0 0 = some _)
  have cz : W.H.tcgen05 z = false := by simp [Exec.tcgen05, hz]
  have ca : W.H.tcgen05 a = false := by simp [Exec.tcgen05, h7]
  have cb : W.H.tcgen05 b = false := by simp [Exec.tcgen05, h8]
  exact ⟨z, u, _, h1, h2, h3, m2, hz, ((path hz h7 (.inl hlt) cz ca).trans h9).trans (path h8 hx (.inl h4) cb htc)⟩

/-- An update of the first pass (`p = 273`) or the second (326), of expert `e`'s count in block `c`. -/
def CountAdd (W : World k d C) (p c e : Nat) (a : W.E) : Prop := ∃ (u : Thread k) (j : Nat) (v : Val), W.pc u j = p ∧ u.1.val = c ∧ wp u < 4 ∧ row u < rows k ∧ C.expert (row u) = e ∧ e < 16 ∧ W.H.ev a = .own u (u, j) 0 (.acc ⟨cword c e, .rmw (.strong (.relaxed, .relaxed) .cta) (.atom (.alu (.add 32)) [1] 4) (some .ret) v⟩)

theorem rec_one {t : Thread k} {i j : Nat} {y y' : Ev Loc} {e : W.E} {rc : Rec} (h : W.H.ev e = .own t (t, i) j y) (hr : (W.runs t)[i]? = some rc) (h1 : rc.own = [[y']]) : j = 0 ∧ y = y' := by
  obtain ⟨_, n, rc', q1, q2, q3⟩ := own_pos h
  cases q1
  obtain rfl := Option.some.inj (hr.symm.trans q2)
  rw [h1] at q3
  obtain ⟨st, q4, q5⟩ := Option.bind_eq_some_iff.1 q3
  have q6 := List.mem_singleton.1 (List.mem_of_getElem? q4)
  have := (List.getElem?_eq_some_iff.1 q4).1
  rw [q6] at q5
  exact ⟨by simpa using this, List.mem_singleton.1 (List.mem_of_getElem? q5)⟩

/-- **Who writes a count**, event by event. -/
theorem count_write {w : W.E} {c o : Nat} (hl : W.H.In w (sm c o)) (hi : ¬W.H.IsInit w) (hw : W.H.Writes w) (h2 : o < 64) :
    (∃ (u : Thread k) (j : Nat), W.pc u j = 153 ∧ u.1.val = c ∧ wp u = 0 ∧ ln u = o / 4 ∧ W.H.ev w = .own u (u, j) 0 (.acc ⟨cword c (o / 4), .write .weak 0⟩)) ∨
    CountAdd W 273 c (o / 4) w ∨
    (∃ (u : Thread k) (j n : Nat), W.pc u j = 293 ∧ u.1.val = c ∧ wp u = 0 ∧ ln u = o / 4 ∧ W.H.ev w = .own u (u, j) 0 (.acc ⟨cword c (o / 4), .write .weak n⟩)) ∨
    CountAdd W 326 c (o / 4) w ∨
    ∀ {x : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc}, W.H.ev x = .own t (t, i) j y → W.H.tcgen05 x = false → W.H.proxy x = .generic → wp t < 4 → W.pc t i < 364 → t.1.val = c → W.H.Cause x w := by
  obtain ⟨u, j, rc, hr, hv, hp, hroot, rfl, h1⟩ := low_write hl hi hw h2
  have hj := (List.getElem?_eq_some_iff.1 hr).1
  obtain rfl : (W.runs u)[j] = rc := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hr)
  rcases h1 with h1 | h1
  swap
  · refine .inr (.inr (.inr (.inr fun {x t i j' y} hx htc hpx hw4 hpc hc => ?_)))
    rw [← hc] at hl
    exact late_after hx htc hpx hw4 hpc hl h2 hw hr hv hp hroot hc h1
  obtain ⟨e0, j0, y0, he0, h4⟩ := hroot
  -- its own event
  have own : ∀ {b : Access Loc Empty .thread}, (W.runs u)[j] = ⟨[[.acc b]], []⟩ → W.H.ev w = .own u (u, j) 0 (.acc b) := fun {b} hrc => by
    rcases h4 with rfl | h4
    · obtain ⟨rfl, rfl⟩ := rec_one he0 hr (by rw [hrc]); exact he0
    · exfalso
      obtain ⟨b', hb⟩ := unitOf_some h4
      obtain ⟨t', n, u', j', rc', b0, x', q1, q2, q3, -⟩ := unit_pos hb
      rw [he0] at q3; cases q3
      obtain rfl := Option.some.inj (hr.symm.trans q1)
      rw [hrc] at q2; simp at q2
  have hin : ∀ {b : Access Loc Empty .thread} {e : Nat}, W.H.ev w = .own u (u, j) 0 (.acc b) → b.fp = cword u.1 e → o / 4 = e := fun {b e} h5 h6 => by
    simp only [Exec.In, Exec.fp, h5, Ev.fp] at hl
    rw [h6] at hl; exact (mem_wd.1 hl).2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with h | h | h | h
  · obtain ⟨a1, a2, a3⟩ := at153 hj hp h
    have a4 := own a3
    obtain a5 := hin a4 rfl
    exact .inl ⟨u, j, h, rfl, a1, a5.symm, by rw [a5]; exact a4⟩
  · obtain ⟨a1, a2, a3, v, a4⟩ := count_at hj hp (.inl h)
    have a5 := hin (own a4) rfl
    exact .inr (.inl ⟨u, j, v, h, rfl, a1, a2, a5.symm, by rw [a5]; exact a3, by rw [a5]; exact own a4⟩)
  · obtain ⟨a1, a2, a3⟩ := at293 hj hp h
    have a4 := own a3
    obtain a5 := hin a4 rfl
    exact .inr (.inr (.inl ⟨u, j, _, h, rfl, a1, a5.symm, by rw [a5]; exact a4⟩))
  · obtain ⟨a1, a2, a3, v, a4⟩ := count_at hj hp (.inr h)
    have a5 := hin (own a4) rfl
    exact .inr (.inr (.inr (.inl ⟨u, j, v, h, rfl, a1, a2, a5.symm, by rw [a5]; exact a3, by rw [a5]; exact own a4⟩)))
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.count_write

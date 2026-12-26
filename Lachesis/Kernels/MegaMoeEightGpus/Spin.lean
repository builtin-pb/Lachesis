import Kernels.MegaMoeEightGpus.Wide
import Kernels.MegaMoeEightGpus.Params
import Kernels.MegaMoeEightGpus.Tm
import Proofs.Kit.Loops

/-! # The scheduler's last wait before a task of the second matrix

It waits for a queue's tickets to pass the number `12 m + 12`, `m` the tile. The tile is a ticket's fourteenth, so this number is not 0 modulo `2 ^ 32`, and the wait has a step whatever the lanes read. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

def body1 : LoopBody Nat := [(.madLo 32, 2435, [.reg 2175, .imm 12, .imm 12]), (.setp .lt 32 false, 2436, [.reg 2434, .reg 2435])]
def body2 : LoopBody Nat := [(.setp .lt 32 false, 2439, [.reg 2438, .reg 2435]), (.mov, 2297, [.imm 3072]), (.mov, 2298, [.imm 7168]), (.mov, 2299, [.imm 2]), (.mov, 2300, [.imm 0]), (.mov, 2301, [.reg 2181]), (.mov, 2302, [.reg 2175])]
theorem line3089 : line 3089 = (none, .spin (.strong .relaxed .sys) (.sp .global) 4 2434 (.disp 2146 64 0) body1 2436 true) := by rfl
theorem line3092 : line 3092 = (none, .spin (.strong .relaxed .sys) (.sp .global) 4 2438 (.disp 2147 64 0) body2 2439 true) := by rfl

theorem u1 : ∀ xs, (AluOp.setp .lt 32 false).unspec xs = none := fun _ => rfl
theorem u2 : ∀ xs, AluOp.mov.unspec xs = none := fun _ => rfl

theorem u3 : ∀ xs, (AluOp.madLo 32).unspec xs = none := fun _ => rfl
theorem gate_pos {m : Nat} (h : m < 1073741823) : 0 < (m * 12 + 12) % 2 ^ 32 % 2 ^ 32 := by
  rw [Nat.mod_mod, show (2 : Nat) ^ 32 = 4294967296 from rfl]
  rcases Nat.eq_zero_or_pos ((m * 12 + 12) % 4294967296) with h1 | h1
  · exfalso
    have h2 : 4 * 1073741824 ∣ 4 * (3 * (m + 1)) := by
      have := Nat.dvd_of_mod_eq_zero h1
      rwa [show m * 12 + 12 = 4 * (3 * (m + 1)) by ring] at this
    have h3 : 1073741824 ∣ m + 1 := Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left 30 (by decide : Nat.Coprime 2 3)) (Nat.dvd_of_mul_dvd_mul_left (by decide) h2)
    exact absurd (Nat.le_of_dvd (Nat.succ_pos m) h3) (Nat.not_le.2 (Nat.succ_lt_succ h))
  · exact h1

/-- One turn of the first wait, which reckons the number: whether the ticket read is below it. -/
theorem iter1 {e : Env Nat Loc} {s : State} {m : Nat} (h : s.regs 2175 = some m) (x : Nat) : ∃ s1, iter e s 2434 body1 x = some s1 ∧ s1.regs 2436 = some (if x % 2 ^ 32 < AluOp.apply (.madLo 32) [m, 12, 12] % 2 ^ 32 then 1 else 0) ∧ s1.regs 2435 = some (AluOp.apply (.madLo 32) [m, 12, 12]) := by
  refine ⟨_, by simp only [iter, body1, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, h, u1, u3, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_, ?_⟩
  · simp; exact op_lt 32 x _
  · simp
/-- One turn of the second, for the other queue. -/
theorem iter2 {e : Env Nat Loc} {s : State} {m1 m2 n : Nat} (r1 : s.regs 2181 = some m1) (r2 : s.regs 2175 = some m2) (r3 : s.regs 2435 = some n) (x : Nat) : ∃ s1, iter e s 2438 body2 x = some s1 ∧ s1.regs 2439 = some (if x % 2 ^ 32 < n % 2 ^ 32 then 1 else 0) ∧ ∀ y ∈ [(2297, 3072), (2298, 7168), (2299, 2), (2300, 0), (2301, m1), (2302, m2)], s1.regs y.1 = some y.2 := by
  refine ⟨_, by simp only [iter, body2, runBody, List.mapM_cons, List.mapM_nil, TState.val, TState.set, r1, r2, r3, u1, u2, op_mov, op_lt, AluOp.arity, guard, List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]; rfl, ?_, ?_⟩
  · simp; exact op_lt 32 x n
  · simp

/-- A wait on a word of the buffer has a step where 0 would keep it waiting, and leaves what a turn of its body does. -/
theorem spin_ok (h : Setup k C) {t : Thread k} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx (env k t) ρ s r s') {d p : Nat} {a : Src Nat} {body : LoopBody Nat} (hl : line s.pc = (none, .spin (.strong .relaxed .sys) (.sp .global) 4 d a body p true)) (hb : p ∈ body.map (·.2.1))
    {v : Nat} (hv : s.val (env k t) a = some v) {l : List Loc} (hby : (env k t).bytes (.sp .global) 4 4 v = some l) (hc : (Cond.loop (env k t) s d body p true).isSome)
    {P : State → Prop} (hit : ∀ x, ∃ s1, iter (env k t) s d body x = some s1 ∧ s1.regs p = some (if x % 2 ^ 32 < 1 then 1 else (s1.regs p).getD 0) ∧ P s1) : ∃ s1, s'.regs = s1.regs ∧ P s1 := by
  obtain ⟨cnd, hcl⟩ := Option.isSome_iff_exists.1 hc
  have hev : cnd.eval (.num 0) = some false := by
    obtain ⟨s1, h1, h2, -⟩ := hit 0
    rw [Cond.loop_iter hcl (by simpa using .inr (by simpa using hb)) 0, h1, Option.bind_some, h2]; rfl
  obtain ⟨q, hq⟩ : ∃ q, (Instr.spin (.strong .relaxed .sys) (.sp .global) 4 d a body p true).step (env k t) s ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ ⟨fun _ => 0, fun _ _ _ => none⟩ = some q := by
    simp only [Instr.step]
    refine bind_ex hv (bind_ex hby (bind_ex hcl (bind_ex (a := ()) ?_ ⟨_, rfl⟩)))
    rw [guard_iff]; exact ⟨by decide, hev⟩
  obtain ⟨told, pick, h⟩ := N.step_of hl (N.takes (N.valid_of hl hq))
  simp only [Instr.step] at h
  iterate 4 (replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h)
  have h := (Prod.mk.inj (Option.some.inj h)).2
  obtain ⟨s1, h1, -, h2⟩ := hit ((told.own 1).loaded 4 (pick.num 1))
  refine ⟨s1, ?_, h2⟩
  rw [← h]
  change (((iter (env k t) s d body ((told.own 1).loaded 4 (pick.num 1))).getD s).adv).regs = _
  rw [h1]; rfl

/-- A ticket's fourteenth, by the text's way. -/
def fourteenth (x : Term) : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.shr 32 false) x (.lit 1)) (.lit 2454267027)) (.lit 2)
theorem fourteenth_num (v : Nat) : v % 2 ^ 32 / 2 ^ 1 % 2 ^ 32 * (2454267027 % 2 ^ 32) / 2 ^ 32 % 2 ^ 32 / 2 ^ 2 < 1073741823 := by
  have h0 : v % 2 ^ 32 / 2 ^ 1 % 2 ^ 32 ≤ 2147483647 := by omega
  obtain ⟨u, hu⟩ : ∃ u, u = v % 2 ^ 32 / 2 ^ 1 % 2 ^ 32 := ⟨_, rfl⟩
  rw [← hu] at h0 ⊢
  rw [show (2454267027 : Nat) % 2 ^ 32 = 2454267027 from rfl]
  have h1 : u * 2454267027 / 2 ^ 32 ≤ 1227133513 := by omega
  obtain ⟨w, hw⟩ : ∃ w, w = u * 2454267027 / 2 ^ 32 := ⟨_, rfl⟩
  rw [← hw] at h1 ⊢
  clear hw hu h0
  rw [Nat.mod_eq_of_lt (by omega)]
  omega
theorem fourteenth_small {x : Term} {ρ : Valuation} : (fourteenth x).eval ρ < 1073741823 := by
  simp only [fourteenth, Term.eval, op_hi, op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), op_shr _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide)]
  generalize x.eval ρ = v
  exact fourteenth_num v
/-- Its slice: the rest, and fourteen more for the queue that the pair's `z` names. -/
def sliceT (z x : Term) : Term := .ternary (.madLo 32) (.binary (.and 32) z (.lit 1)) (.lit 14) (.binary (.sub 32) x (.binary (.mulLo 32) (fourteenth x) (.lit 14)))
/-- How many tickets there are. -/
def ticketsT : Term := .binary (.mulLo 32) (.binary (.add 32) (.var 21980) (.var 22156)) (.lit 14)
def halfT : Term := .binary (.shr 32 false) (.unary .mov (.var 3)) (.lit 1)
theorem edges : ((139936, some (.binary (.setp .ge 32 false) (.var 23724) ticketsT)) ∈ edge 2968 2995 ∧ (139938, some (.var 139425)) ∈ edge 2968 2995 ∧ (139937, some (.var 139424)) ∈ edge 2968 2995) ∧ (139936, some (.lit 1)) ∈ edge 2983 2995 ∧
    ((139938, some (fourteenth (.var 23940))) ∈ edge 2994 2995 ∧ (139937, some (sliceT (.unary (.not 32) halfT) (.var 23940))) ∈ edge 2994 2995) ∧ ((139425, some (fourteenth (.var 23724))) ∈ edge 2964 2965 ∧ (139424, some (sliceT halfT (.var 23724))) ∈ edge 2964 2965) ∧
    predT 2995 = [2968, 2983, 2994] ∧ predT 2965 = [2955, 2964] ∧ predT 2980 = [2977, 2979] ∧ headOf 3004 = 2995 ∧ headOf 2968 = 2965 ∧ headOf 2994 = 2980 ∧ headOf 2977 = 2965 ∧ headOf 2979 = 2965 ∧
    look (bankAt 2955) 2313 = some (.binary (.setp .ge 32 false) (.var 23724) ticketsT) ∧ look (bankAt 3004) 2313 = some (.var 139936) ∧
    ∃ c, look (bankAt 2968) 2323 = some (.binary (.or 1) (.binary (.setp .lt 32 false) (.var 23724) ticketsT) (.binary (.setp .lt 32 false) c (.lit 148))) ∧ c.avoids (ans 2968 0) (ans 2979 8) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, _, rfl, by decide +kernel⟩
theorem d3004 : domOk 3004 [(3005, 3093)] = true := by decide +kernel

namespace World

/-- How a thread came to a head. -/
theorem from_pred {t : Thread k} {i q : Nat} (hi : i ≤ (W.runs t).length) (hpc : W.pc t i = q) (h0 : 0 < q) (hq : q < tlen) (hc : (cutOf q).isSome) : ∃ j, i = j + 1 ∧ W.pc t j ∈ predT q := by
  have T := W.way t
  have hs := T.skip_le hi (by rw [show (W.st t i).pc = q from hpc]; exact hq)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by
    have : i ≠ 0 := by
      rintro rfl
      have := T.at_skip (by omega); rw [show skip (env k t) = 0 by omega] at this; rw [show W.pc t 0 = 0 from this] at hpc; omega
    omega⟩
  refine ⟨j, rfl, ?_⟩
  have := (T.came (i := j) (by omega) (by rw [show (W.st t (j + 1)).pc = q from hpc]; exact hq) (by rw [show (W.st t (j + 1)).pc = q from hpc]; omega)).2
  rw [show (W.st t (j + 1)).pc = q from hpc] at this
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 hc
  rw [hB] at this; exact this

/-- The numbers a second product's task is made of: the block, the tickets drawn, how many there are. -/
def basis : List Nat := [3, 23724, 23940, 21980, 22156]

/-- **A second product's task is its ticket's**: of the first ticket drawn, where that is in range, else of the second. -/
theorem second_task {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = 3092) :
    let y := fun x : Term => x.eval (W.ρ t i)
    y (.var 23724) % 2 ^ 32 < y ticketsT % 2 ^ 32 ∧ W.ρ t i 139938 = y (fourteenth (.var 23724)) ∧ W.ρ t i 139937 = y (sliceT halfT (.var 23724)) ∨
      ¬y (.var 23724) % 2 ^ 32 < y ticketsT % 2 ^ 32 ∧ W.ρ t i 139938 = y (fourteenth (.var 23940)) ∧ W.ρ t i 139937 = y (sliceT (.unary (.not 32) halfT) (.var 23940)) := by
  have T := W.way t
  obtain ⟨⟨c1, c2, c2'⟩, c3, ⟨c4, c4'⟩, ⟨c5, c5'⟩, c6, c7, c7', c8, c9, c12, c13, c14, c10, c11, c, c15, c16⟩ := edges
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom d3004 hi.le (by rw [show (W.st t i).pc = 3092 from hpc]; decide) (by rw [show (W.st t i).pc = 3092 from hpc]; decide)
  have h2 : W.pc t j = 3004 := h2
  -- the numbers from there on
  have hold : ∀ v ∈ [139938, 139937], W.ρ t i v = W.ρ t j v := fun v hv => T.hold (H := 2995) (fun q hq h => by
      have := own_head h hq
      rw [(by decide +kernel : ∀ v ∈ [139938, 139937], headOfVar v = some 2995) v hv] at this; exact (Option.some.inj this).symm) ((by decide : ∀ v ∈ [139938, 139937], 100000 ≤ v) v hv) (by omega) hi.le fun m h4 h5 h6 => by
    have := h3 m (by omega) (by omega); rw [h6] at this; cases this
  have base : ∀ v ∈ basis, W.ρ t i v = W.ρ t j v := fun v hv => by
    have key : ∀ v ∈ basis, (v = 3 ∨ ∃ K kk, v = ans K kk ∧ kk < 8 ∧ K < 3004 ∧ 0 < K) := by
      intro v hv
      simp only [basis, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨2953, 0, rfl, by decide, by decide, by decide⟩
      · exact .inr ⟨2980, 0, rfl, by decide, by decide, by decide⟩
      · exact .inr ⟨2735, 0, rfl, by decide, by decide, by decide⟩
      · exact .inr ⟨2757, 0, rfl, by decide, by decide, by decide⟩
    rcases key v hv with rfl | ⟨K, kk, rfl, h4, h5, h6⟩
    · obtain ⟨-, -, e1⟩ := T.inv hi.le
      obtain ⟨-, -, e2⟩ := T.inv (i := j) (by omega)
      rw [e1 _ (by decide), e2 _ (by decide)]
    · refine T.hold_ans h4 (by unfold len; omega) (by omega) hi.le fun m h7 h8 h9 => ?_
      by_cases hm : m = j
      · subst hm; rw [show (W.st t m).pc = 3004 from h2] at h9; omega
      · have := h3 m (by omega) (by omega)
        simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
        rw [h9] at this; omega
  have hz := (took_br (W := W) (t := t) (j := j) (by omega) h2 (show line 3004 = (some (2313, true), .bra 3093) by rfl) c11).2 fun h => by
    have := h3 (j + 1) (by omega) (by omega); rw [show (W.st t (j + 1)).pc = 3093 from h] at this; cases this
  obtain ⟨g1, g2⟩ := at_head W (i := j) (by omega) h2 (by decide) c8 (by decide)
  have hz : W.ρ t j 139936 = 0 := hz
  rw [g2 _ (.inl (by decide))] at hz
  have base1 : ∀ v ∈ basis, W.ρ t i v = W.ρ t (j - (3004 - 2995)) v := fun v hv => (base v hv).trans (g2 v (.inr ((by decide : ∀ v ∈ basis, v < ans 2995 0) v hv)))
  rw [show W.ρ t i 139938 = W.ρ t (j - (3004 - 2995)) 139938 from (hold _ (by decide)).trans (g2 _ (.inl (by decide))), show W.ρ t i 139937 = W.ρ t (j - (3004 - 2995)) 139937 from (hold _ (by decide)).trans (g2 _ (.inl (by decide)))]
  obtain ⟨j0, e0, h4⟩ := from_pred (by omega) g1 (by decide) (by decide) (by decide +kernel)
  rw [e0] at g1 hz base1 ⊢
  have low : ∀ {ρ : Valuation}, (∀ v ∈ [3, 23724, 21980, 22156], W.ρ t i v = ρ v) → ∀ x ∈ [.var 23724, ticketsT, fourteenth (.var 23724), sliceT halfT (.var 23724)], x.eval (W.ρ t i) = x.eval ρ := fun h x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [ticketsT, fourteenth, sliceT, halfT, Term.eval, h 3 (by decide), h 23724 (by decide), h 21980 (by decide), h 22156 (by decide)]
  have sub : ∀ v ∈ [3, 23724, 21980, 22156], v ∈ basis := by decide
  -- back over a head of the claim, whose block gives none of these numbers
  have step : ∀ {j p : Nat}, j < (W.runs t).length → W.pc t j = p → 2955 ≤ p → ∀ v ∈ [3, 23724, 21980, 22156], W.ρ t (j + 1) v = W.ρ t j v := fun {j p} hj h5 h6 v hv => keep_ans W hj ((by decide : ∀ v ∈ [3, 23724, 21980, 22156], v < 100000) v hv) (.inl (by
    rw [h5]; exact ((by decide : ∀ v ∈ [3, 23724, 21980, 22156], v < ans 2955 0) v hv).trans_le (by unfold ans; omega)))
  rw [c6] at h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
  rcases h4 with h4 | h4 | h4
  · left
    rw [edge_far W (by omega) h4 g1 rfl c1 (by decide +kernel)] at hz
    rw [edge_far W (by omega) h4 g1 rfl c2 (by decide), edge_far W (by omega) h4 g1 rfl c2' (by decide)]
    obtain ⟨g3, g4⟩ := at_head W (i := j0) (by omega) h4 (by decide) c9 (by decide)
    obtain ⟨j1, e1, h5⟩ := from_pred (by omega) g3 (by decide) (by decide) (by decide +kernel)
    rw [e1] at g3 g4
    have b2 : ∀ v ∈ [3, 23724, 21980, 22156], W.ρ t i v = W.ρ t j0 v := fun v hv => (base1 v (sub v hv)).trans (step (by omega) h4 (by decide) v hv)
    have b3 : ∀ v ∈ [3, 23724, 21980, 22156], W.ρ t i v = W.ρ t (j1 + 1) v := fun v hv => (b2 v hv).trans (g4 v (.inr ((by decide : ∀ v ∈ [3, 23724, 21980, 22156], v < ans 2965 0) v hv)))
    have hlt : (Term.var 23724).eval (W.ρ t i) % 2 ^ 32 < ticketsT.eval (W.ρ t i) % 2 ^ 32 := by
      rw [low b2 _ (by simp), low b2 _ (by simp)]
      have hz : AluOp.apply (.setp .ge 32 false) [(Term.var 23724).eval (W.ρ t j0), ticketsT.eval (W.ρ t j0)] = 0 := hz
      rw [op_ge] at hz; exact Nat.not_le.1 (ite01 hz)
    refine ⟨hlt, ?_⟩
    change W.ρ t j0 139425 = _ ∧ W.ρ t j0 139424 = _
    rw [g4 _ (.inl (by decide)), g4 _ (.inl (by decide))]
    rw [c7] at h5
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
    rcases h5 with h5 | h5
    · exfalso
      have b4 : ∀ v ∈ [3, 23724, 21980, 22156], W.ρ t i v = W.ρ t j1 v := fun v hv => (b3 v hv).trans (step (by omega) h5 (by decide) v hv)
      have h6 := (took_br (W := W) (t := t) (j := j1) (by omega) h5 (show line 2955 = (some (2313, true), .bra 2965) by rfl) c10).1 (by rw [g3]; decide)
      have h6 : AluOp.apply (.setp .ge 32 false) [(Term.var 23724).eval (W.ρ t j1), ticketsT.eval (W.ρ t j1)] ≠ 0 := h6
      rw [op_ge, ← low b4 _ (by simp), ← low b4 _ (by simp)] at h6
      exact absurd hlt (Nat.not_lt.2 (ite10 h6))
    · have b4 : ∀ v ∈ [3, 23724, 21980, 22156], W.ρ t i v = W.ρ t j1 v := fun v hv => (b3 v hv).trans (step (by omega) h5 (by decide) v hv)
      rw [edge_far W (by omega) h5 g3 rfl c5 (by decide +kernel), edge_far W (by omega) h5 g3 rfl c5' (by decide +kernel)]
      exact ⟨(low b4 _ (by simp)).symm, (low b4 _ (by simp)).symm⟩
  · rw [T.enters' (by omega) h4 g1 rfl c3] at hz; cases hz
  · right
    have b2 : ∀ v ∈ [3, 23724, 21980, 22156], W.ρ t i v = W.ρ t j0 v := fun v hv => (base1 v (sub v hv)).trans (step (by omega) h4 (by decide) v hv)
    have b2' : W.ρ t i 23940 = W.ρ t j0 23940 := (base1 _ (by decide)).trans (keep_ans W (by omega) (by decide) (.inl (by rw [h4]; decide)))
    obtain ⟨g3, g4⟩ := at_head W (i := j0) (by omega) h4 (by decide) c12 (by decide)
    obtain ⟨j1, e1, h5⟩ := from_pred (by omega) g3 (by decide) (by decide) (by decide +kernel)
    rw [e1] at g3 g4
    rw [c7'] at h5
    refine ⟨fun hlt => ?_, ?_, ?_⟩
    · have key : ∀ p, W.pc t j1 = p → headOf p = 2965 → 2968 < p → p ≤ 2979 → False := fun p h6 h7 h8 h9 => by
        have b4 : ∀ v ∈ [3, 23724, 21980, 22156], W.ρ t i v = W.ρ t j1 v := fun v hv => ((b2 v hv).trans (g4 v (.inr ((by decide : ∀ v ∈ [3, 23724, 21980, 22156], v < ans 2980 0) v hv)))).trans (step (by omega) h6 (by omega) v hv)
        have h10 := passed_br (W := W) (t := t) (i := j1) (p := p) (q := 2968) (r := 2323) (z := 2995) (by omega) h6 (by unfold len; omega) (by omega) h8 (by rfl) c15 (by
          have h11 : c.avoids (ans 2968 0) (ans p 8) = true := avoid_less c16 (by unfold ans; omega)
          have h12 : ans p 8 ≤ ans 2979 8 := by unfold ans; omega
          simp only [ticketsT, Term.avoids, h11, Bool.and_true, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]
          unfold ans; omega) (by decide)
        have h10 : AluOp.apply (.or 1) [AluOp.apply (.setp .lt 32 false) [(Term.var 23724).eval (W.ρ t j1), ticketsT.eval (W.ρ t j1)], AluOp.apply (.setp .lt 32 false) [c.eval (W.ρ t j1), 148]] = 0 := h10
        rw [op_or, op_lt, op_lt, ← low b4 _ (by simp), ← low b4 _ (by simp), ite_eq_left hlt] at h10
        split at h10 <;> cases h10
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with h5 | h5
      · exact key 2977 h5 c13 (by decide) (by decide)
      · exact key 2979 h5 c14 (by decide) (by decide)
    · rw [edge_far W (by omega) h4 g1 rfl c4 (by decide +kernel)]
      simp only [fourteenth, Term.eval, b2']
    · rw [edge_far W (by omega) h4 g1 rfl c4' (by decide +kernel)]
      simp only [sliceT, halfT, fourteenth, Term.eval, b2', b2 3 (by decide)]

/-- **The tile of a second product is one of so few that its numbers do not overflow**, whatever the lanes read. -/
theorem tile_small {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = 3092) : W.ρ t i 139938 < 1073741823 := by
  rcases second_task hi hpc with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> exact fourteenth_small

/-- A ticket's word, as the scheduler names it. -/
theorem ticket_at {t : Thread k} {i o : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : 118 ≤ W.pc t i ∧ W.pc t i < 6503) {b : Nat} (hb : rd (bankAt (W.pc t i)) (.disp b 64 0) = some (.disp (.binary (.add 64) (.var 1036) (.lit o)) 64 0)) (ho : o % 4 = 0 ∧ o < 64) :
    ∃ v l, (W.st t i).val (env k t) (.disp b 64 0) = some v ∧ (env k t).bytes (.sp .global) 4 4 v = some l := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have e1 := rd_ok N.win N.lt32 N.on.2 hb
  have hb := buf_at hi.le hp hpc.1 hpc.2
  obtain ⟨hB, h64, h16⟩ := buf_room W W.set.gpu
  rw [show At.size = 3699186432 from rfl] at hB h64
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl] at e1
  simp only [Term.eval, ofInt_add, op_add, hb] at e1
  rw [show ((C.buffer k.r k.r + o) % 2 ^ 64 + 0) % 2 ^ 64 = C.buffer k.r k.r + o by omega] at e1
  exact ⟨_, _, e1, W.set.glBytes t hB (a := C.buffer k.r k.r + o) (w := 4) (by omega) (by omega) (by decide) (by omega)⟩

/-- **What the scheduler has after its last wait before a task of the second matrix.** -/
theorem spin_regs {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 3092) :
    ∀ x ∈ [(2297, 3072), (2298, 7168), (2299, 2), (2300, 0), (2301, W.ρ t i 139937), (2302, W.ρ t i 139938)], (W.st t (i + 1)).regs x.1 = some x.2 := by
  have T := W.way t
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hbk : bankAt (W.st t i).pc = bankAt 3092 := congrArg bankAt hpc
  have hm := tile_small hi hpc
  -- the first wait, three lines before
  obtain ⟨g1, g2, g3, g4⟩ := T.at_ (q := 3089) hi.le hpc (by decide) (by decide +kernel) (by decide)
  have g1 : 3 ≤ i := g1
  have g2 : W.pc t (i - 3) = 3089 := g2
  have g3 : i - 3 < (W.runs t).length := g3
  have g5 := T.still' (q := 3089) hi.le hpc (by decide) (by decide +kernel) (by decide) (t := .var 139938) (by decide)
  have g5 : W.ρ t i 139938 = W.ρ t (i - 3) 139938 := g5
  have N1 := W.nx (List.getElem?_eq_getElem g3)
  have f1 : (W.st t (i - 3)).regs 2175 = some (W.ρ t (i - 3) 139938) := rd_ok N1.win N1.lt32 N1.on.2 (a := .reg 2175) (t := .var 139938) (by rw [show (W.st t (i - 3)).pc = 3089 from g2]; rfl)
  rw [← g5] at f1
  obtain ⟨n, hn⟩ : ∃ n, n = AluOp.apply (.madLo 32) [W.ρ t i 139938, 12, 12] := ⟨_, rfl⟩
  have hpos : 0 < n % 2 ^ 32 := by rw [hn, op_mad]; exact gate_pos hm
  have f2 : (W.st t (i - 3 + 1)).regs 2435 = some n := by
    obtain ⟨v, l, h1, h2⟩ := ticket_at (o := 28) (b := 2146) g3 (hp.mono (by omega)) (by omega) (by rw [g2]; rfl) (by decide)
    obtain ⟨s1, h3, h4⟩ := spin_ok W.set N1 ((congrArg line g2).trans line3089) (by decide) h1 h2 (by simp [Cond.loop, closeBody, body1, Src.reg?, TState.val, f1, Option.filter]) (P := fun s => s.regs 2435 = some n) fun x => by
      obtain ⟨s1, h1, h2, h3⟩ := iter1 (e := env k t) f1 x
      refine ⟨s1, h1, ?_, by rw [h3, hn]⟩
      rw [h2, ← hn]
      by_cases hx : x % 2 ^ 32 < 1
      · rw [ite_eq_left hx, ite_eq_left (by omega)]
      · rw [ite_eq_right hx]; rfl
    rw [h3]; exact h4
  have f3 := T.gave g3 (k := 1) (r := 2435) (by rw [show (W.st t (i - 3)).pc = 3089 from g2]; rfl) (by decide)
  rw [show (W.st t (i - 3)).pc = 3089 from g2, f2] at f3
  have f4 := T.still' (q := 3090) hi.le hpc (by decide) (by decide +kernel) (by decide) (t := .var (ans 3089 1)) (by decide)
  rw [show i - (3092 - 3090) = i - 3 + 1 by omega] at f4
  have f4 : W.ρ t i (ans 3089 1) = n := f4.trans f3
  -- the second
  have e2 : (W.st t i).regs 2181 = some (W.ρ t i 139937) := rd_ok N.win N.lt32 N.on.2 (a := .reg 2181) (t := .var 139937) (by rw [hbk]; rfl)
  have e3 : (W.st t i).regs 2175 = some (W.ρ t i 139938) := rd_ok N.win N.lt32 N.on.2 (a := .reg 2175) (t := .var 139938) (by rw [hbk]; rfl)
  have e4 : (W.st t i).regs 2435 = some n := f4 ▸ rd_ok N.win N.lt32 N.on.2 (a := .reg 2435) (t := .var (ans 3089 1)) (by rw [hbk]; rfl)
  obtain ⟨v, l, h1, h2⟩ := ticket_at (o := 32) (b := 2147) hi hp (by omega) (by rw [hpc]; rfl) (by decide)
  obtain ⟨s1, h3, h4⟩ := spin_ok W.set N ((congrArg line hpc).trans line3092) (by decide) h1 h2 (by simp [Cond.loop, closeBody, body2, Src.reg?, TState.val, e2, e3, e4, Option.filter])
    (P := fun s => ∀ y ∈ [(2297, 3072), (2298, 7168), (2299, 2), (2300, 0), (2301, W.ρ t i 139937), (2302, W.ρ t i 139938)], s.regs y.1 = some y.2) fun x => by
      obtain ⟨s1, h1, h2, h3⟩ := iter2 (e := env k t) e2 e3 e4 x
      refine ⟨s1, h1, ?_, h3⟩
      rw [h2]
      by_cases hx : x % 2 ^ 32 < 1
      · rw [ite_eq_left hx, ite_eq_left (by omega)]
      · rw [ite_eq_right hx]; rfl
  rw [h3]; exact h4
/-- The scheduler's lanes come to the wait with one task. -/
theorem same_task {t u : Thread k} {i i' : Nat} (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hpc : W.pc t i = 3092) (hpc' : W.pc u i' = 3092) (h : ∀ v ∈ basis, W.ρ t i v = W.ρ u i' v) : W.ρ t i 139938 = W.ρ u i' 139938 ∧ W.ρ t i 139937 = W.ρ u i' 139937 := by
  have ev : ∀ x ∈ [.var 23724, ticketsT, fourteenth (.var 23724), fourteenth (.var 23940), sliceT halfT (.var 23724), sliceT (.unary (.not 32) halfT) (.var 23940)], x.eval (W.ρ t i) = x.eval (W.ρ u i') := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [ticketsT, fourteenth, sliceT, halfT, Term.eval, h 3 (by decide), h 23724 (by decide), h 23940 (by decide), h 21980 (by decide), h 22156 (by decide)]
  have a := second_task hi hpc
  have b := second_task hi' hpc'
  simp only at a b
  rw [ev _ (by simp), ev ticketsT (by simp), ev (fourteenth (.var 23724)) (by simp), ev (fourteenth (.var 23940)) (by simp), ev (sliceT halfT (.var 23724)) (by simp), ev (sliceT (.unary (.not 32) halfT) (.var 23940)) (by simp)] at a
  rcases a with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases b with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
  · exact ⟨a2.trans b2.symm, a3.trans b3.symm⟩
  · exact absurd a1 b1
  · exact absurd b1 a1
  · exact ⟨a2.trans b2.symm, a3.trans b3.symm⟩
end World
end Lachesis.MegaMoeEightGpus

import Kernels.MegaMoe.Task5
import Kernels.MegaMoe.Own7
import Kernels.MegaMoe.CountR
import Kernels.MegaMoe.GateN

/-!
# The scheduler's tickets, round by round

What a lane of a scheduler hears at the four shuffles of its loop (1289, 1310, 2592, 2613) is its pair's list of tickets; it grows as `GateN.lean` has it (`Did`, `Rest`), whatever the numbers are. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv Gate

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- The lines at which a scheduler hears a ticket, for a pair at home in queue `h`: the matrix, and the queue asked. -/
def hears (h : Nat) : Nat → Option (Bool × Nat)
  | 1289 => some (false, h)
  | 1310 => some (false, 1 - h)
  | 2592 => some (true, h)
  | 2613 => some (true, 1 - h)
  | _ => none
def quiet (p : Nat) : Bool := !(Nat.beq p 1289 || Nat.beq p 1310 || Nat.beq p 2592 || Nat.beq p 2613)
theorem quiet_none {h p : Nat} (hp : quiet p = true) : hears h p = none := by
  unfold quiet at hp
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_dec, decide_eq_false_iff_not] at hp
  unfold hears; split <;> simp_all

namespace World
/-- The queue at which a block's pair is at home. -/
def home (t : Thread k) : Nat := t.1.val / 2 % 2
/-- The ticket that record `i` hears. -/
def heardT (W : World k d C) (t : Thread k) (i : Nat) : List Draw := match hears (home t) (W.pc t i) with
  | some (two, q) => [(two, q, W.ρ t (i + 1) (ans (W.pc t i) 0) % 2 ^ 32)]
  | none => []
/-- **The tickets that a scheduler's lane has heard before record `i`.** -/
def tickets (W : World k d C) (t : Thread k) : Nat → List Draw
  | 0 => []
  | i + 1 => tickets W t i ++ heardT W t i

theorem tickets_quiet {t : Thread k} {i : Nat} : ∀ n, (∀ m < n, quiet (W.pc t (i + m)) = true) → tickets W t (i + n) = tickets W t i
  | 0, _ => rfl
  | n + 1, h => by
    rw [← Nat.add_assoc, tickets, tickets_quiet n fun m hm => h m (by omega), heardT, quiet_none (h n (Nat.lt_succ_self n)), List.append_nil]

/-- What holds of a block's lines as of its head. -/
structure Back (W : World k d C) (t : Thread k) (i p q : Nat) : Prop where
  keep : ∀ v, 100000 ≤ v → W.ρ t i v = W.ρ t (i - (p - q)) v
  none : ((List.range (p + 1 - q)).all fun j => quiet (q + j)) = true → tickets W t (i + 1) = tickets W t (i - (p - q))
  one : ∀ {D two x}, hears (home t) D = some (two, x) → q ≤ D → D < p → ((List.range (p + 1 - q)).all fun j => Nat.beq (q + j) D || quiet (q + j)) = true →
    tickets W t (i + 1) = tickets W t (i - (p - q)) ++ [(two, x, W.ρ t i (ans D 0) % 2 ^ 32)]

theorem since_head {t : Thread k} {i p q : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) (hh : headOf p = q) : Back W t i p q := by
  have T := W.way t
  have hl : p < len := hpc ▸ T.pc_lt hi
  obtain ⟨h1, h2⟩ := T.stretch hi.le hpc hl
  have hqp : q ≤ p := hh ▸ headOf_le p
  rw [hh] at h1 h2
  have h3 : ∀ m ≤ p - q, W.pc t (i - (p - q) + m) = q + m := fun m hm => by
    have := h2 (p - q - m) (by omega)
    rw [show i - (p - q - m) = i - (p - q) + m by omega] at this; exact this.trans (by omega)
  refine ⟨fun v hv => ?_, fun h => ?_, fun {D two x} hD h4 h5 h => ?_⟩
  · rcases hqp.eq_or_lt with rfl | hlt
    · rw [Nat.sub_self, Nat.sub_zero]
    · exact (at_head W hi.le hpc hl hh hlt).2 v (.inl hv)
  · have := tickets_quiet (W := W) (t := t) (i := i - (p - q)) (p + 1 - q) fun m hm => by
      rw [h3 m (by omega)]; exact List.all_eq_true.1 h m (List.mem_range.2 hm)
    rwa [show i - (p - q) + (p + 1 - q) = i + 1 by omega] at this
  · have hq : ∀ m ≤ p - q, q + m ≠ D → quiet (q + m) = true := fun m hm hne => by
      have := List.all_eq_true.1 h m (List.mem_range.2 (by omega))
      rwa [beq_dec, decide_eq_false hne, Bool.false_or] at this
    have e1 := tickets_quiet (W := W) (t := t) (i := i - (p - q)) (D - q) fun m hm => by
      rw [h3 m (by omega)]; exact hq m (by omega) (by omega)
    have e2 := tickets_quiet (W := W) (t := t) (i := i - (p - q) + (D - q) + 1) (p - D) fun m hm => by
      rw [show i - (p - q) + (D - q) + 1 + m = i - (p - q) + (D - q + 1 + m) by omega, h3 _ (by omega)]; exact hq _ (by omega) (by omega)
    have hpD : W.pc t (i - (p - q) + (D - q)) = D := (h3 _ (by omega)).trans (by omega)
    have e4 : tickets W t (i - (p - q) + (D - q) + 1) = tickets W t (i - (p - q) + (D - q)) ++ heardT W t (i - (p - q) + (D - q)) := rfl
    rw [show i - (p - q) + (D - q) + 1 + (p - D) = i + 1 by omega, e4, e1, heardT, hpD, hD] at e2
    rw [e2]
    have e3 := T.still' (q := D + 1) hi.le hpc hl (by omega) (by omega) (t := .var (ans D 0)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
    rw [show i - (p - (D + 1)) = i - (p - q) + (D - q) + 1 by omega] at e3
    change W.ρ t i (ans D 0) = W.ρ t _ (ans D 0) at e3
    rw [e3]

/-- A line that a thread of role `j` comes from. -/
theorem came_role {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hl : W.pc t (i + 1) < len) : W.pc t i ∈ predR (2 * wp t + rk t) (W.pc t (i + 1)) := by
  have T := W.way t
  refine List.mem_filter.2 ⟨(T.came hi hl).2, ?_⟩
  rw [Bool.or_eq_true, blt_dec, decide_eq_true_eq]
  by_cases h24 : W.pc t i < 24
  · exact .inl h24
  · right
    have hf := fit (W := W) (t := t) (i := i) hi.le (hp.mono (by omega)) (by omega)
    rw [Bool.and_eq_true]
    refine ⟨hf.2 (T.pc_lt hi), ?_⟩
    have hr2 : rk t < 2 := Nat.mod_lt _ (by decide)
    exact T.may_go hi (by rw [hf.1.base 0 rfl]; change rk t = _; omega) (by rw [hf.1.base 284 rfl]; change wp t = _; omega)

/-! ## The number of blocks -/

theorem _root_.Lachesis.MegaMoe.fold_exact : ∀ (l : List Nat) (a : Nat), a + l.sum < 2 ^ 32 → l.foldl (fun a y => AluOp.apply (.add 32) [a, y]) a = a + l.sum
  | [], a, _ => by simp
  | x :: l, a, h => by
    rw [List.sum_cons] at h
    rw [List.foldl_cons, List.sum_cons, op_add, Nat.mod_eq_of_lt (by omega), fold_exact l _ (by omega)]; omega

/-- **The number of blocks that a scheduler goes by is right.** -/
theorem blocks_is (TN : Lanes W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : within [(1214, 1367), (2580, 2700)] (W.pc t i) = true) : W.ρ t i 9804 = sumTo N 32 := by
  have T := W.way t
  obtain ⟨j, hj, hpc, hs⟩ := T.since_dom d1213 hi.le hr (T.pc_lt hi)
  have hpc : W.pc t j = 1213 := hpc
  have hjl : j < (W.runs t).length := by omega
  have h0 : W.ρ t i 9804 = W.ρ t (j + 1) 9804 := T.hold_ans (K := 1213) (k := 0) (by decide) (by decide) hj hi.le fun m h1 h2 h3 => by
    have := hs m (by omega) (by omega); rw [h3] at this; cases this
  rw [h0, ans_is W hjl (by decide) (by rw [hpc]; decide), hpc, line1213.1]
  obtain ⟨ins, g1, g2⟩ := sum_all hjl (hp.mono hj.le) (hp j hj) (by rw [hpc]; exact line1213.1) (by rw [hpc]; exact line1213.2)
  change ((W.st t (j + 1)).regs 903).getD 0 = _
  rw [g1, Option.getD_some]
  have hB := sum_blk TN.small
  have g3 : ∀ q : Fin 32, (ins q).map (·.arg) = some (blk (nOf N q.val)) := fun q => by
    obtain ⟨n, ⟨u, i', -, -, d3, d4, d5, -, d7, d8⟩, d9⟩ := g2 q
    have hq := sumTo_mono N (show q.val + 1 ≤ 32 from q.isLt)
    have : sumTo N (q.val + 1) = sumTo N q.val + blk (nOf N q.val) := rfl
    rw [d9, d8, blk_eval, knows_n TN d4 d5 (by rw [d7, hpc]; decide), d3, Nat.mod_eq_of_lt (by omega)]
  have g4 : ((List.finRange 32).filterMap fun k => (ins k).map (·.arg)).sum = sumTo N 32 := by
    rw [show (fun k => (ins k).map (·.arg)) = fun q : Fin 32 => some (blk (nOf N q.val)) from funext g3, show (fun q : Fin 32 => some (blk (nOf N q.val))) = some ∘ fun q : Fin 32 => blk (nOf N q.val) from rfl, List.filterMap_eq_map,
      show (fun q : Fin 32 => blk (nOf N q.val)) = (fun q => blk (nOf N q)) ∘ Fin.val from rfl, ← List.map_map, show (List.finRange 32).map Fin.val = List.range 32 by decide, sum_list _ (sumTo N) rfl fun _ => rfl]
  unfold reduxOf
  refine (fold_exact _ _ ?_).trans ?_
  · change 0 + _ < _; rw [g4]; omega
  · change 0 + _ = _; rw [g4, Nat.zero_add]
end World

/-! ## The warm-up's rounds -/

def waves : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.shr 32 false) (.binary (.add 32) (.binary (.shl 32) (.var 9804) (.lit 4)) (.lit 73)) (.lit 1)) (.lit 3714566311)) (.lit 5)
def fewer : Term := .binary (.min 32 false) (.var 119456) waves
theorem lines_w : (line 1240 = (none, .alu .selp 927 [.reg 926, .reg 919, .reg 923]) ∧ line 1242 = (none, .alu .selp 929 [.reg 928, .reg 919, .reg 920]) ∧ line 1227 = (none, .alu (.add 32) 908 [.reg 914, .imm 1])) ∧
    [Src.reg 926, .reg 919, .reg 923].mapM (rd (bankAt 1240)) = some [.binary (.max 32 false) fewer (.binary (.min 32 false) (.binary (.add 32) waves (.lit 4294967295)) (.lit 3)), fewer, .binary (.setp .lt 32 false) (.var 9804) (.lit 89)] ∧
    [Src.reg 928, .reg 919, .reg 920].mapM (rd (bankAt 1242)) = some [.ternary .selp (.var 10020) fewer (.binary (.setp .le 32 false) waves (.binary (.add 32) (.var 119456) (.lit 2))), fewer, .binary (.setp .gt 32 false) (.binary (.add 32) (.binary (.shl 32) (.var 9804) (.lit 4)) (.lit 73)) (.lit 147)] := by decide +kernel

/-- The rounds before the last test (line 1228). -/
def pre74 (B : Nat) : Nat := if B ≤ 17 then 3 else (8 * B + 81) / 74 + 1
def nums (B s : Nat) : Valuation := fun v => if v = 9804 then B else if v = 119456 then s else 0
def quot74 : Term := .binary (.add 32) (.binary (.mulHi 32 true) (.binary (.add 32) (.binary (.add 32) (.binary (.shl 32) (.var 9804) (.lit 3)) (.lit 4294967288)) (.lit 89)) (.lit 3714566311)) (.binary (.add 32) (.binary (.add 32) (.binary (.shl 32) (.var 9804) (.lit 3)) (.lit 4294967288)) (.lit 89))
def pre74T : Term := .binary (.add 32) (.binary (.add 32) (.binary (.shr 32 true) quot74 (.lit 6)) (.binary (.shr 32 false) quot74 (.lit 31))) (.lit 1)
def fewT : Term := .binary (.setp .lt 32 true) (.binary (.add 32) (.binary (.shl 32) (.var 9804) (.lit 3)) (.lit 4294967288)) (.lit 133)
theorem rounds_num : ∀ B < 89, (fewT.eval (nums B 0) = 0 → pre74T.eval (nums B 0) = pre74 B) ∧ (fewT.eval (nums B 0) ≠ 0 → 3 = pre74 B) ∧
    (AluOp.apply .selp [AluOp.apply .selp [AluOp.apply .selp [(Term.binary (.max 32 false) fewer (.binary (.min 32 false) (.binary (.add 32) waves (.lit 4294967295)) (.lit 3))).eval (nums B (pre74 B)), fewer.eval (nums B (pre74 B)), (Term.binary (.setp .lt 32 false) (.var 9804) (.lit 89)).eval (nums B (pre74 B))],
      fewer.eval (nums B (pre74 B)), (Term.binary (.setp .le 32 false) waves (.binary (.add 32) (.var 119456) (.lit 2))).eval (nums B (pre74 B))], fewer.eval (nums B (pre74 B)), (Term.binary (.setp .gt 32 false) (.binary (.add 32) (.binary (.shl 32) (.var 9804) (.lit 4)) (.lit 73)) (.lit 147)).eval (nums B (pre74 B))]) = warm B := by decide +kernel
theorem base_edges : predT 1228 = [1220, 1227] ∧ (119456, some (Term.lit 3)) ∈ edge 1220 1228 ∧ (119456, some (Term.var 9916)) ∈ edge 1227 1228 ∧ line 1220 = (some (907, true), .bra 1228) ∧ look (bankAt 1220) 907 = some fewT ∧
    [Src.reg 914, .imm 1].mapM (rd (bankAt 1227)) = some [.binary (.add 32) (.binary (.shr 32 true) quot74 (.lit 6)) (.binary (.shr 32 false) quot74 (.lit 31)), .lit 1] ∧ headOf 1220 = 1201 ∧ headOf 1227 = 1201 := by decide +kernel

namespace World
/-- What arithmetic gave, of its operands' terms. -/
theorem alu_at {t : Thread k} {i p x : Nat} {o : AluOp} {xs : List (Src Nat)} {ts : List Term} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) (hl : line p = (none, .alu o x xs)) (ho : detOp o = true) (hx : xs.mapM (rd (bankAt p)) = some ts) (hp : p < len) :
    W.ρ t (i + 1) (ans p 0) = o.apply (ts.map (Term.eval (W.ρ t i))) := by
  obtain ⟨ts', h1, h2⟩ := (W.nx (List.getElem?_eq_getElem hi)).alu ((congrArg line hpc).trans hl) ho
  rw [show (W.st t i).pc = p from hpc, hx] at h1
  cases h1
  rw [ans_is W hi (by unfold ans; unfold len at hp; omega) (by rw [hpc]; unfold ans; omega), hpc, hl, Nat.sub_self]
  change ((W.st t (i + 1)).regs x).getD 0 = _
  rw [h2]; rfl

/-- **The rounds of the warm-up are as many as they should be.** -/
theorem warm_is (TN : Lanes W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 1263) : W.ρ t i 10036 = warm (sumTo N 32) := by
  have T := W.way t
  have hB := sum_blk TN.small
  obtain ⟨m1, m2⟩ := at_head W (q := 1228) hi.le hpc (by decide) (by decide +kernel) (by decide)
  obtain ⟨m, hm⟩ : ∃ m, i - (1263 - 1228) = m + 1 := by
    cases h : i - (1263 - 1228) with
    | zero => rw [h] at m1; exact absurd (T.pc0.symm.trans m1) (by decide)
    | succ m => exact ⟨m, rfl⟩
  rw [hm] at m1 m2
  have hmi : m < i := by omega
  have hml : m < (W.runs t).length := by omega
  have hpr := came_from W hml m1 (by decide) (by decide +kernel)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := base_edges
  rw [p1] at hpr
  have sB : ∀ {j}, j ≤ i → within [(1214, 1367), (2580, 2700)] (W.pc t j) = true → W.ρ t j 9804 = sumTo N 32 := fun hj hr => blocks_is TN (by omega) (hp.mono hj) hr
  generalize hBB : sumTo N 32 = B at *
  obtain ⟨n1, n2, n3⟩ := rounds_num B (by omega)
  have h1 : W.ρ t (m + 1) 119456 = pre74 B := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with h | h
    · rw [edge_far W hml h m1 rfl p2 rfl]
      have hc := (took_br hml h p4 p5).1 (by rw [m1]; decide)
      have e : fewT.eval (W.ρ t m) = fewT.eval (nums B 0) := by
        have := sB hmi.le (by rw [h]; decide)
        rw [← this]; rfl
      exact n2 (e ▸ hc)
    · rw [T.enters' hml h m1 rfl p3, show (Term.var 9916).eval (bump 1227 (W.st t (m + 1)) (W.ρ t m)) = W.ρ t (m + 1) 9916 by rw [ans_is W hml (by decide) (by rw [h]; decide), h]; rfl]
      have hc := T.passed1 (i := m) (p := 1227) (q := 1220) (r := 907) (u := 1228) hml.le h (by decide) (by rw [p8]; decide) (by decide) p4 p5 (by decide)
      have h9 := sB hmi.le (by rw [h]; decide)
      have e : fewT.eval (W.ρ t m) = fewT.eval (nums B 0) := by rw [← h9]; rfl
      have e2 := alu_at hml h lines_w.1.2.2 rfl p6 (by decide)
      rw [show ans 1227 0 = 9916 from rfl] at e2
      rw [e2, ← n1 (e ▸ hc), ← h9]; rfl
  obtain ⟨⟨l1, l2, -⟩, l3, l4⟩ := lines_w
  have at' : ∀ q, 1228 ≤ q → q < 1263 → W.pc t (i - (1263 - q)) = q ∧ i - (1263 - q) < i ∧ W.ρ t (i - (1263 - q)) 119456 = pre74 B ∧ W.ρ t (i - (1263 - q)) 9804 = B := fun q h2 h3 => by
    obtain ⟨g1, g2, g3, g4⟩ := T.at_ (q := q) hi.le hpc (by decide) (by rw [show headOf 1263 = 1228 by decide +kernel]; exact h2) h3
    refine ⟨g2, by omega, ?_, sB (by omega) (by rw [show W.pc t _ = q from g2]; simp only [within, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega)⟩
    rw [← h1, ← m2 _ (.inl (by decide))]
    rcases h2.eq_or_lt with rfl | h2
    · rw [hm, m2 _ (.inl (by decide))]
    · have := (at_head W (i := i - (1263 - q)) (by omega) g2 (by unfold len; omega) (q := 1228) (by interval_cases q <;> decide +kernel) h2).2 119456 (.inl (by decide))
      rw [this, m2 _ (.inl (by decide)), ← hm]; congr 1; omega
  obtain ⟨a1, a2, a3, a4⟩ := at' 1240 (by decide) (by decide)
  obtain ⟨b1, b2, b3, b4⟩ := at' 1242 (by decide) (by decide)
  have e1 := alu_at (by omega) a1 l1 rfl l3 (by decide)
  have e2 := alu_at (by omega) b1 l2 rfl l4 (by decide)
  have e3 := T.still' (q := 1243) hi.le hpc (by decide) (by decide +kernel) (by decide) (t := .var 10036) (by decide)
  change W.ρ t i 10036 = W.ρ t _ 10036 at e3
  have e4 := T.still' (i := i - (1263 - 1242)) (q := 1241) (p := 1242) (by omega) b1 (by decide) (by decide +kernel) (by decide) (t := .var 10020) (by decide)
  change W.ρ t _ 10020 = W.ρ t _ 10020 at e4
  rw [show i - (1263 - 1242) - (1242 - 1241) = i - (1263 - 1240) + 1 by omega] at e4
  rw [show i - (1263 - 1243) = i - (1263 - 1242) + 1 by omega] at e3
  rw [e3, show (10036 : Nat) = ans 1242 0 from rfl, e2]
  simp only [List.map_cons, List.map_nil]
  rw [show (Term.ternary .selp (.var 10020) fewer (.binary (.setp .le 32 false) waves (.binary (.add 32) (.var 119456) (.lit 2)))).eval (W.ρ t (i - (1263 - 1242))) = AluOp.apply .selp [W.ρ t (i - (1263 - 1242)) 10020, fewer.eval (W.ρ t (i - (1263 - 1242))), (Term.binary (.setp .le 32 false) waves (.binary (.add 32) (.var 119456) (.lit 2))).eval (W.ρ t (i - (1263 - 1242)))] from rfl, e4,
    show (10020 : Nat) = ans 1240 0 from rfl, e1, ← n3]
  simp only [List.map_cons, List.map_nil]
  have key : ∀ {ρ : Valuation}, ρ 119456 = pre74 B → ρ 9804 = B → ∀ tm ∈ [Term.binary (.max 32 false) fewer (.binary (.min 32 false) (.binary (.add 32) waves (.lit 4294967295)) (.lit 3)), fewer, .binary (.setp .lt 32 false) (.var 9804) (.lit 89), .binary (.setp .le 32 false) waves (.binary (.add 32) (.var 119456) (.lit 2)), .binary (.setp .gt 32 false) (.binary (.add 32) (.binary (.shl 32) (.var 9804) (.lit 4)) (.lit 73)) (.lit 147)], tm.eval ρ = tm.eval (nums B (pre74 B)) := fun {ρ} h1 h2 tm htm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htm
    generalize hs : pre74 B = s at *
    subst h1 h2
    rcases htm with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [key a3 a4 _ (.head _), key a3 a4 _ (.tail _ (.head _)), key a3 a4 _ (.tail _ (.tail _ (.head _))), key b3 b4 _ (.tail _ (.head _)), key b3 b4 _ (.tail _ (.tail _ (.tail _ (.head _)))), key b3 b4 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))]
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.warm_is
#print axioms Lachesis.MegaMoe.World.since_head

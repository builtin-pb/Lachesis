import Kernels.MegaMoeEightGpus.Pick

/-! # The four look-ups -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- A look-up: its first shuffle; the first expert of its lanes; the number of the rows, the line of a full block's rows; the number of the ticket's block; the line that gives the blocks before (or 0); the vote, the jump if nobody has the block, the first of the three lines that tell; its head, the next one. -/
structure Lk where
  s : Nat
  d : Nat
  v : Nat
  kk : Nat
  b : Nat
  pre : Nat
  V : Nat
  br : Nat
  X : Nat
  hd : Nat
  q : Nat
def look1 : Lk := ⟨2856, 0, 136608, 2730, 138146, 0, 2877, 2882, 2889, 2850, 2892⟩
def look2 : Lk := ⟨2899, 32, 136864, 2752, 138146, 2898, 2921, 2923, 2930, 2892, 2933⟩
def look3 : Lk := ⟨3011, 0, 136608, 2730, 139938, 0, 3032, 3037, 3044, 3005, 3047⟩
def look4 : Lk := ⟨3054, 32, 136864, 2752, 139938, 3053, 3076, 3078, 3085, 3047, 3088⟩
def Lk.top (L : Lk) : Term := if L.d = 0 then .var (ans (L.s + 14) 0) else .binary (.add 32) (.var (ans (L.s + 14) 0)) (.var (ans L.pre 0))
def Lk.me (L : Lk) : Term := if L.d = 0 then .var 2 else .binary (.add 32) (.var 2) (.lit 32)
/-- The blocks before the lane's expert. -/
def Lk.low (L : Lk) : Term := .binary (.sub 32) L.top (blkT L.v)
def Lk.off (L : Lk) : Term := .binary (.sub 32) (.var L.b) L.low
def Lk.vote (L : Lk) : Term := .binary (.and 1) (.binary (.setp .lt 32 false) L.me (.lit 48)) (.binary (.and 1) (.binary (.setp .lt 32 false) (.var L.b) L.top) (.binary (.setp .ge 32 false) (.var L.b) L.low))
def Lk.lane (L : Lk) : Term := .unary (.bfind 32 false true) (.unary (.brev 32) (.var (ans L.V 0)))
def Lk.tall (L : Lk) : Term := .binary (.min 32 false) (.binary (.sub 32) (.var L.v) (.binary (.mulLo 32) (perA L.kk) L.off)) (perA L.kk)
/-- The sums over the last `2 ^ m` lanes, from line `s` on. -/
def levT (s v : Nat) : Nat → Term
  | 0 => blkT v
  | m + 1 => .binary (.add 32) (.ternary .selp (.lit 0) (.var (ans (s + 3 * m) 0)) (match m with | 0 => .binary (.setp .eq 32 false) (.var 2) (.lit 0) | _ => .binary (.setp .lt 32 false) (.var 2) (.lit (2 ^ m)))) (levT s v m)

def srcAt (p : Nat) (a : Src Nat) (t : Term) : Bool := (rd (bankAt p) a).any fun u => sameT (strip u) t
def upOk (s v m : Nat) : Bool := match line (s + 3 * m) with
  | (none, .shfl .up x p a (.imm dd) (.imm 0) _) => !Nat.beq x p && Nat.beq dd (2 ^ m) && srcAt (s + 3 * m) a (levT s v m)
  | _ => false
def idxOk (p : Nat) (t l : Term) : Bool := match line p with
  | (none, .shfl .idx x p' a b (.imm 31) _) => !Nat.beq x p' && srcAt p a t && srcAt p b l
  | _ => false
def Lk.ok (L : Lk) : Bool := (List.range 5).all (upOk L.s L.v) && ((raw (L.s + 14)).any fun u => sameT (strip u) (levT L.s L.v 5)) && (match line L.V with | (none, .vote .ballot _ a false _) => srcAt L.V a L.vote | _ => false) &&
  idxOk L.X L.me L.lane && idxOk (L.X + 1) L.off L.lane && idxOk (L.X + 2) L.tall L.lane && brOk L.br L.q (.binary (.setp .eq 32 false) (.var (ans L.V 0)) (.lit 0)) &&
  (List.range (L.q - L.hd)).all (fun j => Nat.beq (headOf (L.hd + j)) L.hd) && decide (predT L.q = [L.br, L.X + 2]) && (cutOf L.q).isSome && (Nat.beq L.d 0 || idxOk L.pre (.var (ans (L.pre - 28) 0)) (.lit 31))
def looks : List Lk := [look1, look2, look3, look4]
theorem look_ok : ∀ L ∈ looks, L.ok = true := by decide +kernel
theorem look_in : ∀ L ∈ looks, (2723 ≤ L.hd ∧ L.hd < L.s ∧ L.s + 14 < L.V ∧ L.V < L.br ∧ L.br < L.X ∧ L.X + 2 < L.q ∧ L.q < 3245 ∧ 100000 ≤ L.b) ∧ (L.d = 0 ∧ L.v = 136608 ∧ L.kk = 2730 ∨ L.d = 32 ∧ L.v = 136864 ∧ L.kk = 2752 ∧ 2745 ≤ L.hd ∧ L.hd < L.pre ∧ L.pre < L.s ∧ L.pre ≠ 0) := by decide
/-- What the text says of a look-up. -/
structure LkText (L : Lk) : Prop where
  ups : ∀ m < 5, ∃ x p a m', line (L.s + 3 * m) = (none, .shfl .up x p a (.imm (2 ^ m)) (.imm 0) m') ∧ x ≠ p ∧ ∃ ta, rd (bankAt (L.s + 3 * m)) a = some ta ∧ ∀ ρ, ta.eval ρ = (levT L.s L.v m).eval ρ
  tot : ∃ ta, raw (L.s + 14) = some ta ∧ ∀ ρ, ta.eval ρ = (levT L.s L.v 5).eval ρ
  vote : ∃ x a m, line L.V = (none, .vote .ballot x a false m) ∧ ∃ ta, rd (bankAt L.V) a = some ta ∧ ∀ ρ, ta.eval ρ = L.vote.eval ρ
  tells : ∀ n t, (n, t) ∈ [(L.X, L.me), (L.X + 1, L.off), (L.X + 2, L.tall)] → ∃ x p a b m, line n = (none, .shfl .idx x p a b (.imm 31) m) ∧ x ≠ p ∧ ∃ ta tb, rd (bankAt n) a = some ta ∧ rd (bankAt n) b = some tb ∧ (∀ ρ, ta.eval ρ = t.eval ρ) ∧ ∀ ρ, tb.eval ρ = L.lane.eval ρ
  jump : brOk L.br L.q (.binary (.setp .eq 32 false) (.var (ans L.V 0)) (.lit 0)) = true
  heads : ∀ p, L.hd ≤ p → p < L.q → headOf p = L.hd
  preds : predT L.q = [L.br, L.X + 2] ∧ (cutOf L.q).isSome = true
  before : L.d ≠ 0 → ∃ x p a b m, line L.pre = (none, .shfl .idx x p a b (.imm 31) m) ∧ x ≠ p ∧ ∃ ta tb, rd (bankAt L.pre) a = some ta ∧ rd (bankAt L.pre) b = some tb ∧ (∀ ρ, ta.eval ρ = ρ (ans (L.pre - 28) 0)) ∧ ∀ ρ, tb.eval ρ = 31
theorem srcAt_is {p : Nat} {a : Src Nat} {t : Term} (h : srcAt p a t = true) : ∃ ta, rd (bankAt p) a = some ta ∧ ∀ ρ, ta.eval ρ = t.eval ρ := by
  obtain ⟨u, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  exact ⟨u, h1, fun ρ => by rw [← sameT_eq h2, strip_eval]⟩
theorem idxOk_is {n : Nat} {t l : Term} (h : idxOk n t l = true) : ∃ x p a b m, line n = (none, .shfl .idx x p a b (.imm 31) m) ∧ x ≠ p ∧ ∃ ta tb, rd (bankAt n) a = some ta ∧ rd (bankAt n) b = some tb ∧ (∀ ρ, ta.eval ρ = t.eval ρ) ∧ ∀ ρ, tb.eval ρ = l.eval ρ := by
  unfold idxOk at h; split at h
  · rename_i x p a b m hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨ta, a1, a2⟩ := srcAt_is h2
    obtain ⟨tb, b1, b2⟩ := srcAt_is h3
    exact ⟨x, p, a, b, m, hl, h1, ta, tb, a1, b1, a2, b2⟩
  · cases h
theorem look_text {L : Lk} (h : L ∈ looks) : LkText L := by
  have h0 := look_ok L h
  have hin := (look_in L h).1
  unfold Lk.ok at h0
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h0
  refine ⟨fun m hm => ?_, ?_, ?_, fun n t hn => ?_, h7, fun p a b => ?_, ⟨of_decide_eq_true h9, h10⟩, fun hd => ?_⟩
  · have := List.all_eq_true.1 h1 m (List.mem_range.2 hm)
    unfold upOk at this; split at this
    · rename_i x p a dd m' hl
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_dec, decide_eq_true_eq, decide_eq_false_iff_not] at this
      obtain ⟨⟨a1, rfl⟩, a3⟩ := this
      exact ⟨x, p, a, m', hl, a1, srcAt_is a3⟩
    · cases this
  · obtain ⟨u, a1, a2⟩ := (Option.any_eq_true _ _).1 h2
    exact ⟨u, a1, fun ρ => by rw [← sameT_eq a2, strip_eval]⟩
  · split at h3
    · rename_i x a m hl; exact ⟨x, a, m, hl, srcAt_is h3⟩
    · cases h3
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hn
    rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [idxOk_is h4, idxOk_is h5, idxOk_is h6]
  · have := List.all_eq_true.1 h8 (p - L.hd) (List.mem_range.2 (by omega))
    rw [show L.hd + (p - L.hd) = p by omega] at this; exact Nat.eq_of_beq_eq_true this
  · rw [Bool.or_eq_true] at h11
    exact idxOk_is (h11.resolve_left fun h => hd (Nat.eq_of_beq_eq_true h))

/-! ## The sums -/

/-- The blocks of the experts of the last `2 ^ m` lanes up to `l`, of those from `d` on. -/
def lev (N : Nat → Nat) (d m l : Nat) : Nat := off N (d + (l + 1)) - off N (d + (l + 1 - 2 ^ m))
theorem lev_succ (N : Nat → Nat) (d m l : Nat) : lev N d (m + 1) l = (if l < 2 ^ m then 0 else lev N d m (l - 2 ^ m)) + lev N d m l := by
  unfold lev
  rw [Nat.pow_succ]
  have h4 := Nat.two_pow_pos m
  generalize 2 ^ m = c at *
  have h1 := off_mono (N := N) (show d + (l + 1 - c) ≤ d + (l + 1) by omega)
  have h2 := off_mono (N := N) (show d + (l + 1 - c * 2) ≤ d + (l + 1 - c) by omega)
  split
  · rw [show l + 1 - c * 2 = 0 by omega, show l + 1 - c = 0 by omega]; omega
  · rw [show l - c + 1 = l + 1 - c by omega, show l + 1 - c - c = l + 1 - c * 2 by omega]; omega
theorem lev_zero (N : Nat → Nat) (d l : Nat) : lev N d 0 l = blk (N (d + l)) := by
  unfold lev; rw [show l + 1 - 2 ^ 0 = l by simp, ← Nat.add_assoc, off_succ]; omega
theorem lev_five (N : Nat → Nat) (d : Nat) {l : Nat} (h : l < 32) : lev N d 5 l = off N (d + (l + 1)) - off N d := by
  unfold lev; rw [show d + (l + 1 - 2 ^ 5) = d by omega]
theorem off_top (h : Setup k C) (m : Nat) : off (rowsX k C) m ≤ 559 := by
  refine le_trans ?_ (expert_few h)
  rw [← offX_all k C m]; exact off_mono (by omega)

namespace World
variable {L : Lk}
/-- What a lane knows of its expert in a look-up. -/
theorem knows (S : Sums W) (h : L ∈ looks) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h1 : L.hd ≤ W.pc t i) (h2 : W.pc t i < 3245) : W.ρ t i L.v = rowsX k C (L.d + ln t) := by
  obtain ⟨⟨a1, -⟩, a2⟩ := look_in L h
  rcases a2 with ⟨d0, v0, -⟩ | ⟨d0, v0, -, b1, -⟩
  · rw [d0, v0, Nat.zero_add]; exact knows1 S hi hp (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega)
  · rw [d0, v0]; exact knows2 S hi hp (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega)

theorem level (S : Sums W) (h : L ∈ looks) : ∀ m ≤ 5, ∀ (u : Thread k) (j : Nat), j < (W.runs u).length → W.Past u j → L.s + 3 * m ≤ W.pc u j + 2 → L.s ≤ W.pc u j → W.pc u j < L.q → (levT L.s L.v m).eval (W.ρ u j) = lev (rowsX k C) L.d m (ln u) := by
  have X := look_text h
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, -⟩ := look_in L h
  intro m
  induction m with
  | zero =>
    intro _ u j hj hp _ h1 h2
    change (blkT L.v).eval (W.ρ u j) = _
    rw [blkT_eval (knows S h hj.le hp (by omega) (by omega)) (rowsX_le W.set _), lev_zero]
  | succ m ih =>
    intro hm u j hj hp h0 h1 h2
    have IH := ih (by omega)
    obtain ⟨x, p, a, m', hl, hxp, ta, hrd, hta⟩ := X.ups m (by omega)
    obtain ⟨a1, a2, a3, a4⟩ := ans_seen W hj rfl (q := L.s + 3 * m) (by rw [X.heads _ (by omega) h2]; omega) (by omega)
    generalize j - (W.pc u j - (L.s + 3 * m)) = i0 at a1 a2 a3 a4
    have hln := ln_lt u
    have h2m : 2 ^ m < 32 := by have : 2 ^ m ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega); omega
    obtain ⟨n, ⟨u', i', -, -, b3, b4, b5, -, b7, b8⟩, hreg⟩ := shfl_up a1 (hp.mono a2.le) (hp i0 a2) h2m (by rw [a3]; exact hl) hxp (by rw [a3]; exact hrd)
    have b9 := IH u' i' b4 b5 (by rw [b7, a3]; omega) (by rw [b7, a3]; omega) (by rw [b7, a3]; omega)
    have hlt : ∀ m l, lev (rowsX k C) L.d m l < 2 ^ 32 := fun m l => by have := off_top W.set (L.d + (l + 1)); unfold lev; omega
    have hv : W.ρ u j (ans (L.s + 3 * m) 0) = lev (rowsX k C) L.d m (if 2 ^ m ≤ ln u then ln u - 2 ^ m else ln u) := by
      rw [a4 0 (by decide), hl]
      change ((W.st u (i0 + 1)).regs x).getD 0 = _
      rw [hreg, b8, hta, b9, b3, Option.getD_some, Nat.mod_eq_of_lt (hlt _ _)]
    have hc : (match m with | 0 => Term.binary (.setp .eq 32 false) (.var 2) (.lit 0) | _ => Term.binary (.setp .lt 32 false) (.var 2) (.lit (2 ^ m))).eval (W.ρ u j) = if ln u < 2 ^ m then 1 else 0 := by
      have hn : W.ρ u j 2 = ln u := ln_num hj.le
      cases m with
      | zero => simp only [Term.eval, hn, op_eq, Nat.pow_zero, Nat.lt_one_iff, Nat.zero_mod, Nat.mod_eq_of_lt (show ln u < 2 ^ 32 by omega)]
      | succ m => simp only [Term.eval, hn, op_lt, Nat.mod_eq_of_lt (show ln u < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show 2 ^ (m + 1) < 2 ^ 32 by omega)]
    have e1 : (levT L.s L.v (m + 1)).eval (W.ρ u j) = AluOp.apply (.add 32) [AluOp.apply .selp [0, W.ρ u j (ans (L.s + 3 * m) 0), (match m with | 0 => Term.binary (.setp .eq 32 false) (.var 2) (.lit 0) | _ => Term.binary (.setp .lt 32 false) (.var 2) (.lit (2 ^ m))).eval (W.ρ u j)], (levT L.s L.v m).eval (W.ρ u j)] := rfl
    rw [e1, hc, hv, IH u j hj hp (by omega) h1 h2, op_add, op_sel, lev_succ]
    have hz := hlt (m + 1) (ln u)
    rw [lev_succ] at hz
    by_cases hc : ln u < 2 ^ m
    · rw [ite_eq_left hc] at hz ⊢
      rw [ite_eq_left hc, ite_eq_right (by decide)]
      exact Nat.mod_eq_of_lt hz
    · rw [ite_eq_right hc] at hz ⊢
      rw [ite_eq_right hc, ite_eq_left rfl, ite_eq_left (by omega)]
      exact Nat.mod_eq_of_lt hz

/-- **A line's number, by what it is when given**, where the text comes to that line no more. -/
theorem since_val {t : Thread k} {K v : Nat} {l : List (Nat × Nat)} (ok : domOk K l = true) (hn : within l K = false) (hK : K < len) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) (hin : within l (W.pc t i) = true)
    (h : ∀ j < (W.runs t).length, W.Past t (j + 1) → W.pc t j = K → W.ρ t (j + 1) (ans K 0) = v) : W.ρ t i (ans K 0) = v := by
  have T := W.way t
  obtain ⟨j, j1, j2, j3⟩ := T.since_dom ok hi hin hl
  have hj : j < (W.runs t).length := by omega
  rw [show W.ρ t i (ans K 0) = W.ρ t (j + 1) (ans K 0) from T.hold_ans (K := K) (k := 0) (i := j + 1) (j := i) (by decide) hK (by omega) hi fun m h1 h2 h3 => by
    have := j3 m (by omega) (by omega)
    rw [h3, hn] at this; cases this]
  exact h j hj (hp.mono (by omega)) j2

theorem lk_low (h : L ∈ looks) {p : Nat} (hp : p < L.q) : p < tlen := by have := (look_in L h).1; unfold tlen; omega
/-- A lane's sum of the blocks of its half. -/
theorem half (S : Sums W) (h : L ∈ looks) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hpc : W.pc t j = L.s + 14) : W.ρ t (j + 1) (ans (L.s + 14) 0) = off (rowsX k C) (L.d + (ln t + 1)) - off (rowsX k C) L.d := by
  have X := look_text h
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, -⟩ := look_in L h
  obtain ⟨ta, h1, h2⟩ := X.tot
  have h3 := raw_ok (W.nx (List.getElem?_eq_getElem hj)) (t := ta) (by rw [show (W.st t j).pc = L.s + 14 from hpc]; exact h1)
  have hl : L.s + 14 < len := by unfold len; omega
  rw [ans_is W hj (by unfold ans; unfold len at hl; omega) (by rw [hpc]; exact ⟨le_rfl, by unfold ans; omega⟩), hpc, Nat.sub_self]
  rw [show (W.st t j).pc = L.s + 14 from hpc] at h3
  rw [h3, h2, level S h 5 le_rfl t j hj (hp.mono (Nat.le_succ j)) (by omega) (by omega) (by omega), lev_five _ _ (ln_lt t)]
theorem half_doms : domOk 2870 [(2871, 2942)] = true ∧ domOk 3025 [(3026, 3093)] = true := by decide +kernel

/-- **The blocks up to the lane's expert.** -/
theorem tops (S : Sums W) (h : L ∈ looks) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h1 : L.s + 14 < W.pc t i) (h2 : W.pc t i < L.q) : L.top.eval (W.ρ t i) = off (rowsX k C) (L.d + ln t + 1) := by
  have X := look_text h
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, o9⟩ := look_in L h
  -- the sum of the half
  have e1 : W.ρ t i (ans (L.s + 14) 0) = off (rowsX k C) (L.d + (ln t + 1)) - off (rowsX k C) L.d := by
    obtain ⟨b1, b2, b3⟩ := ans_back W hi.le rfl ((W.way t).pc_lt hi) (s := L.s + 14) (by rw [show headOf (W.pc t i) = L.hd from X.heads _ (by omega) h2]; omega) h1
    rw [b3]; exact half S h (by omega) (hp.mono (by omega)) b2
  have hz := off_top (C := C) W.set (L.d + (ln t + 1))
  rcases o9 with ⟨d0, v0, -⟩ | ⟨d0, v0, -, p1, p2, p3, p4⟩
  · rw [Lk.top, ite_eq_left d0]
    change W.ρ t i _ = _
    rw [e1, d0, show off (rowsX k C) 0 = 0 from rfl, Nat.sub_zero, Nat.zero_add, Nat.zero_add]
  · rw [Lk.top, ite_eq_right (by omega)]
    simp only [Term.eval, op_add]
    rw [e1]
    obtain ⟨x, p, a, b, m, l1, l2, ta, tb, l3, l4, l5, l6⟩ := X.before (by omega)
    obtain ⟨b1, b2, b3⟩ := ans_back W hi.le rfl ((W.way t).pc_lt hi) (s := L.pre) (by rw [show headOf (W.pc t i) = L.hd from X.heads _ (by omega) h2]; omega) (by omega)
    have hi0 : i - (W.pc t i - L.pre) < (W.runs t).length := by omega
    generalize i - (W.pc t i - L.pre) = i0 at *
    obtain ⟨n, ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩, g5⟩ := shfl_idx hi0 (hp.mono (by omega)) (hp i0 (by omega)) (by rw [b2]; exact l1) l2 (by rw [b2]; exact l3) (by rw [b2]; exact l4) (by rw [l6]; decide)
    rw [l6] at c3
    -- lane 31's sum of the first half
    have e2 : W.ρ u i' (ans (L.pre - 28) 0) = off (rowsX k C) 32 := by
      have hu : W.pc u i' = L.pre := c7.trans b2
      have key : ∀ L' ∈ looks, L'.d = 0 → ∀ D, domOk (L'.s + 14) D = true → within D (L'.s + 14) = false → L'.s + 14 = L.pre - 28 → within D L.pre = true → W.ρ u i' (ans (L.pre - 28) 0) = off (rowsX k C) 32 := fun L' h' d' D k1 k2 k3 k4 => by
        rw [← k3]
        have hlow := (look_in L' h').1
        refine since_val k1 k2 (by unfold len; omega) c4.le c5 (by rw [hu]; unfold tlen; omega) (by rw [hu]; exact k4) fun j hj hpj hpc => ?_
        rw [half S h' hj hpj hpc, d', c3, show off (rowsX k C) 0 = 0 from rfl, Nat.sub_zero]
      have hL := h
      simp only [looks, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl | rfl
      · cases d0
      · exact key look1 (by simp [looks]) rfl _ half_doms.1 (by decide) rfl (by decide)
      · cases d0
      · exact key look3 (by simp [looks]) rfl _ half_doms.2 (by decide) rfl (by decide)
    have e3 : W.ρ t (i0 + 1) (ans L.pre 0) = off (rowsX k C) 32 := by
      have g := (W.way t).gave hi0 (k := 0) (r := x) (by rw [show line (W.st t i0).pc = _ from (congrArg line b2).trans l1]; rfl) (by decide)
      rw [show (W.st t i0).pc = L.pre from b2, g5, Option.getD_some, c8, l5, e2] at g
      rw [g]; exact Nat.mod_eq_of_lt (by have := off_top (C := C) W.set 32; omega)
    rw [b3, e3, d0]
    have h3 := off_mono (N := rowsX k C) (show 32 ≤ 32 + (ln t + 1) by omega)
    rw [d0] at hz
    rw [Nat.sub_add_cancel h3, ← Nat.add_assoc]; exact Nat.mod_eq_of_lt (by have := off_top (C := C) W.set (32 + ln t + 1); omega)
end World
end Lachesis.MegaMoeEightGpus

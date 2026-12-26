import Kernels.MegaMoeEightGpus.EpiK
import Kernels.MegaMoeEightGpus.EpiM
import Kernels.MegaMoeEightGpus.GenericFar
import Kernels.MegaMoeEightGpus.PoolLT
import Kernels.MegaMoeEightGpus.DataTurn

/-! # The second epilogue's stores of results, as a table

Twelve stores of 16 bytes, four to a round. Each stores for a row of the tile that is the lane's by the store's number among the twelve; whose row it is the lane knows from three loads (kind 2), or it is the rank's own (kind 4). -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The stores: the line, the branch past it of a lane without a row, the load of what to add for the row's rank, the head at which the row is known, the number that is the row there (then the copy and the rank), and the lane's row among the first of its lanes'. -/
def outG : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(5341, 5324, 5339, 5230, 156320, 0), (5359, 5342, 5357, 5244, 156832, 8), (5377, 5360, 5375, 5258, 157344, 16), (5394, 5378, 5392, 5272, 157856, 24),
  (5522, 5506, 5520, 5411, 158624, 32), (5540, 5524, 5538, 5425, 159136, 40), (5558, 5542, 5556, 5439, 159648, 48), (5576, 5560, 5574, 5453, 160160, 56),
  (5708, 5692, 5706, 5593, 160928, 64), (5726, 5710, 5724, 5607, 161440, 72), (5744, 5728, 5742, 5621, 161952, 80), (5762, 5746, 5760, 5635, 162464, 88)]

/-- That a lane has no row; and the byte of a row's result that the lane begins at. -/
def noRowT (c : Nat) : Term := .binary (.setp .ge 32 false) (owRowT c) (.var 27820)
def byteT : Term := .binary (.or 32) (.binary (.shl 32) orT (.lit 8)) (.binary (.and 32) (.binary (.shl 32) (.var 2) (.lit 4)) (.lit 240))
def fullT (p : Nat) (t : Term) : Term := strip (expand [] p 40 t)
/-- What the store and the load of its rank's address are. -/
def outOk1 (x : Nat × Nat × Nat × Nat × Nat × Nat) : Bool := match x with
  | (p, b, l, H, v, c) => (match line p with | (none, .st .weak .generic 4 a [_, _, _, _]) => (rd (bankAt p) a).any fun t => sameT (fullT p t) (strip (farT (.var v) byteT (.var (v + 1)) (ans l 0))) | _ => false) &&
      (match line l with | (none, .ld .weak (.sp .param) 8 [_] a) => (rd (bankAt l) a).any fun t => sameT (fullT l t) (strip (peerPlaceT (.binary (.min 32 false) (.var (v + 2)) (.lit 7)))) | _ => false) &&
      (match line b with | (some (g, true), .bra _) => (look (bankAt b) g).any fun t => sameT (fullT b t) (strip (noRowT c)) | _ => false)
theorem outs_ok1 : (outG.all outOk1) = true := by decide +kernel
def has2 (l : List (Nat × Option Flow.Term)) (v : Nat) (T : Flow.Term) : Bool := l.any fun (u, t) => Nat.beq u v && (t.map strip).any (sameT T)
/-- The head at which the row is known: the ways in, and what each gives. A lane without a row jumps, or has not gone on. -/
def outOk2 (x : Nat × Nat × Nat × Nat × Nat × Nat) : Bool := match x with
  | (p, b, l, H, v, c) => decide (predT H = [H - 13, H - 7, H - 1]) && (cutOf H).isSome && domOk H [(H + 1, p + 1)] && owLd.contains (H - 3, c, 0) && owLd.contains (H - 2, c, 1) && owLd.contains (H - 1, c, 2) &&
      has2 (edge (H - 7) H) v (strip (owT c)) && has2 (edge (H - 7) H) (v + 1) (.lit 6) && has2 (edge (H - 7) H) (v + 2) (.var (ans 5207 0)) && has2 (edge (H - 1) H) v (.var (ans (H - 2) 0)) && has2 (edge (H - 1) H) (v + 1) (.var (ans (H - 1) 0)) && has2 (edge (H - 1) H) (v + 2) (.var (ans (H - 3) 0)) &&
      ((match line (H - 13) with | (some (g, true), .bra q) => Nat.beq q H && (look (bankAt (H - 13)) g).any fun t => sameT (fullT (H - 13) t) (strip (noRowT c)) | _ => false) ||
        decide (predT (H - 13) = [H - 14]) && (cutOf (H - 13)).isSome && match line (H - 14) with | (some (g, true), .bra q) => Nat.beq q (H - 12) && (look (bankAt (H - 14)) g).any fun t => sameT (fullT (H - 14) t) (strip (.binary (.setp .lt 32 false) (owRowT c) (.var 27820))) | _ => false) &&
      (condsW (H - 7)).any (fun t => sameT t (.binary (.setp .lt 32 false) (.var 27604) (.lit 3)))
theorem outs_ok2 : (outG.all outOk2) = true := by decide +kernel
theorem outs_plain : ∀ x ∈ outG, headOf x.1 = x.2.1 + 1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.1 ∧ x.2.2.2.1 < x.2.1 ∧ 5217 ≤ x.2.2.2.1 - 13 ∧ x.1 < 5763 ∧ x.2.2.2.2.2 ≤ 88 ∧ x.2.2.2.2.2 % 8 = 0 ∧ x.2.2.1 ∈ peerLs := by decide +kernel
theorem outs_held : (outG.all fun x => [0, 1, 2].all fun j => heldT x.2.2.1 (x.1 + 1) (.var (x.2.2.2.2.1 + j)) && heldT (x.2.2.2.1 + 1) (x.1 + 1) (.var (x.2.2.2.2.1 + j))) = true := by decide +kernel
/-- The numbers that say the row stand from its head on; the task's words all along. -/
theorem outs_once : (outG.all fun x => (List.range 6505).all fun q => !((List.range 3).any fun j => ownBy q (x.2.2.2.2.1 + j)) || Nat.beq q x.2.2.2.1) = true := by decide +kernel
theorem outs_words : ([27604, 27612, 27668, 27676, 27820].all fun v => heldT 5211 5763 (.var v)) = true := by decide +kernel
theorem outs_preds : ∀ x ∈ outG, predT (x.2.1 + 1) = [x.2.1] ∧ (cutOf (x.2.1 + 1)).isSome ∧ headOf (x.2.2.2.1 - 1) ≤ x.2.2.2.1 - 3 := by decide +kernel
theorem outs_target : (outG.all fun x => match line x.2.1 with | (_, .bra q) => Nat.blt (x.1 + 0) q | _ => false) = true := by decide +kernel
theorem line5207 : line 5207 = (none, .ld .weak (.sp .param) 4 [4620] (.disp 4 64 584)) ∧ rd (bankAt 5207) (.disp 4 64 584) = some (.lit 1049160) ∧ domOk 5207 [(5208, 5763)] = true := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k}

theorem byte_num1 : ∀ s < 28, ∀ r < 2, AluOp.apply (.or 32) [AluOp.apply (.shl 32) [s, 1], r] = 2 * s + r := by decide +kernel
theorem byte_num2 : ∀ m < 56, ∀ l < 32, AluOp.apply (.or 32) [AluOp.apply (.shl 32) [m, 8], AluOp.apply (.and 32) [AluOp.apply (.shl 32) [l, 4], 240]] = 256 * m + 16 * (l % 16) := by decide +kernel
theorem byteT_eval {ρ : Valuation} {s r l : Nat} (hs : ρ 27676 = s) (hr : ρ 0 = r) (hl : ρ 2 = l) (h1 : s < 28) (h2 : r < 2) (h3 : l < 32) : byteT.eval ρ = 256 * (2 * s + r) + 16 * (l % 16) := by
  simp only [byteT, orT, Term.eval, hs, rankM_is hr h2, hl, byte_num1 s h1 r h2]
  exact byte_num2 _ (by omega) l h3
theorem cut_eval {u : Term} {x c z n : Nat} {ρ : Valuation} (hx : u.eval ρ = x) (h : x ≤ n) (hz : z = n * c) (hn : n < 2 ^ 32) (hc : c < 2 ^ 32) : (cutT u c z n).eval ρ = x * c := by
  change (if AluOp.apply (.setp .lt 32 false) [u.eval ρ, n] = 0 then z else AluOp.apply (.mulWide 32 false) [u.eval ρ, c]) = _
  rw [op_lt, op_wide32, hx, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega)]
  by_cases h2 : x < n
  · rw [ite_eq_left h2, ite_eq_right (by decide)]
  · rw [ite_eq_right h2, ite_eq_left rfl, hz, show x = n by omega]
/-- The address, where the row, the copy and the rank are in their ranges. -/
theorem far_is {u v w : Term} {q B Bq x y z : Nat} {ρ : Valuation} (h1 : ρ 1036 = B) (h2 : ρ q = (Bq + 2 ^ 64 - B) % 2 ^ 64) (hB : B + At.size ≤ 2 ^ 64) (hB' : Bq + At.size ≤ 2 ^ 64) (hu : u.eval ρ = x) (hx : x ≤ 17279) (hv : v.eval ρ = y) (hy : y < 14336) (hw : w.eval ρ = z) (hz : z ≤ 6) :
    (farT u v w q).eval ρ = Bq + resultAt z x y := by
  have a1 := cut_eval (c := 14336) (z := 247711744) hu hx (by decide) (by decide) (by decide)
  have a2 := cut_eval (c := 247726080) (z := 1486356480) hw hz (by decide) (by decide) (by decide)
  have a3 : (Term.unary (.cvt 64 32 false) v).eval ρ = y := by simp only [Term.eval, op_cvt, hv]; omega
  unfold farT
  rw [disp_eval]
  simp only [Term.eval, op_add, h1, h2] at a3 ⊢
  rw [a1, a2, a3]
  unfold resultAt
  have hs : At.size = 3699186432 := rfl
  omega

namespace Out
/-- The number of the rank that the address is made for, where it is one. -/
theorem peer_out {p b l H v c : Nat} (hx : (p, b, l, H, v, c) ∈ outG) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (hq : W.ρ t i (v + 2) < 8) : W.ρ t i (ans l 0) = (C.buffer k.r (W.ρ t i (v + 2)) + 2 ^ 64 - C.buffer k.r k.r) % 2 ^ 64 := by
  have T := W.way t
  have h := List.all_eq_true.1 outs_ok1 _ hx
  simp only [outOk1, Bool.and_eq_true] at h
  obtain ⟨⟨-, h⟩, -⟩ := h
  split at h
  swap
  · cases h
  rename_i x a hl
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨g1, g2, g3, -, -, g6, -⟩ := outs_plain _ hx
  simp only at g1 g2 g3 g6
  have hpl : p < len := by unfold len; omega
  obtain ⟨m1, m2, m3, m4⟩ := T.at_ hi.le hpc hpl (show headOf p ≤ l by omega) g3
  obtain ⟨s1, s2⟩ := T.stretch hi.le hpc hpl
  have hh := List.all_eq_true.1 (List.all_eq_true.1 outs_held _ hx) 2 (by decide)
  rw [Bool.and_eq_true] at hh
  have e2 : W.ρ t i (v + 2) = W.ρ t (i - (p - l)) (v + 2) := hold_far (W := W) (t := t) (by omega) (show i - (p - l) ≤ i by omega) hi.le (fun m a b => by
    have := s2 (i - m) (by omega); rw [show i - (i - m) = m by omega] at this
    change l ≤ (W.st t m).pc ∧ (W.st t m).pc < p + 1; omega) (.var (v + 2)) hh.1
  have N := W.nx (List.getElem?_eq_getElem m3)
  have e5 := rd_ok N.win N.lt32 N.on.2 (a := a) (by rw [show (W.st t (i - (p - l))).pc = l from m2]; exact h1)
  have e6 : tm.eval (W.ρ t (i - (p - l))) = 1048584 + 8 * W.ρ t i (v + 2) := by
    have := sameT_eq h2
    unfold fullT at this
    rw [← expand_same (fun v u hm => T.meant_ok (ks := []) (p := l) (W.set.hmap t) m3.le m2 (by omega) (by simp [asked]) hm) 40 tm, ← strip_eval, this, strip_eval]
    have e7 : (Term.binary (.min 32 false) (.var (v + 2)) (.lit 7)).eval (W.ρ t (i - (p - l))) = W.ρ t i (v + 2) := by
      simp only [Term.eval, ← e2, op_min]; omega
    rw [peer_eval (by rw [e7]; omega), e7]
  rw [e6] at e5
  have h4 := param_at (j := 3) (o := 8 * (W.ρ t i (v + 2) + 1)) (w := 8) m3 (hp _ (by omega)) m2 hl (by rw [e5]; congr 1; omega) (by decide) (by omega) (v := ⟨parName 3, .param, 2 ^ 18 * 4, 592, 8, []⟩) (by rfl) (by show 8 * _ + 8 ≤ 592; omega) (by rfl)
  obtain ⟨-, -, -, h5⟩ := ans_seen W hi hpc (q := l) (by omega) g3
  rw [h5 0 (by decide), hl]
  change ((W.st t (i - (p - l) + 1)).regs x).getD 0 = _
  rw [h4, Option.getD_some, W.set.host.peers.2.1 _ (by omega), ite_eq_left hq]

/-- **Where a store of results stores**: 16 bytes of a row's half of the block, for the row, copy and rank that the lane knows, where these are in their ranges; and the lane has a row. -/
theorem out_at {p b l H v c : Nat} (hx : (p, b, l, H, v, c) ∈ outG) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (hs : W.ρ t i 27676 < 28) (hw : 8 ≤ wp t ∧ wp t < 16) (hq : W.ρ t i (v + 2) < 8) (hr : W.ρ t i v ≤ 17279) (hc : W.ρ t i (v + 1) ≤ 6) :
    ∃ a x0 x1 x2 x3, line p = (none, .st .weak .generic 4 a [x0, x1, x2, x3]) ∧ (W.st t i).val (env k t) a = some (C.buffer k.r (W.ρ t i (v + 2)) + resultAt (W.ρ t i (v + 1)) (W.ρ t i v) (256 * (2 * W.ρ t i 27676 + rk t) + 16 * (ln t % 16))) := by
  have T := W.way t
  have h := List.all_eq_true.1 outs_ok1 _ hx
  simp only [outOk1, Bool.and_eq_true] at h
  obtain ⟨⟨h, -⟩, -⟩ := h
  split at h
  swap
  · cases h
  rename_i a x0 x1 x2 x3 hl
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := outs_plain _ hx
  simp only at g1 g2 g3 g4 g5 g6
  have N := W.nx (List.getElem?_eq_getElem hi)
  have e5 := rd_ok N.win N.lt32 N.on.2 (a := a) (by rw [show (W.st t i).pc = p from hpc]; exact h1)
  refine ⟨a, x0, x1, x2, x3, hl, ?_⟩
  have := sameT_eq h2
  unfold fullT at this
  rw [e5, ← expand_same (fun v u hm => T.meant_ok (ks := []) (p := p) (W.set.hmap t) hi.le hpc (by unfold len; omega) (by simp [asked]) hm) 40 tm, ← strip_eval, this, strip_eval]
  have hr0 := rank_num (W := W) (t := t) hi.le
  have hln := ln_lt t
  have hrk := rk_lt t
  exact congrArg some (far_is (buf_at hi.le hp (by omega) (by change W.pc t i < 6503; omega)) (peer_out hx hi hp hpc hq) (buf_room W W.set.gpu).2.1 (buf_room W hq).2.1 rfl hr (byteT_eval rfl hr0 (ln_num hi.le) hs hrk hln) (by omega) rfl hc)
end Out
end Lachesis.MegaMoeEightGpus.Epi

import Kernels.MegaMoe.OwnRec
import Kernels.MegaMoe.OwnPlan
import Kernels.MegaMoe.OwnFoot
import Kernels.MegaMoe.OwnShut
import Kernels.MegaMoe.OwnShutT2
import Kernels.MegaMoe.Plain4
import Kernels.MegaMoe.GWho

/-! # What the pulls do, line by line -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

def pullInOk (x : Nat × Nat) : Bool := match line x.1 with
  | (none, .cpBulk .cluster (.sp .global) dst _ (.bytes _) (some q) none false) => isAt x.1 dst [] (fun w r _ _ => sa r (rowAt w x.2)) && isAt x.1 q [] (fun w r _ _ => sa r (205632 + 8 * w))
  | _ => false
def pullOutOk (x : Nat × Nat) : Bool := match line x.1 with
  | (none, .cpBulk (.sp .global) (.sp .shared) _ src (.bytes _) none none false) => isAt x.1 src [] (fun w r _ _ => sa r (rowAt w x.2))
  | _ => false
theorem pull_ok : (pullIn.all pullInOk) = true ∧ (pullOut.all pullOutOk) = true := by decide +kernel
def pullArrOk (x : Nat × Nat) : Bool := match line x.1 with
  | (none, .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) _ a n tx) => isAt x.1 a [] (fun w r _ _ => sa r (205632 + 8 * w)) && isAt x.1 n [] (fun _ _ _ _ => 1) && isAt x.1 tx [] (fun _ _ _ _ => x.2)
  | _ => false
theorem pullArr_ok : (pullArr.all pullArrOk) = true := by decide +kernel

/-- A bulk copy of bytes that signals a barrier. -/
theorem Nx.rec_bytes_mb {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s') {dw sw : Win} {dst src n q : Src Nat} (hl : line s.pc = (none, .cpBulk dw sw dst src (.bytes n) (some q) none false)) (hv : Valid e s r s') {z vd vs vq : Nat} {lm : List Loc} (hz : s.val e n = some z) (hz' : z < 2 ^ 32)
    (h1 : s.val e dst = some vd) (h2 : s.val e src = some vs) (h3 : s.val e q = some vq) (h4 : e.mbar dw vq = some lm) :
    ∃ ls ld u0 u1, (List.range z).mapM (fun j => e.locate sw 1 (vs + j)) = some ls ∧ (List.range z).mapM (fun j => e.locate dw 1 (vd + j)) = some ld ∧
      r = ⟨[[.issue .bulkMb]], [[⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld, .copy 0⟩] ++ (some (Access.signal lm (.mb 0 (-(z : Int))) u1)).toList]⟩ := by
  obtain ⟨vd', vs', vm, ls, ld, sg, u0, u1, a1, a2, a3, a4, a5, a6, a7⟩ := N.rec_bytes hl hv hz hz'
  rw [h1] at a1; cases a1
  rw [h2] at a2; cases a2
  simp only [Option.mapM_some, h3, Option.bind_eq_bind] at a3
  cases a3
  simp only [Option.mapM_some, h4, Option.map_some, Option.bind_eq_bind] at a6
  cases a6
  exact ⟨ls, ld, u0, u1, a4, a5, a7⟩

theorem pullIn_line {p δ : Nat} (hx : (p, δ) ∈ pullIn) : ∃ dst src n q, line p = (none, .cpBulk .cluster (.sp .global) dst src (.bytes n) (some q) none false) ∧ isAt p dst [] (fun w r _ _ => sa r (rowAt w δ)) = true ∧ isAt p q [] (fun w r _ _ => sa r (205632 + 8 * w)) = true := by
  have h := List.all_eq_true.1 pull_ok.1 _ hx
  unfold pullInOk at h
  split at h
  · rename_i hl
    rw [Bool.and_eq_true] at h
    exact ⟨_, _, _, _, hl, h.1, h.2⟩
  · cases h
theorem pullOut_line {p δ : Nat} (hx : (p, δ) ∈ pullOut) : ∃ dst src n, line p = (none, .cpBulk (.sp .global) (.sp .shared) dst src (.bytes n) none none false) ∧ isAt p src [] (fun w r _ _ => sa r (rowAt w δ)) = true := by
  have h := List.all_eq_true.1 pull_ok.2 _ hx
  unfold pullOutOk at h
  split at h
  · rename_i hl; exact ⟨_, _, _, hl, h⟩
  · cases h
theorem pullArr_line {p n : Nat} (hx : (p, n) ∈ pullArr) : ∃ x a n' tx, line p = (none, .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) x a n' tx) ∧ isAt p a [] (fun w r _ _ => sa r (205632 + 8 * w)) = true ∧ isAt p n' [] (fun _ _ _ _ => 1) = true ∧ isAt p tx [] (fun _ _ _ _ => n) = true := by
  have h := List.all_eq_true.1 pullArr_ok _ hx
  unfold pullArrOk at h
  split at h
  · rename_i hl
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    exact ⟨_, _, _, _, hl, h.1.1, h.1.2, h.2⟩
  · cases h

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
theorem sa_adr (t : Thread k) (o : Nat) : sa (rk t) o = adr t.1 o := by unfold sa rk adr; rfl

namespace World

/-- **A copied row's address is what the lane that tells it makes of its own numbers**, in the same turn. -/
theorem row_told {t : Thread k} {i p s q : Nat} {X : Term} (hx : (p, s, q, X) ∈ rowL) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (h64 : ∀ (u : Thread k) (j : Nat), j < (W.runs u).length → W.Past u j → W.pc u j = s → X.eval (W.ρ u j) < 2 ^ 64) :
    ∃ (u : Thread k) (j : Nat), Mate u t ∧ ln u = q ∧ j < (W.runs u).length ∧ W.Past u (j + 1) ∧ W.pc u j = s ∧ trn W u j = trn W t i ∧ (Term.disp (.binary (.pack 32) (.var (ans s 0)) (.var (ans (s + 1) 0))) 64 0).eval (W.ρ t i) = X.eval (W.ρ u j) := by
  have h := List.all_eq_true.1 rowL_ok _ hx
  have h846 : s ≤ 846 → 846 < p → False := fun h1 h2 => by
    have := (by decide : ∀ x ∈ rowL, ¬(x.2.1 ≤ 846 ∧ 846 < x.1)) _ hx
    exact this ⟨h1, h2⟩
  simp only [rowOk, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, h6⟩, h7⟩, h8⟩, h9⟩, -⟩, -⟩ := h
  have T := W.way t
  obtain ⟨m1, m2, m3, m4⟩ := T.at_ (q := s) hi.le hpc h4 h1 (by omega)
  obtain ⟨n1, n2, n3, n4⟩ := T.at_ (q := s + 1) hi.le hpc h4 (by omega) h2
  have e0 : i - (p - s) + 1 = i - (p - (s + 1)) := by omega
  obtain ⟨u, i', a1, a2, a3, a4, a5, a6, a7, a8⟩ := row_heard h6 h3 m3 (hp.mono (by omega)) m2
  obtain ⟨u2, i2, b1, b2, b3, b4, b5, b6, b7, b8⟩ := row_heard h7 h3 n3 (hp.mono (by omega)) n2
  obtain rfl : u = u2 := thr_ext (by rw [a1, b1]) (a2.trans b2.symm) (a3.trans b3.symm)
  obtain ⟨c1, c2, c3, c4⟩ := (W.way u).at_ (q := s) b4.le b7 (by omega) h8 (by omega)
  rw [show s + 1 - s = 1 by omega] at c1 c2 c3 c4
  have ms : (line s).2.mask.isSome := rowLine_meet h6
  have k1 := meets_next m3 (hp.mono (by omega)) (by rw [show W.pc t _ = s from m2]; exact ms)
  rw [e0] at k1
  have hlt : i' < i2 := by
    by_contra hc
    have := (W.way u).mono (W.way u).code (W.way u).small (i := i2) (j := i') (by omega) a4.le
    omega
  have hd' : W.Past u (i' + 1) := b5.mono hlt
  have k2 := meets_next c3 (b5.mono (by omega)) (by rw [show W.pc u _ = s from c2]; exact ms)
  rw [show i2 - 1 + 1 = i2 by omega] at k2
  have e1 : i' = i2 - 1 := meet_inj a4 c3 hd' (b5.mono (by omega)) (by rw [a7]; exact ms) (by rw [show W.pc u _ = s from c2]; exact ms) (by omega)
  have hm : Mate u t := ⟨a1, a2⟩
  have hT := (at_meet hm a4 m3 a5 (hp.mono (by omega)) (by rw [a7]; exact ms) (by rw [show W.pc t _ = s from m2]; exact ms) a6).2
  have e2 : trn W t (i - (p - s)) = trn W t i := T.cnt_same (Nat.sub_le ..) fun m g1 g2 hq => by
    obtain ⟨-, g3, -⟩ := T.at_ (q := s + (m - (i - (p - s)))) hi.le hpc h4 (by omega) (by omega)
    rw [show i - (p - (s + (m - (i - (p - s))))) = m by omega, hq] at g3
    exact h846 (by omega) (by omega)
  refine ⟨u, i', hm, a3, a4, hd', a7, (hT.cnt 846 (by decide +kernel)).trans e2, ?_⟩
  have x2 : X.eval (W.ρ u i2) = X.eval (W.ρ u i') := by
    rw [(W.way u).still' (q := s) b4.le b7 (by omega) h8 (by omega) (by simpa [Term.avoids] using h9), show s + 1 - s = 1 by omega, ← e1]
  have y1 : W.ρ t i (ans s 0) = X.eval (W.ρ u i') % 2 ^ 32 := by
    have f1 := T.still' (q := s + 1) hi.le hpc h4 (by omega) h2.le (t := .var (ans s 0)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
    have f1 : W.ρ t i (ans s 0) = W.ρ t (i - (p - (s + 1))) (ans s 0) := f1
    rw [f1, ← e0, a8]
    simp only [Term.eval, bits, Nat.pow_zero, Nat.div_one, Nat.mod_mod]
  have y2 : W.ρ t i (ans (s + 1) 0) = X.eval (W.ρ u i') / 2 ^ 32 % 2 ^ 32 := by
    have f1 := T.still' (q := s + 2) hi.le hpc h4 (by omega) (by omega) (t := .var (ans (s + 1) 0)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
    have f1 : W.ρ t i (ans (s + 1) 0) = W.ρ t (i - (p - (s + 2))) (ans (s + 1) 0) := f1
    rw [f1, show i - (p - (s + 2)) = i - (p - (s + 1)) + 1 by omega, b8]
    simp only [Term.eval, bits, x2, Nat.mod_mod]
  have hb := h64 u i' a4 a5 a7
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_pack, y1, y2]
  rw [halves _ hb, Nat.add_zero, Nat.mod_eq_of_lt hb]

theorem _root_.Lachesis.MegaMoe.pool_eval {ρ : Valuation} {v r b : Nat} (hv : ρ v = r) (h : r ≤ 21119) (hb : ρ 1036 = b) (h64 : b + 371311872 ≤ 2 ^ 64) : (poolT v 192314112).eval ρ = b + (192314112 + 2048 * r) := by
  have e1 : AluOp.apply (.shr 32 false) [AluOp.apply (.mulHi 32 false) [r, 1665926709], 13] = 0 := by
    rw [op_hi, op_shr _ _ _ (show 13 ≤ 32 by decide) (show 13 < 2 ^ 32 by decide), Nat.mod_eq_of_lt (show r < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show 1665926709 < 2 ^ 32 by decide)]
    have h1 : r * 1665926709 / 2 ^ 32 < 8192 := by omega
    generalize r * 1665926709 / 2 ^ 32 = q at h1
    omega
  simp only [poolT, Term.eval, hv, hb]
  rw [e1, op_mul, op_sub _ _ _ (by omega), op_wide32, op_add, op_add]; omega
/-- The lane that tells a copy where its row goes says its own place. -/
theorem out_told {t : Thread k} {i δ : Nat} (hx : (W.pc t i, δ) ∈ pullOut) (hi : i < (W.runs t).length) (hp : W.Past t i) {dst n src : Src Nat} {a b : Win} {m c : Option (Src Nat)} {f : Bool} (hl : line (W.pc t i) = (none, .cpBulk a b dst src (.bytes n) m c f)) (ha : a = .sp .global) :
    ∃ (u : Thread k) (j : Nat), Mate u t ∧ ln u = (if δ = 0 then 0 else 1) ∧ OneTurn W t i u j ∧ (W.st t i).val (env k d t) dst = some (bufA k + (192314112 + 2048 * plc W u j)) := by
  have key : ∀ {s r : Nat}, (W.pc t i, s, (if δ = 0 then 0 else 1), poolT r 192314112) ∈ rowL → 118 ≤ s → (∀ (u : Thread k) (j : Nat), j ≤ (W.runs u).length → W.ρ u j r ≤ 21119) → (∀ (u : Thread k) (j : Nat), W.pc u j = s → plc W u j = W.ρ u j r) →
      (424 ≤ s ∧ s < 575 ∧ 424 ≤ W.pc t i ∧ W.pc t i < 575 ∨ 686 ≤ s ∧ s < 847 ∧ 686 ≤ W.pc t i ∧ W.pc t i < 847) → ∃ (u : Thread k) (j : Nat), Mate u t ∧ ln u = (if δ = 0 then 0 else 1) ∧ OneTurn W t i u j ∧ (W.st t i).val (env k d t) dst = some (bufA k + (192314112 + 2048 * plc W u j)) := fun {s r} hrow h118 hr hplc hbody => by
    have hb2 := (buf_room W).2.1
    have ev : ∀ (u : Thread k) (j : Nat), j < (W.runs u).length → W.Past u j → W.pc u j = s → (poolT r 192314112).eval (W.ρ u j) = bufA k + (192314112 + 2048 * W.ρ u j r) := fun u j h1 h2 h3 =>
      pool_eval rfl (hr u j h1.le) (buf h1.le h2 (by omega) ((W.way u).pc_lt h1)) hb2
    obtain ⟨u, j, a1, a2, a3, a4, a5, a6, a7⟩ := row_told hrow hi hp rfl fun u j h1 h2 h3 => by
      rw [ev u j h1 h2 h3]; have := hr u j h1.le; omega
    refine ⟨u, j, a1, a2, ⟨a3, a4, a6, by rw [a5]; exact hbody⟩, ?_⟩
    have N := W.nx (List.getElem?_eq_getElem hi)
    have hrow := List.all_eq_true.1 rowL_ok _ hrow
    simp only [rowOk, Bool.and_eq_true] at hrow
    have hc := hrow.1.2
    unfold copyLine at hc
    rw [hl] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨ta, f1, f2⟩ := (Option.any_eq_true _ _).1 hc.1
    obtain rfl := sameT_eq f2
    rw [ha, ite_eq_right (by decide)] at f1
    rw [rd_ok N.win N.lt32 N.on.2 f1]
    change some (Term.eval (W.ρ t i) _) = _
    rw [a7, ev u j a3 (a4.mono (Nat.le_succ j)) a5, hplc u j a5]
  simp only [pullOut, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
  rcases hx with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩
  · exact key (s := 521) (r := 105125) (by rw [h']; simp [rowL]) (by decide) (fun u j h => (pool_low j h).1) (fun u j h => by unfold plc; rw [h]; rfl) (by rw [h']; decide)
  · exact key (s := 788) (r := 110241) (by rw [h']; simp [rowL]) (by decide) (fun u j h => (pool_low j h).2) (fun u j h => by unfold plc; rw [h]; rfl) (by rw [h']; decide)
  · exact key (s := 807) (r := 110241) (by rw [h']; simp [rowL]) (by decide) (fun u j h => (pool_low j h).2) (fun u j h => by unfold plc; rw [h]; rfl) (by rw [h']; decide)

/-- The host's rows, in the device's memory. -/
def HostRow (k : KLaunch) (l : Loc) : Prop := ∃ o, 155611392 ≤ o ∧ o < 192314112 ∧ k.allocLoc 1 (bufA k + o) = some l

end World
end Lachesis.MegaMoe

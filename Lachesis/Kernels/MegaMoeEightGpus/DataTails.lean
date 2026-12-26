import Kernels.MegaMoeEightGpus.DataLane

/-! # The second epilogue's lines: twelve pieces of eight rows, by one table -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World
open Lachesis.MegaMoeEightGpus.Epi (segT tk tailL once)

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i i' j : Nat} {c w l T : Nat}

/-- **One piece of eight rows** of the second product: which eight of its half; the two loads of Tensor Memory; the first of its four conversions; the transposed store; the load of shared memory; and the store of the results. -/
structure Tail where
  (K ld0 ld1 f stm sld st : Nat)
deriving DecidableEq

/-- Found by `notes/h/numbers/tails.py`. -/
def tails : List Tail := [⟨0, 5277, 5279, 5281, 5285, 5333, 5341⟩, ⟨1, 5289, 5291, 5293, 5297, 5351, 5359⟩, ⟨2, 5301, 5303, 5305, 5309, 5369, 5377⟩, ⟨3, 5313, 5315, 5317, 5321, 5386, 5394⟩, ⟨4, 5458, 5460, 5464, 5468, 5514, 5522⟩, ⟨5, 5472, 5474, 5476, 5480, 5532, 5540⟩, ⟨6, 5484, 5486, 5488, 5492, 5550, 5558⟩, ⟨7, 5496, 5498, 5500, 5504, 5568, 5576⟩, ⟨8, 5640, 5642, 5646, 5650, 5700, 5708⟩, ⟨9, 5654, 5656, 5658, 5662, 5718, 5726⟩, ⟨10, 5666, 5668, 5670, 5674, 5736, 5744⟩, ⟨11, 5678, 5680, 5686, 5690, 5754, 5762⟩]

/-- The load whose registers conversion `j` takes, two of its four. -/
def Tail.ld (g : Tail) (z : Nat) : Nat := if z = 0 then g.ld0 else g.ld1
abbrev varT (p n : Nat) : Flow.Term := .var (ans p n)
def regsOk (p : Nat) (xs : List (Src Nat)) (ts : List Flow.Term) : Bool := Nat.beq xs.length ts.length && (xs.zip ts).all fun (x, t) => match rd (bankAt p) x with | some u => sameT (strip u) t | none => false
def Tail.ok (g : Tail) : Bool :=
  rampOk g.ld0 (g.stm + 1) [] && rampOk g.sld (g.st + 1) [] &&
  ((List.range 4).all fun j => isAlu (g.stm + 1) (g.f + j) toBf [varT (g.ld (j / 2)) (2 * (j % 2) + 1), varT (g.ld (j / 2)) (2 * (j % 2))]) &&
  (match line g.stm with | (none, .stmatrix 2 true _ xs) => regsOk g.stm xs [varT g.f 0, varT (g.f + 1) 0, varT (g.f + 2) 0, varT (g.f + 3) 0] | _ => false) &&
  (match line g.st with | (none, .st .weak .generic 4 _ xs) => regsOk g.st xs [varT g.sld 0, varT g.sld 1, varT g.sld 2, varT g.sld 3] | _ => false) &&
  (match tab segT g.stm, tab segT g.sld with | some a, some b => decide (a = b - 1) | _, _ => false) &&
  decide (g.ld0 < g.ld1 ∧ g.ld1 < g.f ∧ g.f + 3 < g.stm ∧ g.sld < g.st ∧ 5273 ≤ g.ld0 ∧ g.stm < 5763 ∧ 5273 ≤ g.sld ∧ g.st < 5763 ∧ g.K < 12) && !within tailL g.stm
theorem tails_ok : (tails.all Tail.ok) = true := by decide +kernel

structure TailOk (g : Tail) : Prop where
  ramp : rampOk g.ld0 (g.stm + 1) [] = true ∧ rampOk g.sld (g.st + 1) [] = true
  cvt : ∀ j < 4, isAlu (g.stm + 1) (g.f + j) toBf [varT (g.ld (j / 2)) (2 * (j % 2) + 1), varT (g.ld (j / 2)) (2 * (j % 2))] = true
  stm : ∃ a xs, line g.stm = (none, .stmatrix 2 true a xs) ∧ regsOk g.stm xs [varT g.f 0, varT (g.f + 1) 0, varT (g.f + 2) 0, varT (g.f + 3) 0] = true
  st : ∃ a xs, line g.st = (none, .st .weak .generic 4 a xs) ∧ regsOk g.st xs [varT g.sld 0, varT g.sld 1, varT g.sld 2, varT g.sld 3] = true
  seg : ∃ a b, tab segT g.stm = some a ∧ tab segT g.sld = some b ∧ a = b - 1
  ord : g.ld0 < g.ld1 ∧ g.ld1 < g.f ∧ g.f + 3 < g.stm ∧ g.sld < g.st ∧ 5273 ≤ g.ld0 ∧ g.stm < 5763 ∧ 5273 ≤ g.sld ∧ g.st < 5763 ∧ g.K < 12
  tail : within tailL g.stm = false
theorem Tail.all {g : Tail} (hg : g ∈ tails) : TailOk g := by
  have h := List.all_eq_true.1 tails_ok g hg
  unfold Tail.ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a3, a4⟩, a5⟩, a8⟩, a9⟩, b1⟩, b2⟩, b4⟩ := h
  refine ⟨⟨a3, a4⟩, fun j hj => List.all_eq_true.1 a5 j (List.mem_range.2 hj), ?_, ?_, ?_, b2, b4⟩
  · split at a8
    · rename_i hl; exact ⟨_, _, hl, a8⟩
    · cases a8
  · split at a9
    · rename_i hl; exact ⟨_, _, hl, a9⟩
    · cases a9
  · split at b1
    · rename_i h1 h2; exact ⟨_, _, h1, h2, of_decide_eq_true b1⟩
    · cases b1

theorem regs_vals {p : Nat} : ∀ {xs : List (Src Nat)} {ts : List Flow.Term}, regsOk p xs ts = true → i < (W.runs t).length → W.pc t i = p → xs.mapM ((W.st t i).val (env k t)) = some (ts.map (Flow.Term.eval (W.ρ t i))) := by
  intro xs
  induction xs with
  | nil => intro ts h _ _; cases ts <;> [simp; (simp [regsOk] at h)]
  | cons x xs ih =>
    intro ts h h1 h2
    cases ts with
    | nil => simp [regsOk] at h
    | cons u ts =>
      simp only [regsOk, List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨h3, h4, h7⟩ := h
      have a := ih (ts := ts) (by simp only [regsOk, Bool.and_eq_true, Nat.beq_eq]; exact ⟨by omega, h7⟩) h1 h2
      split at h4
      · rename_i v hv
        have N := W.nx (List.getElem?_eq_getElem h1)
        have e1 := rd_ok N.win N.lt32 N.on.2 (a := x) (by rw [show (W.st t i).pc = p from h2]; exact hv)
        rw [← strip_eval, sameT_eq h4] at e1
        simp [List.mapM_cons, e1, a]
      · cases h4

/-- Back to an earlier line of a stretch, with what it gave. -/
theorem back_to {lo hi : Nat} (ok : rampOk lo hi [] = true) (h52 : 5273 ≤ lo ∧ hi ≤ 5763) (H : Here W c w l T u i) {p : Nat} (hp : lo ≤ p) (h1 : p < W.pc u i) (h2 : W.pc u i < hi) :
    ∃ j, j < i ∧ Here W c w l T u j ∧ W.pc u j = p ∧ ∀ n < 8, W.ρ u i (ans p n) = W.ρ u (j + 1) (ans p n) := by
  obtain ⟨j, g1, g2, g3⟩ := climb ok hp (List.not_mem_nil) H.lt.le h1.le h2
  have hj : j < i := by rcases Nat.eq_or_lt_of_le g1 with rfl | h <;> [omega; exact h]
  have hjl : j < (W.runs u).length := hj.trans H.lt
  have hT : tk W u i = tk W u j := cntL_flat hj.le fun m m1 m2 m3 => by
    have := region hj g2 g3 (by omega) m m1 m2
    have := (by decide : ∀ q ∈ barLs 2, q < 5273 ∨ 5763 ≤ q) _ m3; change W.pc u m < 5273 ∨ 5763 ≤ W.pc u m at this; omega
  refine ⟨j, hj, ⟨H.cta, H.warp, H.lane, hjl, H.past.mono hj.le, hT.symm.trans H.task⟩, g2, fun n hn => ?_⟩
  exact (W.way u).hold_ans hn (by rw [← g2]; exact (W.way u).pc_lt hjl) hj H.lt.le fun m c1 c2 => by have := (g3 m c1 c2.le).1; change W.pc u m ≠ p; omega

/-- **What the conversions make of what a lane has loaded**: number `e` of conversion `z` is that of the load, rounded once. -/
theorem narrow_at {g : Tail} (hg : g ∈ tails) (H : Here W c w l T u i) (hpc : W.pc u i = g.stm) {z e : Nat} (hz : z < 4) (he : e < 2) :
    Narrow (W.ρ u i (ans (g.ld (z / 2)) (2 * (z % 2) + e))) (bits (W.ρ u i (ans (g.f + z) 0)) (16 * e) 16) := by
  have O := Tail.all hg
  obtain ⟨o1, o2, o3, -, o5, o6, -, -, o9⟩ := O.ord
  have G := said O.ramp.1 (O.cvt z hz) (by omega) (List.not_mem_nil) H.lt H.past (by omega) (by omega)
  simp only [List.map_cons, List.map_nil, Flow.Term.eval] at G
  have := convert_two (by decide) G he
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> exact this
end Lachesis.MegaMoeEightGpus.Num

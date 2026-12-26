import Kernels.MegaMoeEightGpus.Rec
import Kernels.MegaMoeEightGpus.Loop

/-! # What a line's operands are, in a world -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec

set_option maxRecDepth 100000

/-- That operand `a` of line `p` is `f` of the thread and of the small numbers `U`, by trying. -/
def isAt (p : Nat) (a : Src Nat) (U : List Nat) (f : (w r l : Nat) → (Nat → Nat) → Nat) : Bool := match rd (bankAt p) a with
  | some t => (let vs := varsOf (loosen (expand (maps p t) p 40 t) []).1 []; U.all fun u => vs.any (Nat.beq u) && Nat.blt u 1000000) && tryAt p t fun w r l σ v => Nat.beq v (f w r l σ)
  | none => false

variable {k : Job} {C : Calls} {W : World k C}
namespace World

theorem rk_lt (t : Thread k) : rk t < 2 := Nat.mod_lt _ (by decide)
theorem wp_lt (W : World k C) (t : Thread k) : wp t < 16 := by have := W.set.tid t; change t.2.val / 32 < 16; omega
theorem ln_lt (t : Thread k) : ln t < 32 := Nat.mod_lt _ (by decide)

theorem role {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 24 ≤ W.pc t i ∧ W.pc t i < 6503) : (roleAt (W.pc t i)).testBit (2 * wp t + rk t) = true :=
  (fit hi.le hp h).2

theorem tried {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 24 ≤ W.pc t i ∧ W.pc t i < 6503) {tm : Term} {P : (w r l : Nat) → (Nat → Nat) → Nat → Bool} (hc : tryAt (W.pc t i) tm P = true) :
    ∃ σ, P (wp t) (rk t) (ln t) σ (tm.eval (W.ρ t i)) = true ∧ ∀ u, u ∈ varsOf (loosen (expand (maps (W.pc t i) tm) (W.pc t i) 40 tm) []).1 [] → u < 1000000 → σ u = W.ρ t i u :=
  have T := W.way t
  T.tried (W.set.hmap t) (le_of_lt hi) rfl (T.pc_lt hi) (fit hi.le hp h).1 (role hi hp h) (rk_lt t) (W.wp_lt t) (ln_lt t) hc

/-- **An operand's value.** -/
theorem val {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {p : Nat} (hpc : W.pc t i = p) (h : 24 ≤ p ∧ p < 6503) {a : Src Nat} (U : List Nat) (f : (w r l : Nat) → (Nat → Nat) → Nat) (hc : isAt p a U f = true)
    (hf : ∀ {w r l σ σ'}, (∀ u ∈ U, σ u = σ' u) → f w r l σ = f w r l σ') : (W.st t i).val (env k t) a = some (f (wp t) (rk t) (ln t) (W.ρ t i)) := by
  subst hpc
  unfold isAt at hc
  split at hc
  · rename_i tm htm
    rw [Bool.and_eq_true] at hc
    obtain ⟨σ, h1, h2⟩ := tried hi hp h hc.2
    rw [Nat.beq_eq] at h1
    have N := W.nx (List.getElem?_eq_getElem hi)
    rw [rd_ok N.win N.lt32 N.on.2 htm, h1]
    refine congrArg some (hf fun u hu => ?_)
    have := List.all_eq_true.1 hc.1 u hu
    rw [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at this
    obtain ⟨x, h3, h4⟩ := List.any_eq_true.1 this.1
    rw [Nat.beq_eq] at h4; subst h4
    exact h2 _ h3 this.2
  · cases hc

/-! ## The rounds of the task ring -/

/-- A warp's loop over tasks: its head, its numbers for slot and phase, its lines for the wait on the task and the arrival that frees the slot; and the tables that count its visits. -/
structure Lp where
  H : Nat
  a : Nat
  b : Nat
  K : Nat
  A : Nat
  l0 : List (Nat × Nat × Int)
  lK : List (Nat × Nat × Int)
  lA : List (Nat × Nat × Int)
  fr : List (Nat × Nat)
  D : List (Nat × Nat)

/-- What makes the tables right, and the loop's slot and phase flip at each round. -/
structure Lp.Ok (L : Lp) : Prop where
  h0 : ∀ q < tlen, potOk (tab L.l0) [(L.H, 1)] q = true
  hK : ∀ q < tlen, potOk (tab L.lK) [(L.K, 1), (L.H, -1)] q = true
  hD : domOk L.H L.D = true
  hH : L.H ≠ 0 ∧ (cutOf L.H).isSome ∧ L.H < tlen ∧ headOfVar L.a = some L.H ∧ headOfVar L.b = some L.H ∧ 100000 ≤ L.a ∧ 100000 ≤ L.b
  hfr : L.fr.all (fun (x, y) => (List.range (y - x)).all fun j => decide (tab L.l0 (x + j) = some 0) && Nat.blt (x + j) tlen) = true
  hfH : within L.fr L.H = false
  ok : flipOk L.H L.a L.b L.fr L.D = true
  hDH : within L.D L.H = false
  hlt : ∀ p ∈ predT L.H, p < tlen

def laL : Lp := ⟨1216, 117152, 117154, 1221, 1293, [(0, 286, 0), (1088, 1092, 0), (1211, 1216, 0)], [(0, 286, 0), (1088, 1092, 0), (1211, 1217, 0), (1217, 1222, -1), (1222, 1450, 0)], [(0, 286, 0), (1088, 1092, 0), (1211, 1217, 0), (1217, 1294, -1), (1294, 1450, 0)], [(0, 286), (1088, 1092), (1211, 1216)], [(1217, 1450)]⟩
def lbL : Lp := ⟨1631, 123296, 123298, 1636, 1646, [(0, 286, 0), (1088, 1094, 0), (1095, 1102, 0)], [(0, 286, 0), (1088, 1094, 0), (1095, 1102, 0), (1450, 1632, 0), (1632, 1637, -1), (1637, 1952, 0), (6483, 6486, 0)], [(0, 286, 0), (1088, 1094, 0), (1095, 1102, 0), (1450, 1632, 0), (1632, 1647, -1), (1647, 1952, 0), (6483, 6486, -1)], [(0, 286), (1088, 1094), (1095, 1102)], [(1450, 1631), (1632, 1952), (6483, 6486)]⟩
def mmL : Lp := ⟨2094, 129185, 129189, 2099, 2114, [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1954, 0), (1959, 1974, 0)], [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1954, 0), (1959, 2095, 0), (2095, 2100, -1), (2100, 2390, 0)], [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1954, 0), (1959, 2095, 0), (2095, 2115, -1), (2115, 2377, 0), (2377, 2390, -1)], [(0, 286), (1088, 1090), (1102, 1104), (1952, 1954), (1959, 1974)], [(1974, 2094), (2095, 2390)]⟩
def reL : Lp := ⟨2485, 133024, 133026, 2490, 2504, [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1959, 0)], [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1959, 0), (2394, 2486, 0), (2486, 2491, -1), (2491, 2626, 0)], [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1959, 0), (2394, 2486, 0), (2486, 2505, -1), (2505, 2626, 0)], [(0, 286), (1088, 1090), (1102, 1104), (1952, 1959)], [(2394, 2485), (2486, 2626)]⟩
def epL : Lp := ⟨3428, 144544, 144546, 3436, 3464, [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3428, 0)], [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3429, 0), (3429, 3437, -1), (3437, 6483, 0), (6492, 6502, 0)], [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3429, 0), (3429, 3465, -1), (3465, 5767, 0), (5767, 6483, -1), (6492, 6502, 0)], [(0, 286), (1088, 1095), (1102, 1107), (3249, 3256), (3257, 3428)], [(3429, 6483), (6492, 6502)]⟩

def lpOf (w r : Nat) : Lp := bif Nat.beq w 4 then laL else bif Nat.beq w 5 then lbL else bif Nat.beq w 6 then (bif Nat.beq r 0 then mmL else reL) else epL

theorem la_ok : laL.Ok := ⟨la0, laW, laD, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem lb_ok : lbL.Ok := ⟨lb0, lbW, lbD, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem mm_ok : mmL.Ok := ⟨mm0, mmW, mmD, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem re_ok : reL.Ok := ⟨re0, reW, reD, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ep_ok : epL.Ok := ⟨ep0, epW, epD, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The slot and the phase anywhere in the loop: `n` rounds have ended when the thread last came to the head. -/
theorem Lp.Ok.round {L : Lp} (o : L.Ok) {p : Nat} (hD : within L.D p = true) {x : Int} (hl : tab L.lK p = some x) (hp : p < tlen) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hpc : W.pc t i = p) :
    ∃ n, cnt (W.st t) L.H i = n + 1 ∧ (cnt (W.st t) L.K i : Int) = n + 1 + x ∧ W.ρ t i L.a = n % 2 ∧ W.ρ t i L.b = n / 2 % 2 := by
  have T := W.way t
  have h1 := T.dom o.hD hi (by rw [show (W.st t i).pc = p from hpc]; exact hD) (by rw [show (W.st t i).pc = p from hpc]; exact hp)
  obtain ⟨n, hn⟩ : ∃ n, cnt (W.st t) L.H i = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h1).symm⟩
  have h2 := T.pot o.hK hi (by rw [show (W.st t i).pc = p from hpc]; exact hp) (by rw [show (W.st t i).pc = p from hpc]; exact hl)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hn] at h2
  refine ⟨n, hn, by push_cast at h2; omega, ?_⟩
  obtain ⟨j, h3, h4, h5, h6⟩ := T.last_visit hn
  have hf : ∀ {i}, i ≤ (W.runs t).length → within L.fr (W.st t i).pc = true → cnt (W.st t) L.H i = 0 := fun {i'} hi hw => by
    obtain ⟨⟨x, y⟩, h4, h5⟩ := List.any_eq_true.1 hw
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h5
    have h6 := List.all_eq_true.1 (List.all_eq_true.1 o.hfr _ h4) ((W.st t i').pc - x) (List.mem_range.2 (by omega))
    rw [show x + ((W.st t i').pc - x) = (W.st t i').pc by omega, Bool.and_eq_true, decide_eq_true_eq, blt_dec, decide_eq_true_eq] at h6
    have := T.pot o.h0 hi h6.2 h6.1
    simp [weigh] at this; exact this
  obtain ⟨e1, e2⟩ := T.flip o.hH hf o.hfH o.hlt o.hD o.ok (i := j) (by omega) h4
  have hne : p ≠ L.H := by
    rintro rfl
    exact absurd hD (by rw [o.hDH]; decide)
  have same : ∀ v, headOfVar v = some L.H → 100000 ≤ v → W.ρ t i v = W.ρ t j v := fun v h7 h8 => T.same h7 h8 h3.le hi fun m h9 h10 h11 => by
    rcases Nat.lt_or_ge m i with h12 | h12
    · exact h6 m h9 h12 h11
    · obtain rfl : m = i := by omega
      exact hne (hpc.symm.trans h11)
  rw [same _ o.hH.2.2.2.1 o.hH.2.2.2.2.2.1, same _ o.hH.2.2.2.2.1 o.hH.2.2.2.2.2.2, e1, e2, h5]; exact ⟨rfl, rfl⟩

/-- The slot and the phase at a line in the loop, by the waits so far. -/
theorem Lp.Ok.slot {L : Lp} (o : L.Ok) {p : Nat} (hp : within L.D p = true ∧ L.H < p ∧ p < tlen) (hl : tab L.lK p = some (if L.K < p then 0 else -1)) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) :
    W.ρ t i L.a = (cnt (W.st t) L.K i - if L.K < p then 1 else 0) % 2 ∧ W.ρ t i L.b = (cnt (W.st t) L.K i - if L.K < p then 1 else 0) / 2 % 2 ∧ (L.K < p → 0 < cnt (W.st t) L.K i) := by
  obtain ⟨n, -, h2, h3, h4⟩ := o.round hp.1 hl hp.2.2 hi.le hpc
  have : cnt (W.st t) L.K i - (if L.K < p then 1 else 0) = n ∧ (L.K < p → 0 < cnt (W.st t) L.K i) := by
    by_cases hKp : L.K < p
    · simp only [hKp, ite_true] at h2 ⊢; omega
    · simp only [hKp, ite_false] at h2 ⊢; exact ⟨by omega, fun h => h.elim⟩
  rw [this.1]; exact ⟨h3, h4, this.2⟩

/-- **The scheduler's slot and phase**, handed on from one of its loops to the next: by the turns it has ended. -/
theorem sched {t : Thread k} {i a b : Nat} (hi : i ≤ (W.runs t).length) (hl : W.pc t i < tlen) (h : schedPair (W.pc t i) = some (a, b)) :
    a = 0 ∧ turns (W.st t) schedTurns i = 0 ∨ a ≠ 0 ∧ W.ρ t i a = turns (W.st t) schedTurns i % 2 ∧ W.ρ t i b = turns (W.st t) schedTurns i / 2 % 2 :=
  (W.way t).pairs sched_ok hi hl h

/-- Place `o` of the shared array of rank `r`'s block. -/
def sa (r o : Nat) : Nat := r * 2 ^ 24 + 1024 + o

end World
/-- What is tried of a loop: its wait and its arrival are at the slot's words, with the phase. -/
def lpOk (L : World.Lp) : Bool :=
  isAt L.K (match (line L.K).2 with | .waitLoop _ _ _ a _ _ _ _ _ _ => a | _ => .imm 0) [L.a] (fun _ r _ σ => World.sa r (229728 + 8 * σ L.a)) &&
  isAt L.A (match (line L.A).2 with | .arrive _ _ _ a _ _ => a | _ => .imm 0) [L.a] (fun _ _ _ σ => World.sa 0 (229744 + 8 * σ L.a))

/-- The arrivals at a loop's line `A` keep pace with its waits: one less before, as many after. -/
structure Lp2 (L : World.Lp) : Prop where
  hA : ∀ q < tlen, potOk (tab L.lA) [(L.A, 1), (L.H, -1)] q = true
  low : (24 ≤ L.K ∧ L.K < 6503) ∧ 24 ≤ L.A ∧ L.A < 6503
  pK : within L.D L.K = true ∧ L.H < L.K ∧ L.K < tlen ∧ tab L.lK L.K = some (-1)
  pA : within L.D L.A = true ∧ L.K < L.A ∧ L.A < tlen ∧ tab L.lK L.A = some 0 ∧ tab L.lA L.A = some (-1)
  site : lpOk L = true
  lK : ∃ x a q p0 hint, line L.K = (none, .waitLoop .acquire .cta x a .parity q [] p0 false hint) ∧ isAt L.K q [L.b] (fun _ _ _ σ => σ L.b) = true
  lA : ∃ x a tx, line L.A = (none, .arrive (.strong (.relaxed, .relaxed) .cluster) .cluster x a (.imm 1) tx) ∧ isAt L.A tx [] (fun _ _ _ _ => 0) = true
theorem la2 : Lp2 World.laL := ⟨laE, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨_, _, _, _, _, by rfl, by decide +kernel⟩, ⟨_, _, _, by rfl, by decide +kernel⟩⟩
theorem lb2 : Lp2 World.lbL := ⟨lbE, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨_, _, _, _, _, by rfl, by decide +kernel⟩, ⟨_, _, _, by rfl, by decide +kernel⟩⟩
theorem mm2 : Lp2 World.mmL := ⟨mmE, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨_, _, _, _, _, by rfl, by decide +kernel⟩, ⟨_, _, _, by rfl, by decide +kernel⟩⟩
theorem re2 : Lp2 World.reL := ⟨reE, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨_, _, _, _, _, by rfl, by decide +kernel⟩, ⟨_, _, _, by rfl, by decide +kernel⟩⟩
theorem ep2 : Lp2 World.epL := ⟨epE, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨_, _, _, _, _, by rfl, by decide +kernel⟩, ⟨_, _, _, by rfl, by decide +kernel⟩⟩
end Lachesis.MegaMoeEightGpus

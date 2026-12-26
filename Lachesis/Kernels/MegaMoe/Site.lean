import Kernels.MegaMoe.Rec

/-! # What a line's operands are, in a world -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec

set_option maxRecDepth 100000

/-- That operand `a` of line `p` is `f` of the thread and of the small numbers `U`, by trying. -/
def isAt (p : Nat) (a : Src Nat) (U : List Nat) (f : (w r l : Nat) → (Nat → Nat) → Nat) : Bool := match rd (bankAt p) a with
  | some t => (let vs := varsOf (loosen (expand (maps p t) p 40 t) []).1 []; U.all fun u => vs.any (Nat.beq u) && Nat.blt u 1000000) && tryAt p t fun w r l σ v => Nat.beq v (f w r l σ)
  | none => false

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World

theorem rk_lt (t : Thread k) : rk t < 2 := Nat.mod_lt _ (by decide)
theorem wp_lt (W : World k d C) (t : Thread k) : wp t < 16 := by have := W.set.tid t; change t.2.val / 32 < 16; omega
theorem ln_lt (t : Thread k) : ln t < 32 := Nat.mod_lt _ (by decide)

theorem role {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 24 ≤ W.pc t i) : (roleAt (W.pc t i)).testBit (2 * wp t + rk t) = true :=
  (fit hi.le hp h).2 ((W.way t).pc_lt hi)

theorem tried {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 24 ≤ W.pc t i) {tm : Term} {P : (w r l : Nat) → (Nat → Nat) → Nat → Bool} (hc : tryAt (W.pc t i) tm P = true) :
    ∃ σ, P (wp t) (rk t) (ln t) σ (tm.eval (W.ρ t i)) = true ∧ ∀ u, u ∈ varsOf (loosen (expand (maps (W.pc t i) tm) (W.pc t i) 40 tm) []).1 [] → u < 1000000 → σ u = W.ρ t i u :=
  have T := W.way t
  T.tried (W.set.hmap t) (le_of_lt hi) rfl (T.pc_lt hi) (fit hi.le hp h).1 (role hi hp h) (rk_lt t) (W.wp_lt t) (ln_lt t) hc

/-- **An operand's value.** -/
theorem val {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {p : Nat} (hpc : W.pc t i = p) (h : 24 ≤ p) {a : Src Nat} (U : List Nat) (f : (w r l : Nat) → (Nat → Nat) → Nat) (hc : isAt p a U f = true)
    (hf : ∀ {w r l σ σ'}, (∀ u ∈ U, σ u = σ' u) → f w r l σ = f w r l σ') : (W.st t i).val (env k d t) a = some (f (wp t) (rk t) (ln t) (W.ρ t i)) := by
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

/-- The slot and the phase of a loop's round, at a line of the head's own stretch. -/
theorem slot {H a b K p : Nat} {fr D : List (Nat × Nat)} {l0 lK : List (Nat × Nat × Int)} (h0 : ∀ q < len, potOk (tab l0) [(H, 1)] q = true) (hK : ∀ q < len, potOk (tab lK) [(K, 1), (H, -1)] q = true) (hD : domOk H D = true)
    (hH : H ≠ 0 ∧ (cutOf H).isSome ∧ H < len ∧ headOfVar a = some H ∧ headOfVar b = some H ∧ 100000 ≤ a ∧ 100000 ≤ b)
    (hfr : fr.all (fun (x, y) => (List.range (y - x)).all fun j => decide (tab l0 (x + j) = some 0) && Nat.blt (x + j) len) = true) (hfH : within fr H = false) (ok : flipOk H a b fr D = true) (hp : headOf p = H ∧ H < p ∧ p < len) (hl : tab lK p = some (if K < p then 0 else -1))
    {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) :
    W.ρ t i a = (cnt (W.st t) K i - if K < p then 1 else 0) % 2 ∧ W.ρ t i b = (cnt (W.st t) K i - if K < p then 1 else 0) / 2 % 2 ∧ (K < p → 0 < cnt (W.st t) K i) := by
  have T := W.way t
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨h1, h2⟩ := T.stretch (le_of_lt hi) hpc hp3
  rw [hp1] at h1 h2
  have h3 : (W.st t (i - (p - H))).pc = H := by rw [h2 _ le_rfl]; omega
  have hf : ∀ {i}, i ≤ (W.runs t).length → within fr (W.st t i).pc = true → cnt (W.st t) H i = 0 := fun {i'} hi hw => by
    obtain ⟨⟨x, y⟩, h4, h5⟩ := List.any_eq_true.1 hw
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h5
    have h6 := List.all_eq_true.1 (List.all_eq_true.1 hfr _ h4) ((W.st t i').pc - x) (List.mem_range.2 (by omega))
    rw [show x + ((W.st t i').pc - x) = (W.st t i').pc by omega, Bool.and_eq_true, decide_eq_true_eq, blt_dec, decide_eq_true_eq] at h6
    obtain ⟨h6, h6'⟩ := h6
    have := T.pot h0 hi h6' h6
    simp [weigh] at this; exact this
  obtain ⟨e1, e2⟩ := T.flip hH hf hfH hD ok (i := i - (p - H)) (by have := le_of_lt hi; omega) h3
  have hsame : ∀ v, headOfVar v = some H → 100000 ≤ v → W.ρ t i v = W.ρ t (i - (p - H)) v := fun v h5 h6 =>
    T.same h5 h6 (by omega) (le_of_lt hi) fun m h7 h8 h9 => by
      have := h2 (i - m) (by omega)
      rw [show i - (i - m) = m by omega, h9] at this; omega
  have hcH : cnt (W.st t) H i = cnt (W.st t) H (i - (p - H)) + if H < p then 1 else 0 := by
    have : ∀ m ≤ p - H, cnt (W.st t) H (i - (p - H) + m) = cnt (W.st t) H (i - (p - H)) + if 0 < m then 1 else 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro hm
        rw [show i - (p - H) + (m + 1) = (i - (p - H) + m) + 1 by omega]
        simp only [cnt]
        rw [ih (by omega)]
        have h4 := h2 (p - H - m) (by omega)
        rw [show i - (p - H - m) = i - (p - H) + m by omega] at h4
        rw [h4]
        by_cases hm0 : m = 0
        · rw [ite_eq_left (show p - (p - H - m) = H by omega), hm0]; simp
        · rw [ite_eq_right (show ¬p - (p - H - m) = H by omega)]; simp [Nat.pos_of_ne_zero hm0]
    have := this (p - H) le_rfl
    rw [show i - (p - H) + (p - H) = i by omega] at this
    rw [this]; congr 1; simp
  have hcK := T.pot hK (le_of_lt hi) (by rw [show (W.st t i).pc = p from hpc]; exact hp3) (by rw [show (W.st t i).pc = p from hpc]; exact hl)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hcK
  rw [hsame a hH.2.2.2.1 hH.2.2.2.2.2.1, hsame b hH.2.2.2.2.1 hH.2.2.2.2.2.2, e1, e2]
  have key : cnt (W.st t) K i - (if K < p then 1 else 0) = cnt (W.st t) H (i - (p - H)) ∧ (K < p → 0 < cnt (W.st t) K i) := by
    simp only [hp2, ite_true] at hcH
    by_cases hKp : K < p
    · simp only [hKp, ite_true] at hcK ⊢; omega
    · simp only [hKp, ite_false] at hcK ⊢
      exact ⟨by omega, fun h => h.elim⟩
  rw [key.1]; exact ⟨rfl, rfl, key.2⟩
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
  h0 : ∀ q < len, potOk (tab L.l0) [(L.H, 1)] q = true
  hK : ∀ q < len, potOk (tab L.lK) [(L.K, 1), (L.H, -1)] q = true
  hD : domOk L.H L.D = true
  hH : L.H ≠ 0 ∧ (cutOf L.H).isSome ∧ L.H < len ∧ headOfVar L.a = some L.H ∧ headOfVar L.b = some L.H ∧ 100000 ≤ L.a ∧ 100000 ≤ L.b
  hfr : L.fr.all (fun (x, y) => (List.range (y - x)).all fun j => decide (tab L.l0 (x + j) = some 0) && Nat.blt (x + j) len) = true
  hfH : within L.fr L.H = false
  ok : flipOk L.H L.a L.b L.fr L.D = true
  hDH : within L.D L.H = false

def laL : Lp := ⟨1372, 121248, 121250, 1377, 1388, [(0, 248, 0), (1170, 1174, 0), (1367, 1372, 0)], [(0, 248, 0), (1170, 1174, 0), (1367, 1373, 0), (1373, 1378, -1), (1378, 1555, 0)], [(0, 248, 0), (1170, 1174, 0), (1367, 1373, 0), (1373, 1389, -1), (1389, 1555, 0)], [(0, 248), (1170, 1174), (1367, 1372)], [(1373, 1555)]⟩
def lbL : Lp := ⟨1681, 126624, 126626, 1686, 1696, [(0, 248, 0), (1170, 1176, 0), (1177, 1184, 0)], [(0, 248, 0), (1170, 1176, 0), (1177, 1184, 0), (1555, 1682, 0), (1682, 1687, -1), (1687, 1917, 0)], [(0, 248, 0), (1170, 1176, 0), (1177, 1184, 0), (1555, 1682, 0), (1682, 1697, -1), (1697, 1917, 0)], [(0, 248), (1170, 1176), (1177, 1184)], [(1555, 1681), (1682, 1917)]⟩
def mmL : Lp := ⟨2061, 131744, 131747, 2066, 2081, [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1923, 0), (1928, 1941, 0)], [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1923, 0), (1928, 2062, 0), (2062, 2067, -1), (2067, 2331, 0)], [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1923, 0), (1928, 2062, 0), (2062, 2082, -1), (2082, 2331, 0)], [(0, 248), (1170, 1172), (1184, 1186), (1921, 1923), (1928, 1941)], [(1941, 2061), (2062, 2331)]⟩
def reL : Lp := ⟨2439, 135584, 135586, 2444, 2458, [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1928, 0)], [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1928, 0), (2348, 2440, 0), (2440, 2445, -1), (2445, 2580, 0)], [(0, 248, 0), (1170, 1172, 0), (1184, 1186, 0), (1921, 1928, 0), (2348, 2440, 0), (2440, 2459, -1), (2459, 2580, 0)], [(0, 248), (1170, 1172), (1184, 1186), (1921, 1928)], [(2348, 2439), (2440, 2580)]⟩
def epL : Lp := ⟨2910, 140448, 140450, 2918, 2946, [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2910, 0)], [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2911, 0), (2911, 2919, -1), (2919, 5395, 0)], [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2911, 0), (2911, 2947, -1), (2947, 5395, 0)], [(0, 248), (1170, 1177), (1184, 1189), (2731, 2738), (2739, 2910)], [(2911, 5395)]⟩
def scL : Lp := ⟨1264, 119713, 119715, 1270, 0, [(0, 248, 0), (1170, 1172, 0), (1184, 1188, 0), (1189, 1264, 0)], [(0, 248, 0), (1170, 1172, 0), (1184, 1188, 0), (1189, 1265, 0), (1265, 1271, -1), (1271, 1367, 0), (2580, 2726, 0)], [], [(0, 248), (1170, 1172), (1184, 1188), (1189, 1264)], [(1265, 1367), (2580, 2726)]⟩

def lpOf (w r : Nat) : Lp := bif Nat.beq w 4 then laL else bif Nat.beq w 5 then lbL else bif Nat.beq w 6 then (bif Nat.beq r 0 then mmL else reL) else epL

theorem la_ok : laL.Ok := ⟨la0, laW, laD, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem lb_ok : lbL.Ok := ⟨lb0, lbW, lbD, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem mm_ok : mmL.Ok := ⟨mm0, mmW, mmD, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem re_ok : reL.Ok := ⟨re0, reW, reD, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ep_ok : epL.Ok := ⟨ep0, epW, epD, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem sc_ok : scL.Ok := ⟨sc0, scW, scD, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem Lp.Ok.slot {L : Lp} (o : L.Ok) {p : Nat} (hp : headOf p = L.H ∧ L.H < p ∧ p < len) (hl : tab L.lK p = some (if L.K < p then 0 else -1)) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) :
    W.ρ t i L.a = (cnt (W.st t) L.K i - if L.K < p then 1 else 0) % 2 ∧ W.ρ t i L.b = (cnt (W.st t) L.K i - if L.K < p then 1 else 0) / 2 % 2 ∧ (L.K < p → 0 < cnt (W.st t) L.K i) :=
  World.slot o.h0 o.hK o.hD o.hH o.hfr o.hfH o.ok hp hl hi hpc

/-- The slot and the phase anywhere in the loop: `n` rounds have ended when the thread last came to the head. -/
theorem Lp.Ok.round {L : Lp} (o : L.Ok) {p : Nat} (hD : within L.D p = true) {x : Int} (hl : tab L.lK p = some x) (hp : p < len) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hpc : W.pc t i = p) :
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
  obtain ⟨e1, e2⟩ := T.flip o.hH hf o.hfH o.hD o.ok (i := j) (by omega) h4
  have hne : p ≠ L.H := by
    rintro rfl
    exact absurd hD (by rw [o.hDH]; decide)
  have same : ∀ v, headOfVar v = some L.H → 100000 ≤ v → W.ρ t i v = W.ρ t j v := fun v h7 h8 => T.same h7 h8 h3.le hi fun m h9 h10 h11 => by
    rcases Nat.lt_or_ge m i with h12 | h12
    · exact h6 m h9 h12 h11
    · obtain rfl : m = i := by omega
      exact hne (hpc.symm.trans h11)
  rw [same _ o.hH.2.2.2.1 o.hH.2.2.2.2.2.1, same _ o.hH.2.2.2.2.1 o.hH.2.2.2.2.2.2, e1, e2, h5]; exact ⟨rfl, rfl⟩

/-- Place `o` of the shared array of rank `r`'s block. -/
def sa (r o : Nat) : Nat := r * 2 ^ 24 + 1024 + o

end World
/-- What is tried of a loop: its wait and its arrival are at the slot's words, with the phase. -/
def lpOk (L : World.Lp) : Bool :=
  isAt L.K (match (line L.K).2 with | .waitLoop _ _ _ a _ _ _ _ _ _ => a | _ => .imm 0) [L.a] (fun _ r _ σ => World.sa r (205904 + 8 * σ L.a)) &&
  isAt L.A (match (line L.A).2 with | .arrive _ _ _ a _ _ => a | _ => .imm 0) [L.a] (fun _ _ _ σ => World.sa 0 (205920 + 8 * σ L.a))

/-- The arrivals at a loop's line `A` keep pace with its waits: one less before, as many after. -/
structure Lp2 (L : World.Lp) : Prop where
  hA : ∀ q < len, potOk (tab L.lA) [(L.A, 1), (L.H, -1)] q = true
  low : 24 ≤ L.K ∧ 24 ≤ L.A
  pK : headOf L.K = L.H ∧ L.H < L.K ∧ L.K < len ∧ tab L.lK L.K = some (-1)
  pA : headOf L.A = L.H ∧ L.K < L.A ∧ L.A < len ∧ tab L.lK L.A = some 0 ∧ tab L.lA L.A = some (-1)
  site : lpOk L = true
  lK : ∃ x a q p0 hint, line L.K = (none, .waitLoop .acquire .cta x a .parity q [] p0 false hint) ∧ isAt L.K q [L.b] (fun _ _ _ σ => σ L.b) = true
  lA : ∃ x a tx, line L.A = (none, .arrive (.strong (.relaxed, .relaxed) .cluster) .cluster x a (.imm 1) tx) ∧ isAt L.A tx [] (fun _ _ _ _ => 0) = true
theorem la2 : Lp2 World.laL := ⟨laE, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨_, _, _, _, _, by rfl, by decide +kernel⟩, ⟨_, _, _, by rfl, by decide +kernel⟩⟩
theorem lb2 : Lp2 World.lbL := ⟨lbE, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨_, _, _, _, _, by rfl, by decide +kernel⟩, ⟨_, _, _, by rfl, by decide +kernel⟩⟩
theorem mm2 : Lp2 World.mmL := ⟨mmE, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨_, _, _, _, _, by rfl, by decide +kernel⟩, ⟨_, _, _, by rfl, by decide +kernel⟩⟩
theorem re2 : Lp2 World.reL := ⟨reE, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨_, _, _, _, _, by rfl, by decide +kernel⟩, ⟨_, _, _, by rfl, by decide +kernel⟩⟩
theorem ep2 : Lp2 World.epL := ⟨epE, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨_, _, _, _, _, by rfl, by decide +kernel⟩, ⟨_, _, _, by rfl, by decide +kernel⟩⟩
end Lachesis.MegaMoe

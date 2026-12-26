import Kernels.MegaMoeEightGpus.StageX
import Kernels.MegaMoeEightGpus.Jobs4

/-!
# The two blocks of a pair count steps alike

Both blocks are told one task a turn. So as far as threads of both have come, rounds have as many steps for one as for the other, and a step is in one round for both. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

/-- Of a warp's loop: the line that loads the count of columns, its place among the words, how its visits stand to the waits for tasks, and the lines behind it. -/
structure Loads where
  p : Nat
  x : Nat
  j : Nat
  m : Nat
  a : Nat
  K : Nat
  T : List (Nat × Nat × Int)
def loadsOf (w r : Nat) : Loads := bif Nat.beq w 4 then ⟨1224, 4, 3, 4, 117152, 1221, [(0, 286, 0), (1088, 1092, 0), (1211, 1222, 0), (1222, 1225, -1), (1225, 1450, 0)]⟩
  else bif Nat.beq w 5 then ⟨1639, 6, 1, 2, 123296, 1636, [(0, 286, 0), (1088, 1094, 0), (1095, 1102, 0), (1450, 1637, 0), (1637, 1640, -1), (1640, 1952, 0)]⟩
  else bif Nat.beq r 0 then ⟨2108, 7, 0, 1, 129185, 2099, [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1954, 0), (1959, 2100, 0), (2100, 2109, -1), (2109, 2377, 0)]⟩
  else ⟨2499, 7, 0, 1, 133024, 2490, [(0, 286, 0), (1088, 1090, 0), (1102, 1104, 0), (1952, 1959, 0), (2394, 2491, 0), (2491, 2500, -1), (2500, 2626, 0)]⟩
def Loads.ok (L : Loads) : Bool := ((L.T.map fun (a, b, _) => (a, b)).all fun (a, b) => (List.range (b - a)).all fun j => potOk (tab L.T) [(L.p, 1), (L.K, -1)] (a + j)) && infos.any (fun y => decide (y = (L.p, L.x, L.m, L.a))) && Nat.blt L.j L.m && Nat.beq (L.x + L.j) 7 && ((Instr.dsts (line L.p).2)[L.j]?).isSome && decide (tab L.T L.p = some (-1)) && Nat.blt L.p tlen
theorem pairLoads_ok : (loadsOf 4 0).ok = true ∧ (loadsOf 5 0).ok = true ∧ (loadsOf 6 0).ok = true ∧ (loadsOf 6 1).ok = true := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- Block `c` has been told the count of columns of all rounds up to `n`. -/
def Told7 (W : World k C) (c n : Nat) : Prop := ∀ m ≤ n, ∃ z, W.Posted c m 7 z

/-- **A thread of the matrix work has been told of all its rounds.** -/
theorem told7 {t : Thread k} (hw : 4 ≤ wp t ∧ wp t ≤ 6) {i n : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) (h0 : tab (loadsOf (wp t) (rk t)).T (W.pc t i) = some 0) (hn : rnd W t i = n + 1) : Told7 W t.1 n := by
  have T := W.way t
  have ok : (loadsOf (wp t) (rk t)).ok = true ∧ (loadsOf (wp t) (rk t)).K = (lp t).K := of_loops (P := fun w r => (loadsOf w r).ok = true ∧ (loadsOf w r).K = (lpOf w r).K) ⟨⟨pairLoads_ok.1, rfl⟩, ⟨pairLoads_ok.1, rfl⟩, ⟨pairLoads_ok.2.1, rfl⟩, ⟨pairLoads_ok.2.1, rfl⟩, ⟨pairLoads_ok.2.2.1, rfl⟩, ⟨pairLoads_ok.2.2.2, rfl⟩⟩ hw (rk_lt t)
  generalize loadsOf (wp t) (rk t) = L at ok h0
  obtain ⟨ok, hK⟩ := ok
  unfold Loads.ok at ok
  simp only [Bool.and_eq_true, blt_dec, Nat.beq_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩ := ok
  obtain ⟨y, o2, rfl⟩ : ∃ y ∈ infos, y = (L.p, L.x, L.m, L.a) := by obtain ⟨y, h1, h2⟩ := List.any_eq_true.1 o2; exact ⟨y, h1, of_decide_eq_true h2⟩
  have pot := fun {i} (hi : i ≤ (W.runs t).length) {a} (h : (W.st t i).pc < tlen) (h' : tab L.T (W.st t i).pc = some a) => T.pot (tab_ok o1) hi h h'
  have e0 := pot hi hl h0
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e0
  intro m hm
  have hn : cnt (W.st t) L.K i = n + 1 := by rw [hK]; exact hn
  obtain ⟨j, h1, h2, h3⟩ := T.nth (K := L.p) (n := m) (i := i) (by omega)
  have e1 := pot (i := j) (by omega) (by rw [h2]; exact o7) (by rw [h2]; exact o6)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1
  obtain ⟨dj, h4⟩ := Option.isSome_iff_exists.1 o5
  obtain ⟨n', z, u, iu, h5, -, h6⟩ := read_task o2 (by omega) (hp _ h1) (hp.mono h1.le) h2 o3 h4 (by omega)
  have h5 : cnt (W.st t) L.K j = n' + 1 := by rw [hK]; exact h5
  rw [o4] at h6
  obtain rfl : n' = m := by omega
  exact ⟨z, u, iu, h6⟩

/-- Rounds of which both blocks have been told have as many steps for both. -/
theorem len_pair (TN : Sums W) {c c' n n' : Nat} (hc : ld c = ld c') (h : Told7 W c n) (h' : Told7 W c' n') {m : Nat} (hm : m ≤ n) (hm' : m ≤ n') : lenAt W c m = lenAt W c' m := by
  obtain ⟨z, h1⟩ := h m hm
  obtain ⟨z', h2⟩ := h' m hm'
  obtain rfl := post_pair TN h1 h2 hc
  unfold lenAt
  by_cases hz : z = 3072
  · subst hz; rw [ite_eq_left h1, ite_eq_left h2]
  · rw [ite_eq_right fun h => hz (posted_one h1 h), ite_eq_right fun h => hz (posted_one h2 h)]
theorem begins_pair (TN : Sums W) {c c' n n' : Nat} (hc : ld c = ld c') (h : Told7 W c n) (h' : Told7 W c' n') : ∀ {m : Nat}, m ≤ n + 1 → m ≤ n' + 1 → begins W c m = begins W c' m
  | 0, _, _ => rfl
  | m + 1, h1, h2 => by
    have := begins_pair TN hc h h' (m := m) (by omega) (by omega)
    simp only [begins, stepsTo] at this ⊢
    rw [this, len_pair TN hc h h' (by omega) (by omega)]
/-- **A step is in one round for both blocks**, as far as both have been told. -/
theorem turn_pair (TN : Sums W) {c c' n n' g : Nat} (hc : ld c = ld c') (h : Told7 W c n) (h' : Told7 W c' n') (hg : g < begins W c (n + 1)) (hg' : g < begins W c' (n' + 1)) : turnOf W c g = turnOf W c' g ∧ turnOf W c g ≤ n ∧ turnOf W c g ≤ n' := by
  obtain ⟨a1, a2⟩ := round_in (len_pos W c) g
  obtain ⟨b1, b2⟩ := round_in (len_pos W c') g
  have hn : turnOf W c g ≤ n := Nat.lt_succ_iff.1 (steps_lt (len_pos W c) (lt_of_le_of_lt a1 hg))
  have hn' : turnOf W c g ≤ n' := by
    by_contra hx
    have e := begins_pair TN hc h h' (m := n' + 1) (by omega) le_rfl
    have := steps_mono (N := lenAt W c) (show n' + 1 ≤ turnOf W c g by omega)
    change begins W c (n' + 1) ≤ _ at this
    rw [e] at this; exact absurd (lt_of_lt_of_le hg' (this.trans a1)) (Nat.lt_irrefl _)
  refine ⟨(round_is (len_pos W c') ?_ ?_).symm, hn, hn'⟩
  · have := begins_pair TN hc h h' (m := turnOf W c g) (by omega) (by omega); change begins W c' _ ≤ g; rw [← this]; exact a1
  · have := begins_pair TN hc h h' (m := turnOf W c g + 1) (by omega) (by omega); change g < begins W c' _; rw [← this]; exact a2
end World
end Lachesis.MegaMoeEightGpus

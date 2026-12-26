import Kernels.MegaMoeEightGpus.StageF

/-!
# What a loop of the matrix work knows of its task

A word of the task that a line loaded is still there in the lines behind it, up to the next round (`word_seen`). The kind, one of 1 to 4, chooses the way: `Sorts` is a table of the kinds with which a thread may be at a line, and of what a number that the ways set is for each kind. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The kinds by line behind line `E`, by the number `V` that line `E` or one before it gave; and numbers of heads by kind. -/
structure Sorts where
  V : Nat
  E : Nat
  T : List (Nat × Nat × List Nat)
  F : List (Nat × Nat × (Nat → Nat))

def sortAt : List (Nat × Nat × List Nat) → Nat → Option (List Nat)
  | [], _ => none
  | (a, b, s) :: l, q => bif Nat.ble a q && Nat.blt q b then some s else sortAt l q
def sorts : List Nat := [1, 2, 3, 4]
namespace Sorts
variable (A : Sorts)
/-- Whether the branch at `p` can go to `q` for kind `y`. -/
def may (p q y : Nat) : Bool := match line p with
  | (some (r, true), .bra u) => (match look (bankAt p) r with
    | some t => !usesOnly [A.V] t || Nat.beq u (p + 1) || (Nat.beq (t.eval fun _ => y) 0 != Nat.beq q u)
    | none => true)
  | _ => true
def ok : Bool := Nat.blt A.V 100000 && A.T.all fun (a, b, _) => Nat.blt 0 a && Nat.ble b tlen && (List.range (b - a)).all fun j => match sortAt A.T (a + j) with
  | none => false
  | some Sq => (predsOf (a + j)).all fun p => (Nat.blt A.V (ans p 0) || Nat.ble (ans p 8) A.V) && match bif Nat.beq p A.E then some sorts else sortAt A.T p with
    | none => false
    | some Sp => Sp.all fun y => !A.may p (a + j) y || Sq.any (Nat.beq y) && A.F.all fun (H, v, f) => !Nat.beq H (a + j) || ((edge p H).any fun z => Nat.beq z.1 v && match z.2 with | some (.lit n) => Nat.beq n (f y) | _ => false)
end Sorts

theorem sort_in {l : List (Nat × Nat × List Nat)} {q : Nat} {s : List Nat} (h : sortAt l q = some s) : ∃ x ∈ l, x.1 ≤ q ∧ q < x.2.1 := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨a, b, s'⟩ := x
    simp only [sortAt, Bool.cond_eq_ite] at h
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h1
      exact ⟨_, .head _, h1⟩
    · obtain ⟨y, h1, h2⟩ := ih h; exact ⟨y, .tail _ h1, h2⟩

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- **The table holds** from line `E` on, as long as the thread is at lines that have an entry. -/
theorem sorted {A : Sorts} (ok : A.ok = true) {t : Thread k} {J : Nat} (hE : W.pc t J = A.E) (hk : W.ρ t J A.V ∈ sorts) : ∀ {i}, J < i → i ≤ (W.runs t).length → (∀ m, J < m → m ≤ i → (sortAt A.T (W.pc t m)).isSome) →
    W.ρ t i A.V = W.ρ t J A.V ∧ (∃ S, sortAt A.T (W.pc t i) = some S ∧ W.ρ t J A.V ∈ S) ∧ ∀ H v f, (H, v, f) ∈ A.F → W.pc t i = H → W.ρ t i v = f (W.ρ t J A.V) := by
  have T := W.way t
  unfold Sorts.ok at ok
  rw [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at ok
  -- one step
  have key : ∀ {j Sp}, j < (W.runs t).length → (sortAt A.T (W.pc t (j + 1))).isSome → W.ρ t j A.V = W.ρ t J A.V → (bif Nat.beq (W.pc t j) A.E then some sorts else sortAt A.T (W.pc t j)) = some Sp → W.ρ t J A.V ∈ Sp →
      W.ρ t (j + 1) A.V = W.ρ t J A.V ∧ (∃ S, sortAt A.T (W.pc t (j + 1)) = some S ∧ W.ρ t J A.V ∈ S) ∧ ∀ H v f, (H, v, f) ∈ A.F → W.pc t (j + 1) = H → W.ρ t (j + 1) v = f (W.ρ t J A.V) := by
    intro j Sp hj hs hv hSp hmem
    obtain ⟨Sq, hSq⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨⟨a, b, s'⟩, h1, h2, h3⟩ := sort_in hSq
    simp only at h2 h3
    have h := List.all_eq_true.1 ok.2 _ h1
    simp only [Bool.and_eq_true, blt_dec, ble_dec, decide_eq_true_eq] at h
    obtain ⟨⟨h0, hb⟩, h⟩ := h
    have h := List.all_eq_true.1 h (W.pc t (j + 1) - a) (List.mem_range.2 (show _ < b - a by omega))
    rw [show a + (W.pc t (j + 1) - a) = W.pc t (j + 1) by omega, hSq] at h
    simp only at h
    have hpr : W.pc t j ∈ predsOf (W.pc t (j + 1)) := (T.came hj (by change W.pc t (j + 1) < tlen; omega) (by change W.pc t (j + 1) ≠ 0; omega)).2
    have h := List.all_eq_true.1 h _ hpr
    rw [hSp, Bool.and_eq_true] at h
    simp only [Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq] at h
    have h4 := List.all_eq_true.1 h.2 _ hmem
    have hm : A.may (W.pc t j) (W.pc t (j + 1)) (W.ρ t J A.V) = true := by
      unfold Sorts.may
      split
      · rename_i r u hln
        split
        · rename_i c hc
          by_cases ho : usesOnly [A.V] c = true
          swap
          · simp [ho]
          by_cases hu : u = W.pc t j + 1
          · simp [hu]
          have h5 := took_br hj rfl hln hc
          have h6 : c.eval (W.ρ t j) = c.eval fun _ => W.ρ t J A.V := uses_eval (fun u hu => by rw [List.mem_singleton.1 hu]; exact hv) ho
          rw [h6] at h5
          simp only [ho, Bool.not_true, beq_dec, hu, decide_false, Bool.false_or, bne_iff_ne, ne_eq, decide_eq_decide]
          by_cases h7 : W.pc t (j + 1) = u
          · have := h5.1 (by rw [h7]; exact hu); tauto
          · have := h5.2 h7; tauto
        · rfl
      · rfl
    rw [hm, Bool.not_true, Bool.false_or, Bool.and_eq_true, any_beq, decide_eq_true_eq] at h4
    refine ⟨(keep_ans W hj ok.1 h.1).trans hv, ⟨Sq, hSq, h4.1⟩, fun H v f hF hH => ?_⟩
    have h5 := List.all_eq_true.1 h4.2 _ hF
    simp only [← hH, Nat.beq_refl, Bool.not_true, Bool.false_or] at h5
    obtain ⟨⟨v', o⟩, h6, h7⟩ := List.any_eq_true.1 h5
    rw [Bool.and_eq_true, Nat.beq_eq] at h7
    obtain ⟨rfl, h7⟩ := h7
    split at h7
    · rename_i n hn
      simp only at hn; subst hn
      rw [Nat.beq_eq] at h7
      exact (edge_far W hj rfl rfl rfl h6 rfl).trans h7
    · cases h7
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro hJ hi hs
    by_cases h : i = J
    · subst h
      exact key (by omega) (hs _ (by omega) le_rfl) rfl (by rw [hE, Nat.beq_refl]; rfl) hk
    · obtain ⟨h1, ⟨S, h2, h3⟩, -⟩ := ih (by omega) (by omega) fun m h1 h2 => hs m h1 (by omega)
      refine key (by omega) (hs _ (by omega) le_rfl) h1 (Sp := if W.pc t i = A.E then sorts else S) ?_ ?_
      · rw [beq_dec]; by_cases hc : W.pc t i = A.E <;> simp [hc, h2]
      · split <;> assumption

/-- **A word of a task, in the lines behind its load.** -/
theorem word_seen {p x m a j : Nat} {D : List (Nat × Nat)} (hx : (p, x, m, a) ∈ infos) (hD : domOk p D = true) (hD' : ∀ q, within D q = true → q ≠ p ∧ q < tlen) (hj : j < m) (h8 : x + j < 8) (hj8 : j < 8) (hdj : ((Instr.dsts (line p).2)[j]?).isSome) {t : Thread k}
    (hK : within D (lp t).K = false ∧ (lp t).K ≠ p) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : within D (W.pc t i) = true) (hl : p < 6503) : ∃ n, rnd W t i = n + 1 ∧ W.Posted t.1 n (x + j) (W.ρ t i (ans p j)) := by
  have T := W.way t
  obtain ⟨J, hJ, hJp, hin⟩ := T.since_dom hD hi h (hD' _ h).2
  have hJp : W.pc t J = p := hJp
  have hJl : J < (W.runs t).length := by omega
  obtain ⟨dj, hdj⟩ := Option.isSome_iff_exists.1 hdj
  obtain ⟨n, y, u, iu, h1, h2, h3⟩ := read_task hx hJl (hp _ hJ) (hp.mono hJ.le) hJp hj hdj h8
  have e1 : rnd W t i = rnd W t J := by
    refine cnt_idle hJ.le fun m h4 h5 h6 => ?_
    rcases Nat.lt_or_ge J m with h7 | h7
    · have := hin m h7 h5.le; rw [h6, hK.1] at this; cases this
    · obtain rfl : m = J := by omega
      exact hK.2 (h6.symm.trans hJp)
  have e2 : W.ρ t i (ans p j) = y := by
    rw [T.hold_ans (K := p) (k := j) (i := J + 1) hj8 (by unfold len; omega) hJ hi fun m h4 h5 => (hD' _ (hin m h4 h5.le)).1, ans_is W hJl (by unfold ans; omega) (by rw [hJp]; unfold ans; omega), hJp, show ans p j - ans p 0 = j by unfold ans; omega, hdj, Option.bind_some, h2]; rfl
  exact ⟨n, by omega, u, iu, by rw [e2]; exact h3⟩
end World

/-- The loaders' ways by the kind. Tokens' loader: the maps of tokens and of their scales; weights' loader: those of weights and of their scales. -/
def laS : Sorts := ⟨ans 1223 0, 1226, [(1288, 1298, sorts), (1298, 1300, [2, 3, 4]), (1300, 1303, [3, 4]), (1303, 1304, [3]), (1304, 1306, [4]), (1306, 1307, [2]), (1307, 1319, sorts), (1319, 1321, [2, 3, 4]), (1321, 1324, [3, 4]), (1324, 1325, [3]), (1325, 1327, [4]), (1327, 1328, [2]), (1328, 1336, sorts), (1336, 1338, [1, 2, 3]), (1338, 1345, [1]), (1345, 1350, [4]),
    (1350, 1382, sorts), (1382, 1389, [2]), (1389, 1450, sorts)],
  [(1307, 118176, fun y => [0, 1310720, 2621440, 3670016, 4980736].getD y 0), (1328, 119200, fun y => [0, 1572864, 2883584, 3932160, 5242880].getD y 0)]⟩
def lbS : Sorts := ⟨ans 1638 0, 1642, [(1643, 1650, sorts), (1650, 1652, [2, 3, 4]), (1652, 1655, [3, 4]), (1655, 1656, [3]), (1656, 1658, [4]), (1658, 1659, [2]), (1659, 1662, sorts), (1662, 1664, [2, 3, 4]), (1664, 1667, [3, 4]), (1667, 1668, [3]), (1668, 1670, [4]), (1670, 1671, [2]), (1671, 1721, sorts),
    (1721, 1740, [3, 4]), (1740, 1757, [1, 2]), (1757, 1780, sorts), (1780, 1800, [3, 4]), (1800, 1818, [1, 2]), (1818, 1841, sorts), (1841, 1861, [3, 4]), (1861, 1879, [1, 2]), (1879, 1902, sorts), (1902, 1922, [3, 4]), (1922, 1940, [1, 2]), (1940, 1952, sorts)],
  [(1659, 124064, fun y => [0, 1835008, 3145728, 4194304, 5505024].getD y 0), (1671, 124832, fun y => [0, 2097152, 3407872, 4456448, 5767168].getD y 0)]⟩
theorem laS_ok : laS.ok = true := by decide +kernel
theorem lbS_ok : lbS.ok = true := by decide +kernel
end Lachesis.MegaMoeEightGpus

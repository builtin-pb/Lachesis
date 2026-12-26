import Kernels.MegaMoeEightGpus.Heard
import Kernels.MegaMoeEightGpus.Unison
import Kernels.MegaMoeEightGpus.Turns
import Kernels.MegaMoeEightGpus.ArithGate
import Kernels.MegaMoeEightGpus.Ops

/-!
# The scheduler's tickets, as its lanes hear them

What a lane of a scheduler hears at the shuffles behind its draws is its pair's list of tickets, one for each of its three loops: the shared expert's first products (0), the experts' products (1), the shared expert's second ones (2). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- What a scheduler hears at a shuffle, for a pair at home on side `h`: the loop, the matrix, the side asked. -/
def hears (h : Nat) : Nat → Option (Nat × Bool × Nat)
  | 1150 => some (0, false, h)
  | 1174 => some (0, false, 1 - h)
  | 2652 => some (2, true, h)
  | 2677 => some (2, true, 1 - h)
  | 2808 => some (1, false, h)
  | 2834 => some (1, false, 1 - h)
  | 2953 => some (1, true, h)
  | 2980 => some (1, true, 1 - h)
  | 3145 => some (2, true, h)
  | 3173 => some (2, true, 1 - h)
  | _ => none
/-- Line `p` tells nothing of loop `m`. -/
def quiet (m p : Nat) : Bool := match hears 0 p with | some (m', _) => !Nat.beq m' m | none => true
def shuffles : List Nat := [1150, 1174, 2652, 2677, 2808, 2834, 2953, 2980, 3145, 3173]
theorem hears_in {h p : Nat} {x : Nat × Bool × Nat} (hx : hears h p = some x) : p ∈ shuffles := by
  unfold hears at hx; split at hx <;> first | decide | cases hx
theorem shuffles_ok : ∀ s ∈ shuffles, s < tlen ∧ 24 ≤ s ∧ (line s).2.mask.isSome = true ∧ sharedVar (ans s 0) = true ∧ ((Instr.dsts (line s).2)[0]?).isSome = true := by decide +kernel
theorem quiet_hears {m h p : Nat} {x : Nat × Bool × Nat} (hq : quiet m p = true) (hx : hears h p = some x) : x.1 ≠ m := by
  have hp := hears_in hx
  simp only [shuffles, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · cases hx
      simp only [quiet, hears, Bool.not_eq_true'] at hq
      intro h; subst h; simp at hq

/-- A line before a head was that of one of its ways in. -/
theorem Way.prev {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (T : Way e rs z st ρ) {j q : Nat} (hj : j < rs.length) (hq : (st (j + 1)).pc = q) (h0 : 0 < q ∧ q < tlen ∧ (cutOf q).isSome = true) : (st j).pc ∈ predT q := by
  have h1 := (T.came hj (by rw [hq]; exact h0.2.1) (by rw [hq]; omega)).2
  rw [hq] at h1
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 h0.2.2
  rw [hB] at h1; exact h1

namespace World
/-- The side at which a block's pair is at home. -/
def home (t : Thread k) : Nat := t.1.val / 2 % 2
theorem home_lt (t : Thread k) : home t < 2 := Nat.mod_lt _ (by decide)
/-- What record `i` hears of loop `m`. -/
def heardT (W : World k C) (t : Thread k) (m i : Nat) : List Arith.Draw := match hears (home t) (W.pc t i) with
  | some (m', two, q) => bif Nat.beq m' m then [(two, q, W.ρ t (i + 1) (ans (W.pc t i) 0) % 2 ^ 32)] else []
  | none => []
/-- **The tickets that a scheduler's lane has heard in loop `m` before record `i`.** -/
def tickets (W : World k C) (t : Thread k) (m : Nat) : Nat → List Arith.Draw
  | 0 => []
  | i + 1 => tickets W t m i ++ heardT W t m i

variable {t : Thread k} {m : Nat}
theorem heardT_quiet {i : Nat} (h : quiet m (W.pc t i) = true) : heardT W t m i = [] := by
  unfold heardT
  split
  · rename_i m' two q hx
    have : m' ≠ m := quiet_hears h hx
    rw [show Nat.beq m' m = false from by rw [Bool.eq_false_iff]; intro h; exact this (Nat.eq_of_beq_eq_true h)]; rfl
  · rfl
/-- Where nothing is told the list stays. -/
theorem tickets_same {i j : Nat} (hij : i ≤ j) (h : ∀ x, i ≤ x → x < j → quiet m (W.pc t x) = true) : tickets W t m j = tickets W t m i := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le hij with h1 | h1
    · rw [tickets, ih (by omega) fun x a b => h x a (by omega), heardT_quiet (h j (by omega) (by omega)), List.append_nil]
    · rw [h1]
theorem tickets_step {i s : Nat} {two : Bool} {q : Nat} (hs : W.pc t i = s) (hx : hears (home t) s = some (m, two, q)) : tickets W t m (i + 1) = tickets W t m i ++ [(two, q, W.ρ t (i + 1) (ans s 0) % 2 ^ 32)] := by
  rw [tickets, heardT, hs, hx]; simp
/-- An earlier list begins a later one. -/
theorem tickets_pre {i j : Nat} (hij : i ≤ j) : tickets W t m i <+: tickets W t m j := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le hij with h1 | h1
    · exact (ih (by omega)).trans (List.prefix_append ..)
    · rw [h1]

/-! ## A block of lines -/

/-- Where the thread came to its block of lines: at its head, by the same lines. -/
theorem to_head (W : World k C) {t : Thread k} {i p : Nat} (hi : i ≤ (W.runs t).length) (hp : W.pc t i = p) (hl : p < len) :
    p - headOf p ≤ i ∧ W.pc t (i - (p - headOf p)) = headOf p ∧ (∀ x, i - (p - headOf p) ≤ x → x ≤ i → W.pc t x = headOf p + (x - (i - (p - headOf p)))) ∧ ∀ v, 100000 ≤ v ∨ v < ans (headOf p) 0 → W.ρ t i v = W.ρ t (i - (p - headOf p)) v := by
  obtain ⟨g1, g2⟩ := (W.way t).stretch hi hp hl
  have hq := headOf_le p
  refine ⟨g1, by have := g2 _ le_rfl; rwa [show p - (p - headOf p) = headOf p by omega] at this, fun x h1 h2 => ?_, ?_⟩
  · have := g2 (i - x) (by omega)
    rw [show i - (i - x) = x by omega] at this
    exact this.trans (by omega)
  · rcases Nat.lt_or_eq_of_le hq with h | h
    · exact (at_head W hi hp hl rfl h).2
    · intro v _; rw [h, Nat.sub_self, Nat.sub_zero]

/-- What a line gave is still its number in the next record. -/
theorem ans_next (W : World k C) {t : Thread k} {j s : Nat} (hj : j < (W.runs t).length) (hs : s < W.pc t j) (hl : W.pc t j < len) : W.ρ t (j + 1) (ans s 0) = W.ρ t j (ans s 0) :=
  keep_ans W hj (by unfold ans; unfold len at hl; omega) (.inl (by unfold ans; omega))
/-- And at its block's later lines. -/
theorem ans_back (W : World k C) {t : Thread k} {i p s : Nat} (hi : i ≤ (W.runs t).length) (hp : W.pc t i = p) (hl : p < len) (h1 : headOf p ≤ s) (h2 : s < p) : i - (p - s) + 1 ≤ i ∧ W.pc t (i - (p - s)) = s ∧ W.ρ t i (ans s 0) = W.ρ t (i - (p - s) + 1) (ans s 0) := by
  obtain ⟨g1, g2, g3, -⟩ := (W.way t).at_ (q := s) hi hp hl h1 h2
  have g5 := (W.way t).still' (q := s + 1) hi hp hl (by omega) (by omega) (t := .var (ans s 0)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
  rw [show i - (p - (s + 1)) = i - (p - s) + 1 by omega] at g5
  exact ⟨by omega, g2, g5⟩

/-! ## Mates hear the same -/

theorem heard_mate {u : Thread k} (hm : Mate t u) {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t (i + 1)) (hp' : W.Past u (j + 1)) (h1 : (line (W.pc t i)).2.mask.isSome) (h2 : (line (W.pc u j)).2.mask.isSome) (hn : (W.st t i).meets = (W.st u j).meets) : W.pc t i = W.pc u j ∧ heardT W t m i = heardT W u m j := by
  obtain ⟨a1, -, a3⟩ := (prem W).alike hm hi hj (hp.mono (Nat.le_succ i)) (hp'.mono (Nat.le_succ j)) (W.clean hp) (W.clean hp') h1 h2 trivial hn
  have hh : home t = home u := by unfold home; rw [hm.1]
  refine ⟨a1, ?_⟩
  unfold heardT
  rw [← hh, ← a1]
  split
  · rename_i m' two q hx
    obtain ⟨-, -, -, s4, s5⟩ := shuffles_ok _ (hears_in hx)
    obtain ⟨x, hd⟩ := Option.isSome_iff_exists.1 s5
    have e1 := (W.way t).gave hi (k := 0) (r := x) hd (by decide)
    have e2 := (W.way u).gave hj (k := 0) (r := x) (by rw [show (W.st u j).pc = W.pc t i from a1.symm]; exact hd) (by decide)
    have e3 := a3 0 x hd s4
    rw [show W.ρ t (i + 1) (ans (W.pc t i) 0) = W.ρ u (j + 1) (ans (W.pc t i) 0) by
      rw [show W.ρ t (i + 1) (ans (W.pc t i) 0) = _ from e1, e3, a1]; exact e2.symm]
  · rfl

/-- **Lanes of one warp that have met as often have heard the same.** -/
theorem tickets_mate {u : Thread k} (hm : Mate t u) : ∀ {i j : Nat}, i ≤ (W.runs t).length → j ≤ (W.runs u).length → W.Past t i → W.Past u j → (W.st t i).meets = (W.st u j).meets → tickets W t m i = tickets W u m j := by
  -- a record that is no meeting tells nothing, and counts for none
  have still : ∀ {v : Thread k} {i : Nat}, i < (W.runs v).length → ¬(line (W.pc v i)).2.mask.isSome → (W.st v (i + 1)).meets = (W.st v i).meets ∧ tickets W v m (i + 1) = tickets W v m i := fun {v i} hi h => by
    refine ⟨(W.nx (List.getElem?_eq_getElem hi)).meets0 (by simpa using h), ?_⟩
    rw [tickets, heardT]
    split
    · rename_i hx; exact absurd (shuffles_ok _ (hears_in hx)).2.2.1 h
    · exact List.append_nil _
  have count : ∀ {v : Thread k} {i : Nat}, i < (W.runs v).length → W.Past v (i + 1) → (line (W.pc v i)).2.mask.isSome → (W.st v (i + 1)).meets = (W.st v i).meets + 1 := fun {v i} hi hp h =>
    (prem W).counts (List.getElem?_eq_getElem hi) h trivial (hp.mono (Nat.le_succ i)) (W.clean (hp.mono (Nat.le_succ i)))
  have none0 : ∀ {v : Thread k}, ∀ {i : Nat}, i ≤ (W.runs v).length → W.Past v i → (W.st v i).meets = 0 → tickets W v m i = [] := fun {v} {i} => by
    induction i with
    | zero => intro _ _ _; rfl
    | succ i ih =>
      intro hi hp h0
      by_cases h : (line (W.pc v i)).2.mask.isSome
      · have := count hi hp h; omega
      · obtain ⟨a, b⟩ := still hi h; rw [b]; exact ih (by omega) (hp.mono (Nat.le_succ i)) (by omega)
  have start : ∀ v : Thread k, (W.st v 0).meets = 0 := fun v => by rw [(W.tape v).start.1]; rfl
  intro i
  induction i with
  | zero => intro j _ hj _ hp' h; rw [none0 hj hp' (by rw [← h]; exact start t)]; rfl
  | succ i ih =>
    intro j hi hj hp hp' h
    by_cases h1 : (line (W.pc t i)).2.mask.isSome
    · have c1 := count hi hp h1
      -- back to the mate's meeting
      induction j with
      | zero => have := start u; omega
      | succ j ihj =>
        by_cases h2 : (line (W.pc u j)).2.mask.isSome
        · have c2 := count hj hp' h2
          rw [tickets, tickets, ih (by omega) (by omega) (hp.mono (Nat.le_succ i)) (hp'.mono (Nat.le_succ j)) (by omega), (heard_mate hm hi hj hp hp' h1 h2 (by omega)).2]
        · obtain ⟨a, b⟩ := still hj h2
          rw [b]; exact ihj (by omega) (hp'.mono (Nat.le_succ j)) (by omega)
    · obtain ⟨a, b⟩ := still hi h1
      rw [b]; exact ih (by omega) hj (hp.mono (Nat.le_succ i)) hp' (by omega)
/-- So of two lanes of a warp one has heard the beginning of what the other has. -/
theorem tickets_order {u : Thread k} (hm : Mate t u) {i j : Nat} (hi : i ≤ (W.runs t).length) (hj : j ≤ (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u j) (h : (W.st t i).meets ≤ (W.st u j).meets) : tickets W t m i <+: tickets W u m j := by
  have : ∀ {j}, j ≤ (W.runs u).length → W.Past u j → (W.st t i).meets ≤ (W.st u j).meets → ∃ j' ≤ j, (W.st u j').meets = (W.st t i).meets := by
    clear hj hp' h
    intro j
    induction j with
    | zero =>
      intro _ _ h
      have : (W.st u 0).meets = 0 := by rw [(W.tape u).start.1]; rfl
      exact ⟨0, le_rfl, by omega⟩
    | succ j ih =>
      intro hj hp' h
      rcases Nat.lt_or_eq_of_le h with h1 | h1
      · by_cases h2 : (line (W.pc u j)).2.mask.isSome
        · have := (prem W).counts (List.getElem?_eq_getElem hj) h2 trivial (hp'.mono (Nat.le_succ j)) (W.clean (hp'.mono (Nat.le_succ j)))
          obtain ⟨j', a, b⟩ := ih (by omega) (hp'.mono (Nat.le_succ j)) (by omega); exact ⟨j', by omega, b⟩
        · have := (W.nx (List.getElem?_eq_getElem hj)).meets0 (by simpa using h2)
          obtain ⟨j', a, b⟩ := ih (by omega) (hp'.mono (Nat.le_succ j)) (by omega); exact ⟨j', by omega, b⟩
      · exact ⟨j + 1, le_rfl, h1.symm⟩
  obtain ⟨j', a, b⟩ := this hj hp' h
  rw [tickets_mate hm hi (a.trans hj) hp (hp'.mono a) b.symm]
  exact tickets_pre a
end World
end Lachesis.MegaMoeEightGpus

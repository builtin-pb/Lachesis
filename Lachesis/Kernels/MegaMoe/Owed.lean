import Kernels.MegaMoe.Fine

/-! # Which of the numbers owed a warp knows of itself

A parameter, a quotient, a loop's count; and what its lanes tell each other at a meeting, by induction on the meetings. What is left, `loads`, is read from memory. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- What is left: numbers read from memory, and the rows they lead to. -/
def loads : List (Nat × Iv) := [(2660, ⟨0, 0, 4294967295, 1, 0⟩), (2868, ⟨0, 0, 18446744073709551615, 1, 0⟩), (5116, ⟨0, 0, 18446744073709551615, 1, 0⟩), (5404, ⟨0, 0, 4294967295, 1, 0⟩), (9252, ⟨0, 0, 4294967295, 1, 0⟩), (39764, ⟨0, 0, 4294967295, 1, 0⟩), (39820, ⟨0, 0, 4294967295, 1, 0⟩), (39876, ⟨0, 0, 4294967295, 1, 0⟩), (39932, ⟨0, 0, 4294967295, 1, 0⟩), (39988, ⟨0, 0, 4294967295, 1, 0⟩), (40924, ⟨0, 0, 4294967295, 1, 0⟩), (40980, ⟨0, 0, 4294967295, 1, 0⟩), (41036, ⟨0, 0, 4294967295, 1, 0⟩), (41092, ⟨0, 0, 4294967295, 1, 0⟩), (41148, ⟨0, 0, 4294967295, 1, 0⟩), (42092, ⟨0, 0, 4294967295, 1, 0⟩), (42148, ⟨0, 0, 4294967295, 1, 0⟩), (42204, ⟨0, 0, 4294967295, 1, 0⟩), (42260, ⟨0, 0, 4294967295, 1, 0⟩), (42316, ⟨0, 0, 4294967295, 1, 0⟩), (43772, ⟨0, 0, 4294967295, 1, 0⟩), (23468, ⟨0, 0, 87, 1, 0⟩), (23532, ⟨0, 0, 15, 1, 0⟩), (11140, ⟨0, 0, 87, 1, 0⟩), (105632, ⟨0, 0, 147, 1, 0⟩), (110243, ⟨0, 0, 17279, 1, 0⟩), (105127, ⟨0, 0, 17279, 1, 0⟩)]

/-- A number changes at the line that gives it. -/
theorem ans_change (W : World k d C) {t : Thread k} {j v : Nat} (hj : j < (W.runs t).length) (hv : v < 100000) (hc : W.ρ t (j + 1) v ≠ W.ρ t j v) : ans (W.pc t j) 0 ≤ v ∧ v < ans (W.pc t j) 8 ∧ W.ρ t (j + 1) v = (((Instr.dsts (line (W.pc t j)).2)[v - ans (W.pc t j) 0]?).bind (W.st t (j + 1)).regs).getD 0 := by
  have h : ¬(v < ans (W.pc t j) 0 ∨ ans (W.pc t j) 8 ≤ v) := fun h => hc (keep_ans W hj hv h)
  have h1 : ans (W.pc t j) 0 ≤ v ∧ v < ans (W.pc t j) 8 := by omega
  refine ⟨h1.1, h1.2, ?_⟩
  have T := W.way t
  have e : W.ρ t (j + 1) v = bump (W.pc t j) (W.st t (j + 1)) (W.ρ t j) v := by
    rw [T.move hj, enter_other fun B hB => ?_]
    by_contra ho
    have ho : ownBy (W.pc t (j + 1)) v = true := by unfold ownBy; rw [show cutOf (W.pc t (j + 1)) = some B from hB]; exact Bool.eq_true_of_not_eq_false ho
    rcases T.goes hj with h2 | ⟨h2, -⟩
    · unfold ownBy at ho; rw [show W.pc t (j + 1) = len from h2, show cutOf len = none by decide +kernel] at ho; cases ho
    · have := T.owned ho ((T.nx hj).on.1.next h2).2.1; omega
  rw [e]; simp only [bump, h1, and_self, ite_true]

namespace World
/-- **What a lane hears at a shuffle** is a mate's number at the same line. -/
theorem shfl_gives {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hd : W.Done t i) {md : ShflMode} {x p : Nat} {a b c m : Src Nat} (hl : line (W.pc t i) = (none, .shfl md x p a b c m)) (hxp : x ≠ p) :
    ∃ (u : Thread k) (i' : Nat) (tm : Term), i' < (W.runs u).length ∧ W.Past u i' ∧ (W.st u i').meets = (W.st t i).meets ∧ W.pc u i' = W.pc t i ∧ rd (bankAt (W.pc t i)) a = some tm ∧ (W.st t (i + 1)).regs x = some (tm.eval (W.ρ u i') % 2 ^ 32) := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hf := W.all_good hr (by rw [hl]; rfl) hd hp
  obtain ⟨told, pick, hs⟩ := N.took hl hf
  have hs0 := hs
  simp only [Instr.step] at hs
  replace hs := bind_iff.1 hs; obtain ⟨va, hva, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨vb, -, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨vc, -, hs⟩ := hs
  obtain ⟨u0, h1, h2, h3⟩ := meet_gives (by fullmask) hs hf
  obtain ⟨f, h4, rfl⟩ := Option.map_eq_some_iff.1 h1
  have hsite := meet_site hs hf h4
  obtain ⟨sm, v, hw⟩ := meet_wait (by fullmask) hs hf
  obtain ⟨u, i', r', g1, g2, g3, g4, g5, g6, g7, y', g8⟩ := offer_of hr hd ⟨1, sm, v, hw⟩ h3 h4
  obtain ⟨-, -, -, g9, -⟩ := meets_at g4 g8
  have hpc : W.pc u i' = W.pc t i := g7.trans hsite
  have hiu := (List.getElem?_eq_some_iff.1 g4).1
  have hlu : line (W.pc u i') = (none, .shfl md x p a b c m) := by rw [hpc]; exact hl
  have g10 := g9 (by rw [hlu]; rfl)
  rw [hlu] at g10
  obtain ⟨tm, h5, h6⟩ := (W.nx g4).reads hlu a (by simp [Instr.srcs])
  refine ⟨u, i', tm, hiu, g5, g6, hpc, by rw [← hpc]; exact h5, ?_⟩
  rw [h2]
  simp only [argOf, h6, Option.map_some, Option.some.injEq] at g10
  simp only [set_regs, hxp, ite_false, ite_true, g10]

/-- What a lane hears at a reduction: each offer is a mate's number at the same line. -/
theorem red_gives {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hd : W.Done t i) {o : AluOp} {e x : Nat} {a m : Src Nat} (hl : line (W.pc t i) = (none, .redux o e x a m)) :
    ∃ ins : Offers, (W.st t (i + 1)).regs x = some (reduxOf o e ins) ∧ ∀ q f, ins q = some f → ∃ (u : Thread k) (i' : Nat) (tm : Term), i' < (W.runs u).length ∧ W.Past u i' ∧ (W.st u i').meets = (W.st t i).meets ∧ W.pc u i' = W.pc t i ∧ rd (bankAt (W.pc t i)) a = some tm ∧ f.arg = tm.eval (W.ρ u i') % 2 ^ 32 := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hf := W.all_good hr (by rw [hl]; rfl) hd hp
  obtain ⟨told, pick, hs⟩ := N.took hl hf
  simp only [Instr.step] at hs
  replace hs := bind_iff.1 hs; obtain ⟨va, hva, hs⟩ := hs
  obtain ⟨u0, h1, h2, h3⟩ := meet_gives (by fullmask) hs hf
  cases h1
  refine ⟨told.ins, by rw [h2]; simp [set_regs], fun q f h4 => ?_⟩
  have hsite := meet_site hs hf h4
  obtain ⟨sm, v, hw⟩ := meet_wait (by fullmask) hs hf
  obtain ⟨u, i', r', g1, g2, g3, g4, g5, g6, g7, y', g8⟩ := offer_of hr hd ⟨1, sm, v, hw⟩ h3 h4
  obtain ⟨-, -, -, g9, -⟩ := meets_at g4 g8
  have hpc : W.pc u i' = W.pc t i := g7.trans hsite
  have hiu := (List.getElem?_eq_some_iff.1 g4).1
  have hlu : line (W.pc u i') = (none, .redux o e x a m) := by rw [hpc]; exact hl
  obtain ⟨tm, h5, h6⟩ := (W.nx g4).reads hlu a (by simp [Instr.srcs])
  have hvu := (meets_at g4 g8).2.2.2.2
  obtain ⟨told', pick', hs'⟩ := (W.nx g4).step_of hlu hvu
  simp only [Instr.step] at hs'
  replace hs' := bind_iff.1 hs'; obtain ⟨vb, hvb, hs'⟩ := hs'
  rw [h6] at hvb; cases hvb
  exact ⟨u, i', tm, hiu, g5, g6, hpc, by rw [← hpc]; exact h5, congrArg Offer.arg (meet_arg hs' (by simp) g8).1⟩

/-- What a line of arithmetic gave. -/
theorem alu_gives {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {o : AluOp} {x : Nat} {xs : List (Src Nat)} (hl : line (W.pc t i) = (none, .alu o x xs)) :
    ∃ n vs, (W.st t (i + 1)).regs x = some n ∧ xs.mapM ((W.st t i).val (env k d t)) = some vs ∧ o.gives vs n = true := by
  have hv := plain_valid hi hp (by rw [hl]; rfl)
  obtain ⟨told, pick, hs⟩ := (W.nx (List.getElem?_eq_getElem hi)).step_of hl hv
  simp only [Instr.step] at hs
  replace hs := bind_iff.1 hs; obtain ⟨vs, h1, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨_, h2, hs⟩ := hs
  have h2 := (guard_iff.1 h2).2
  have hs := (Prod.mk.inj (Option.some.inj hs)).2
  exact ⟨pick.num 0, vs, by rw [← hs]; simp [TState.adv, TState.set], h1, h2⟩

/-- A ballot is a word. -/
theorem vote_gives {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hd : W.Done t i) {x : Nat} {a m : Src Nat} {n : Bool} (hl : line (W.pc t i) = (none, .vote .ballot x a n m)) :
    ∃ ins : Offers, (W.st t (i + 1)).regs x = some (voteOf .ballot ins) := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hf := W.all_good hr (by rw [hl]; rfl) hd hp
  obtain ⟨told, pick, hs⟩ := N.took hl hf
  simp only [Instr.step] at hs
  replace hs := bind_iff.1 hs; obtain ⟨va, hva, hs⟩ := hs
  obtain ⟨u0, h1, h2, h3⟩ := meet_gives (by fullmask) hs hf
  cases h1
  exact ⟨told.ins, by rw [h2]; simp [set_regs]⟩
end World

theorem fold_sum {l : List Nat} {B : Nat} (h : ∀ x ∈ l, x ≤ B) : ∀ {a : Nat}, l.foldl (fun a y => AluOp.apply (.add 32) [a, y]) a ≤ a + l.length * B := by
  induction l with
  | nil => intro a; simp
  | cons x l ih =>
    intro a
    rw [List.foldl_cons, op_add]
    refine (ih fun y hy => h y (.tail _ hy)).trans ?_
    have := h x (.head _)
    have h2 := Nat.mod_le (a + x) (2 ^ 32)
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
theorem redux_add {ins : Offers} {B : Nat} (h : ∀ q f, ins q = some f → f.arg ≤ B) : reduxOf (.add 32) 0 ins ≤ 32 * B := by
  unfold reduxOf
  refine (fold_sum (B := B) fun x hx => ?_).trans ?_
  · obtain ⟨q, -, hq⟩ := List.mem_filterMap.1 hx
    obtain ⟨f, h1, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact h q f h1
  · rw [Nat.zero_add]
    exact Nat.mul_le_mul_right _ ((List.length_filterMap_le ..).trans (by simp))
theorem redux_min {ins : Offers} : reduxOf (.min 32 false) 4294967295 ins ≤ 4294967295 := by
  unfold reduxOf
  generalize ((List.finRange 32).filterMap fun k => (ins k).map (·.arg)) = l
  have : ∀ (l : List Nat) (a : Nat), a ≤ 4294967295 → l.foldl (fun a y => AluOp.apply (.min 32 false) [a, y]) a ≤ 4294967295 := by
    intro l
    induction l with
    | nil => intro a h; exact h
    | cons x l ih => intro a h; rw [List.foldl_cons, op_min]; exact ih _ (by omega)
  exact this l _ le_rfl
theorem ballot_lt {ins : Offers} : voteOf .ballot ins ≤ 4294967295 := by
  unfold voteOf
  have key : ∀ (l : List (Fin 32)) (a : Nat), l.foldl (fun a k => a + 2 ^ k.val) a = a + (l.map fun k => 2 ^ k.val).sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x l ih => intro a; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Nat.add_assoc]
  rw [key, Nat.zero_add]
  refine le_trans ((List.Sublist.map _ List.filter_sublist).sum_le_sum fun _ _ => Nat.zero_le _) ?_
  decide +kernel

deriving instance DecidableEq for Iv

/-- The shuffles' numbers. -/
def shfls : List (Nat × Iv) := owed.filter fun x => [3380, 3852, 5068, 6012, 3844, 6004].any (Nat.beq x.1)
def others : List (Nat × Iv) := owed.filter fun x => [2084, 43516, 2500, 2596, 7108, 43468, 2940, 5260, 5420, 5324, 5212, 5220, 7012, 5292, 144544].any (Nat.beq x.1)
theorem owed_split : ∀ x ∈ owed, x ∈ loads ∨ x ∈ shfls ∨ x ∈ others := by decide +kernel
def shflOk (x : Nat × Iv) : Bool := Nat.ble 118 ((x.1 - 100) / 8) && Nat.beq (ans ((x.1 - 100) / 8) 0) x.1 && match line ((x.1 - 100) / 8) with
  | (none, .shfl _ d p a _ _ _) => !(Nat.beq d p) && (rd (bankAt ((x.1 - 100) / 8)) a).any fun tm => (rngAt (allAt facts (ranges ++ owed) ((x.1 - 100) / 8)) ((x.1 - 100) / 8) [] (.part tm 0 32)).any (·.le x.2)
  | _ => false
theorem shfls_ok : (shfls.all shflOk) = true := by decide +kernel

theorem num_ok (W : World k d C) {t : Thread k} {v hi : Nat} (h : v ≤ hi) : InIv (starts k t) v ⟨0, 0, hi, 1, 0⟩ := upto_ok (starts_ok W t) h

theorem others_list : others = [(144544, ⟨0, 0, 159, 1, 0⟩), (2084, ⟨0, 0, 17280, 1, 0⟩), (43516, ⟨0, 0, 17280, 1, 0⟩), (2500, ⟨0, 0, 0, 4294967296, 0⟩), (2596, ⟨0, 0, 0, 4294967296, 0⟩), (2940, ⟨0, 0, 4294967295, 1, 0⟩), (5212, ⟨0, 0, 32, 1, 0⟩), (5220, ⟨0, 0, 4294967295, 1, 0⟩), (5260, ⟨0, 0, 4294967295, 1, 0⟩), (5292, ⟨0, 0, 4294967295, 1, 0⟩), (5324, ⟨0, 0, 4294967295, 1, 0⟩), (5420, ⟨0, 0, 4294967295, 1, 0⟩), (7012, ⟨0, 0, 572662304, 1, 0⟩), (7108, ⟨0, 0, 0, 4294967296, 0⟩), (43468, ⟨0, 0, 0, 4294967296, 0⟩)] := by decide +kernel
def redOk (K B : Nat) : Bool := Nat.ble 118 K && Nat.ble 24 K && match line K with
  | (none, .redux o e _ a _) => decide (o = .add 32) && Nat.beq e 0 && (rd (bankAt K) a).any fun tm => (rngAt (allAt facts (ranges ++ owed) K) K [] (.part tm 0 32)).any (·.le ⟨0, 0, B, 1, 0⟩)
  | _ => false
theorem reds_ok : redOk 639 1 = true ∧ redOk 864 17895697 = true := by constructor <;> decide +kernel

theorem div_gives {x y n : Nat} (h : AluOp.gives (.div 32 false) [x, y] n = true) : n ≤ 4294967295 := by
  have e1 : AluOp.gives (.div 32 false) [x, y] n = (match (if y % 2 ^ 32 = 0 then some (fun n => decide (n < 2 ^ 32)) else none : Option (Nat → Bool)) with | some ok => ok n | none => n == x % 2 ^ 32 / (y % 2 ^ 32)) := rfl
  rw [e1] at h
  split at h
  · rename_i ok heq
    split at heq
    · cases heq; have := of_decide_eq_true h; omega
    · cases heq
  · rw [beq_iff_eq] at h
    have h1 := Nat.div_le_self (x % 2 ^ 32) (y % 2 ^ 32)
    omega
theorem fns_gives {a c n : Nat} (h : AluOp.gives .fns [a, 0, c] n = true) : n ≤ 4294967295 := by
  have e1 : AluOp.gives .fns [a, 0, c] n = (match (if 32 ≤ 0 % 2 ^ 32 then some (fun _ => false) else if c % 2 ^ 32 = 2 ^ 31 then some (fun n => decide (n < 2 ^ 32)) else none : Option (Nat → Bool)) with | some ok => ok n | none => n == AluOp.apply .fns [a, 0, c]) := rfl
  rw [e1, ite_eq_right (by decide)] at h
  split at h
  · rename_i ok heq
    split at heq
    · cases heq; have := of_decide_eq_true h; omega
    · cases heq
  · rw [beq_iff_eq] at h
    have key : ∀ (l : List Nat) (m : Nat), (∀ q ∈ l, q < 32) → l.getD m (2 ^ 32 - 1) ≤ 4294967295 := by
      intro l m hl
      rw [List.getD_eq_getElem?_getD]
      cases hq : l[m]? with
      | none => rw [Option.getD_none]; decide
      | some q => have := hl q (List.mem_of_getElem? hq); rw [Option.getD_some]; omega
    rw [h]
    refine key _ _ fun q hq => ?_
    split at hq
    · exact List.mem_range.1 (List.mem_filter.1 (List.mem_reverse.1 hq)).1
    · exact List.mem_range.1 (List.mem_filter.1 hq).1
theorem field_zero {a : Nat} (h : a.field 8 580 = 0) : a.field 584 4 = 0 := by
  unfold Nat.field at *
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
  rw [show 584 = 8 + 576 from rfl, Nat.pow_add, ← Nat.div_div_eq_div_mul, hq, show 580 = 576 + 4 from rfl, Nat.pow_add, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_right]

theorem two_vals {f : Src Nat → Option Nat} {a b : Src Nat} {vs : List Nat} (h : [a, b].mapM f = some vs) : ∃ x y, vs = [x, y] := by
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨x, -, _, ⟨y, -, _, rfl, rfl⟩, rfl⟩ := h; exact ⟨x, y, rfl⟩
theorem three_vals {e : Env Nat Loc} {s : State} {a b : Nat} {vs : List Nat} (h : [.reg a, .imm 0, .reg b].mapM (s.val e) = some vs) : ∃ x y, vs = [x, 0, y] := by
  simp only [List.mapM_cons, List.mapM_nil, TState.val, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨x, -, _, ⟨_, rfl, _, ⟨y, -, _, rfl, rfl⟩, rfl⟩, rfl⟩ := h; exact ⟨x, y, rfl⟩

/-- A head's own number changes only on coming to it. -/
theorem head_change (W : World k d C) {t : Thread k} {j v q : Nat} (hj : j < (W.runs t).length) (hv : 100000 ≤ v) (ho : ((List.range len).all fun p => !ownBy p v || Nat.beq p q) = true) (hc : W.ρ t (j + 1) v ≠ W.ρ t j v) : W.pc t (j + 1) = q := by
  have T := W.way t
  have h : ownBy (W.pc t (j + 1)) v = true := by
    by_contra h
    have h : ownBy (W.st t (j + 1)).pc v = false := Bool.eq_false_iff.2 h
    refine hc (T.keep hj (fun h => ?_) h)
    have := (T.nx hj).lt; unfold ans at h; unfold len at this; omega
  rcases T.goes hj with h1 | ⟨h1, -⟩
  · unfold ownBy at h; rw [show W.pc t (j + 1) = len from h1, show cutOf len = none by decide +kernel] at h; cases h
  · have h2 := List.all_eq_true.1 ho _ (List.mem_range.2 ((T.nx hj).on.1.next h1).2.1)
    change (!ownBy (W.pc t (j + 1)) v || Nat.beq (W.pc t (j + 1)) q) = true at h2
    rw [h] at h2; simpa using h2

namespace World
/-- An offer at a sum is in the range of the text's. -/
theorem red_arg {n : Nat} (ih : ∀ m < n, ∀ (t : Thread k) (i : Nat), (W.st t i).meets ≤ m → i ≤ (W.runs t).length → W.Past t i → Owed W t i) {t : Thread k} {i j : Nat} (hjl : j < (W.runs t).length) (hi : i ≤ (W.runs t).length) (hj : j < i) (hpj : W.Past t j) (hmask : (line (W.pc t j)).2.mask.isSome) (hm : (W.st t i).meets ≤ n)
    {B : Nat} (hok : redOk (W.pc t j) B = true) {o : AluOp} {e x : Nat} {a m : Src Nat} (hl : line (W.pc t j) = (none, .redux o e x a m)) {u : Thread k} {i' : Nat} {tm : Term} (g1 : i' < (W.runs u).length) (g2 : W.Past u i') (g3 : (W.st u i').meets = (W.st t j).meets) (g4 : W.pc u i' = W.pc t j) (g5 : rd (bankAt (W.pc t j)) a = some tm) :
    tm.eval (W.ρ u i') % 2 ^ 32 ≤ B := by
  unfold redOk at hok
  rw [hl] at hok
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at hok
  obtain ⟨⟨h118, -⟩, -, hok⟩ := hok
  obtain ⟨tm', e1, e2⟩ := (Option.any_eq_true _ _).1 hok
  obtain rfl := Option.some.inj (g5.symm.trans e1)
  obtain ⟨r, e3, e4⟩ := (Option.any_eq_true _ _).1 e2
  have hmeets : (W.st u i').meets < n := by
    rw [g3]
    have h1 : (W.st t (j + 1)).meets = (W.st t j).meets + 1 := (prem W).counts (List.getElem?_eq_getElem hjl) hmask trivial hpj (W.clean hpj)
    have T := W.way t
    have h2 := T.mono T.code T.small (i := j + 1) (j := i) (by omega) hi
    omega
  have hK := known_at g1 g2 (ih _ hmeets u i' le_rfl g1.le g2) (by rw [g4]; exact h118)
  rw [g4] at hK
  have e5 := (inIv_zero (starts_ok W u) (le_ok (hK.at_ (starts_ok W u) (by simp) e3) e4) rfl).2.1
  simp only [Term.eval, bits, Nat.pow_zero, Nat.div_one] at e5
  exact e5
/-- **A warp's own numbers are in their ranges**, if those read from memory are. -/
theorem owed_of (GL : ∀ (t : Thread k) (j : Nat), j < (W.runs t).length → W.Past t (j + 1) → Owed W t j → ∀ x ∈ loads, W.ρ t (j + 1) x.1 ≠ W.ρ t j x.1 → InIv (starts k t) (W.ρ t (j + 1) x.1) x.2) : ∀ (n : Nat) (t : Thread k) (i : Nat), (W.st t i).meets ≤ n → i ≤ (W.runs t).length → W.Past t i → Owed W t i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t i
  induction i with
  | zero => intro _ _ _ j hj; omega
  | succ i0 iih =>
  intro hm hi hp
  have O := iih (((W.way t).mono (W.way t).code (W.way t).small (Nat.le_succ i0) hi).trans hm) (by omega) (hp.mono (Nat.le_succ i0))
  intro j hj x hx hne
  by_cases hji : j < i0
  · exact O j hji x hx hne
  obtain rfl : j = i0 := by omega
  obtain ⟨i, hi0⟩ : ∃ i, i = j + 1 := ⟨_, rfl⟩
  rw [← hi0] at hm hi hp hj
  have hjl : j < (W.runs t).length := by omega
  have hpj : W.Past t j := hp.mono hj.le
  have hd : W.Done t j := hp j hj
  have T := W.way t
  rcases owed_split x hx with h | h | h
  · exact GL t j hjl (hi0 ▸ hp) O x h hne
  · -- a shuffle
    have hok := List.all_eq_true.1 shfls_ok x h
    unfold shflOk at hok
    simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at hok
    obtain ⟨⟨h118, hv⟩, hok⟩ := hok
    split at hok
    swap
    · cases hok
    rename_i md dd pp a b c m hl
    rw [Bool.and_eq_true, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at hok
    obtain ⟨hdp, hok⟩ := hok
    have hlow : (x.1 - 100) / 8 < len := by
      by_contra hc
      have : line ((x.1 - 100) / 8) = (none, .exit) ∨ (x.1 - 100) / 8 < len := by
        have : ∀ x ∈ shfls, (x.1 - 100) / 8 < len := by decide +kernel
        exact .inr (this x h)
      rcases this with h | h
      · rw [hl] at h; cases h
      · exact hc h
    have hv5 : x.1 < 100000 := by rw [← hv]; unfold ans; unfold len at hlow; omega
    obtain ⟨c1, c2, c3⟩ := ans_change W hjl hv5 hne
    have hpc : W.pc t j = (x.1 - 100) / 8 := by unfold ans at c1 c2 hv; omega
    rw [← hpc] at hl hok h118 hv
    obtain ⟨u, i', tm, g1, g2, g3, g4, g5, g6⟩ := shfl_gives hjl hpj hd hl hdp
    obtain ⟨tm', e1, e2⟩ := (Option.any_eq_true _ _).1 hok
    obtain rfl := Option.some.inj (g5.symm.trans e1)
    obtain ⟨r, e3, e4⟩ := (Option.any_eq_true _ _).1 e2
    have hmeets : (W.st u i').meets < n := by
      rw [g3]
      have h1 : (W.st t (j + 1)).meets = (W.st t j).meets + 1 := (prem W).counts (List.getElem?_eq_getElem hjl) (by rw [hl]; rfl) trivial hpj (W.clean hpj)
      have h2 := T.mono T.code T.small (i := j + 1) (j := i) (by omega) hi
      omega
    have hO := ih _ hmeets u i' le_rfl g1.le g2
    have hK := known_at g1 g2 hO (by rw [g4]; exact h118)
    rw [g4] at hK
    have e5 := le_ok (hK.at_ (starts_ok W u) (by simp) e3) e4
    have e6 : W.ρ t (j + 1) x.1 = tm.eval (W.ρ u i') % 2 ^ 32 := by
      rw [c3, hl, ← hv, Nat.sub_self]
      change ((W.st t (j + 1)).regs dd).getD 0 = _
      rw [g6]; rfl
    rw [e6]
    have e7 : (Term.part tm 0 32).eval (W.ρ u i') = tm.eval (W.ρ u i') % 2 ^ 32 := by simp only [Term.eval, bits, Nat.pow_zero, Nat.div_one]
    rw [e7] at e5
    -- the ranges of numbers count from nothing
    have hb0 : x.2.b = 0 := by
      have : ∀ x ∈ shfls, x.2.b = 0 := by decide +kernel
      exact this x h
    obtain ⟨y, f1, f2⟩ := e5
    refine ⟨y, ?_, f2⟩
    rw [f1, hb0]; rfl
  · rw [others_list] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hq := head_change W hjl (v := 144544) (q := 3590) (by decide) (by decide +kernel) hne
      obtain ⟨a1, a2, -⟩ := loop3590 (i := j + 1) (by omega) (hp.mono (by omega)) hq
      have hf := (fit (t := t) (i := j + 1) (by omega) (hp.mono (by omega)) (by rw [hq]; decide)).1
      have hw : W.ρ t (j + 1) 284 < 16 := by rw [hf.base 284 rfl]; exact W.wp_lt t
      change InIv _ (W.ρ t (j + 1) 144544) _
      rw [a2]; exact num_ok W (by omega)
    · obtain ⟨c1, c2, c3⟩ := ans_change W hjl (by decide) hne
      have hpc : W.pc t j = 248 := by unfold ans at c1 c2; omega
      have h1 := World.param p248 hjl hd hpj hpc
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 173).getD 0) _
      rw [h1]
      exact num_ok W ((Nat.mod_le ..).trans ((Nat.div_le_self ..).trans (out_room W).2.2.2))
    · obtain ⟨c1, c2, c3⟩ := ans_change W hjl (by decide) hne
      have hpc : W.pc t j = 5427 := by unfold ans at c1 c2; omega
      have h1 := World.param p5427 hjl hd hpj hpc
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 4945).getD 0) _
      rw [h1]
      exact num_ok W ((Nat.mod_le ..).trans ((Nat.div_le_self ..).trans (out_room W).2.2.2))
    · obtain ⟨c1, c2, c3⟩ := ans_change W hjl (by decide) hne
      have hpc : W.pc t j = 300 := by unfold ans at c1 c2; omega
      have h1 := World.param p300 hjl hd hpj hpc
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 214).getD 0) _
      rw [h1]
      rw [show (k.arg 3).field 584 4 = 0 from field_zero W.set.host.buffer.2]; exact ⟨0, rfl, le_rfl, le_rfl, rfl⟩
    · obtain ⟨c1, c2, c3⟩ := ans_change W hjl (by decide) hne
      have hpc : W.pc t j = 312 := by unfold ans at c1 c2; omega
      have h1 := World.param p312 hjl hd hpj hpc
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 222).getD 0) _
      rw [h1]
      rw [show (k.arg 3).field 584 4 = 0 from field_zero W.set.host.buffer.2]; exact ⟨0, rfl, le_rfl, le_rfl, rfl⟩
    · obtain ⟨c1, c2, c3⟩ := ans_change W hjl (by decide) hne
      have hpc : W.pc t j = 355 := by unfold ans at c1 c2; omega
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans (show line 355 = (none, .alu (.div 32 false) 257 [.reg 256, .reg 254]) by decide +kernel)
      obtain ⟨n', vs, h1, h2, h3⟩ := alu_gives hjl hpj hl
      obtain ⟨y1, y2, rfl⟩ := two_vals h2
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 257).getD 0) _
      rw [h1]; exact num_ok W (div_gives h3)
    · obtain ⟨c1, c2, c3⟩ := ans_change W hjl (by decide) hne
      have hpc : W.pc t j = 639 := by unfold ans at c1 c2; omega
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans (show line 639 = (none, .redux (.add 32) 0 476 (.reg 474) (.reg 475)) by decide +kernel)
      obtain ⟨ins, h1, h2⟩ := red_gives hjl hpj hd hl
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 476).getD 0) _
      rw [h1]
      refine num_ok W ((redux_add (B := 1) fun q f hq => ?_).trans (by decide))
      obtain ⟨u, i', tm, g1, g2, g3, g4, g5, g6⟩ := h2 q f hq
      rw [g6]
      exact red_arg ih hjl hi hj hpj (by rw [hl]; rfl) hm (by rw [hpc]; exact reds_ok.1) hl g1 g2 g3 g4 g5
    · obtain ⟨c1, c2, c3⟩ := ans_change W hjl (by decide) hne
      have hpc : W.pc t j = 640 := by unfold ans at c1 c2; omega
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans (show line 640 = (none, .redux (.min 32 false) 4294967295 477 (.reg 472) (.reg 475)) by decide +kernel)
      obtain ⟨ins, h1, -⟩ := red_gives hjl hpj hd hl
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 477).getD 0) _
      rw [h1]; exact num_ok W redux_min
    · obtain ⟨c1, c2, c3⟩ := ans_change W hjl (by decide) hne
      have hpc : W.pc t j = 645 := by unfold ans at c1 c2; omega
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans (show line 645 = (none, .alu (.div 32 false) 481 [.reg 470, .reg 476]) by decide +kernel)
      obtain ⟨n', vs, h1, h2, h3⟩ := alu_gives hjl hpj hl
      obtain ⟨y1, y2, rfl⟩ := two_vals h2
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 481).getD 0) _
      rw [h1]; exact num_ok W (div_gives h3)
    · obtain ⟨c1, c2, c3⟩ := ans_change W hjl (by decide) hne
      have hpc : W.pc t j = 649 := by unfold ans at c1 c2; omega
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans (show line 649 = (none, .vote .ballot 485 (.reg 480) false (.reg 484)) by decide +kernel)
      obtain ⟨ins, h1⟩ := vote_gives hjl hpj hd hl
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 485).getD 0) _
      rw [h1]; exact num_ok W ballot_lt
    · obtain ⟨c1, c2, c3⟩ := ans_change W hjl (by decide) hne
      have hpc : W.pc t j = 653 := by unfold ans at c1 c2; omega
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans (show line 653 = (none, .alu .fns 489 [.reg 485, .imm 0, .reg 488]) by decide +kernel)
      obtain ⟨n', vs, h1, h2, h3⟩ := alu_gives hjl hpj hl
      obtain ⟨y1, y2, rfl⟩ := three_vals h2
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 489).getD 0) _
      rw [h1]; exact num_ok W (fns_gives h3)
    · obtain ⟨c1, c2, c3⟩ := ans_change W hjl (by decide) hne
      have hpc : W.pc t j = 665 := by unfold ans at c1 c2; omega
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans (show line 665 = (none, .alu (.div 32 false) 500 [.reg 467, .reg 292]) by decide +kernel)
      obtain ⟨n', vs, h1, h2, h3⟩ := alu_gives hjl hpj hl
      obtain ⟨y1, y2, rfl⟩ := two_vals h2
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 500).getD 0) _
      rw [h1]; exact num_ok W (div_gives h3)
    · obtain ⟨c1, c2, c3⟩ := ans_change W hjl (by decide) hne
      have hpc : W.pc t j = 864 := by unfold ans at c1 c2; omega
      have hl : line (W.pc t j) = _ := (congrArg line hpc).trans (show line 864 = (none, .redux (.add 32) 0 657 (.reg 655) (.reg 656)) by decide +kernel)
      obtain ⟨ins, h1, h2⟩ := red_gives hjl hpj hd hl
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 657).getD 0) _
      rw [h1]
      refine num_ok W ((redux_add (B := 17895697) fun q f hq => ?_).trans (by decide))
      obtain ⟨u, i', tm, g1, g2, g3, g4, g5, g6⟩ := h2 q f hq
      rw [g6]
      exact red_arg ih hjl hi hj hpj (by rw [hl]; rfl) hm (by rw [hpc]; exact reds_ok.2) hl g1 g2 g3 g4 g5
    · obtain ⟨c1, c2, c3⟩ := ans_change W hjl (by decide) hne
      have hpc : W.pc t j = 876 := by unfold ans at c1 c2; omega
      have h1 := World.param p876 hjl hd hpj hpc
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 664).getD 0) _
      rw [h1]
      rw [show (k.arg 1).field 0 8 = 0 by rw [W.set.host.statistics]; rfl]; exact ⟨0, rfl, le_rfl, le_rfl, rfl⟩
    · obtain ⟨c1, c2, c3⟩ := ans_change W hjl (by decide) hne
      have hpc : W.pc t j = 5421 := by unfold ans at c1 c2; omega
      have h1 := World.param p5421 hjl hd hpj hpc
      rw [c3, hpc]
      change InIv _ (((W.st t (j + 1)).regs 4940).getD 0) _
      rw [h1]
      rw [show (k.arg 3).field 584 4 = 0 from field_zero W.set.host.buffer.2]; exact ⟨0, rfl, le_rfl, le_rfl, rfl⟩
end World
end Lachesis.MegaMoe

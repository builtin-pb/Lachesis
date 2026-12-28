import Kernels.MegaMhc.PostText

/-! # What a warp of Post reckons in a split

`PostRun.numbers`: of each of its sixteen rows, the positions of its group are as `Post` says, the words for Tensor Memory are those halves widened, and the two stored sums are the worker's part of `SplitSquares`. -/

namespace Lachesis.MegaMhc
open Front Flow
open Lachesis.Float (Arith f32 bf16)

/-! ## Row's relations, for one position and one worker -/

/-- `Post` at one position. -/
def PostAt (a : RowInput) (b : RowOutput) (x1 : Nat → Nat) (h : Nat) : Prop :=
  (∀ r < 4, ∃ t v, FP .mul [wide (a.x h), a.post r] t ∧
    (Steps 4 t v fun j c d => FP .fma [wide (a.residual j h), a.comb j r, c] d) ∧
    Narrow v (b.residual r h)) ∧
  ∃ v, (Steps 4 0 v fun r c d => FP .fma [wide (b.residual r h), a.pre r, c] d) ∧
    Narrow v (x1 h)

/-- What worker `w` adds up in `SplitSquares`. -/
def Worked (s routes w : Nat) (update : Nat → Nat → Nat → Nat → Prop) (v : Nat) : Prop :=
  ∃ lanes reduced : Nat → Nat, Butterfly 4 [2,1] .add lanes reduced ∧ v = reduced 0 ∧
    ∀ l < 4, ∃ pair : Nat → Nat, FP .add [pair 0, pair 1] (lanes l) ∧
      ∀ u < 2, Steps (16 * routes) 0 (pair u) fun i c d =>
        let h := 256 * s + 16 * (i / routes) + 8 * w + 2 * l + u
        update h (i % routes) c d

/-- The updates of the two sums. -/
abbrev residualSquare (b : RowOutput) (h r c d : Nat) : Prop := FP .fma [wide (b.residual r h), wide (b.residual r h), c] d
abbrev x1Square (x1 : Nat → Nat) (h _r : Nat) : Nat → Nat → Prop := AddSquare (x1 h)

theorem Steps.weaken {α : Type} {n : Nat} {x y : α} {p p' : Nat → α → α → Prop} (h : Steps n x y p) (hp : ∀ i < n, ∀ c d, p i c d → p' i c d) : Steps n x y p' := by
  obtain ⟨z, h0, h1, h2⟩ := h
  exact ⟨z, h0, h1, fun i hi => hp i hi _ _ (h2 i hi)⟩

/-! ## What the checks say -/

section
variable {P : Nat → Log} {ρ : Nat → Valuation} {l : Nat}

theorem Runs.narrowed (R : Runs P ρ) (hl : l < 32) {t : Term} (h : (P l).narrowed t = true) {u : Nat} (hu : u < 2) :
    Narrow (bits (((P l).inner t).eval (ρ l)) (32 * u) 32) (bits (t.eval (ρ l)) (16 * u) 16) := by
  have := narrow_lane (R.did hl h) hu
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> exact this

theorem Runs.rolled (R : Runs P ρ) (hl : l < 32) {op : Arith} {f : Nat → List Term} {n : Nat} {t t0 : Term} (h : (P l).unroll (both op) (is f) n t = some t0) {u : Nat} (hu : u < 2) :
    Steps n (bits (t0.eval (ρ l)) (32 * u) 32) (bits (t.eval (ρ l)) (32 * u) 32) fun i c d => FP op ((f i).map (fun t => bits (t.eval (ρ l)) (32 * u) 32) ++ [c]) d := by
  obtain ⟨z, h0, h1, h2⟩ := R.unroll hl (fun i => by simp) n h
  refine ⟨fun i => bits ((z i).eval (ρ l)) (32 * u) 32, by beta_reduce; rw [h0], by beta_reduce; rw [h1], fun i hi => ?_⟩
  obtain ⟨as, ha, hg⟩ := h2 i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  rw [ha.1] at hg
  have := both_lane hg hu
  rw [List.map_map, List.map_append] at this
  exact this
end

variable {g q s : Nat} {last : Bool} {el : Nat → Nat → Bool} {a : Nat → RowInput} {ρ : Nat → Nat → Valuation}

theorem postTag_block (k l : Nat) (hk : k < 4) : postTag g q last el (k + 1) l = .postK g (el (k + 1) l) (q % 2) k := by
  unfold postTag; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

namespace PostRun
variable (H : PostRun g q s last el a ρ)
include H

theorem block {k l : Nat} (hk : k < 4) : blockOk (postLeg g q last el (k + 1) l) g = true := by
  unfold postLeg; rw [postTag_block k l hk]; exact block_ok g H.group _ _ (Nat.mod_lt _ (by decide)) k hk

/-- A coefficient that is kept is one that was loaded, twice. -/
theorem keeps {l b r m : Nat} (hl : l < 32) (hb : b < 2) (hr : r < 4) (hm : m < 6) : ∀ k < 4,
    ρ (k + 1) l (100 + (24 * b + 6 * r + m)) = (packed (coefTerm (postLeg g q last el 0 l) b r m) (coefTerm (postLeg g q last el 0 l) b r m)).eval (ρ 0 l)
  | 0, _ => by
    refine H.next 0 (by decide) l hl _ (by omega) _ ?_ _ (of_decide_eq_true (before_ok g H.group _ q H.phase b hb r hr m hm))
    rw [postTag_block 0 l (by decide)]; exact free_kept g H.group _ (by omega)
  | k + 1, hk => by
    rw [← keeps hl hb hr hm k (by omega)]
    refine H.next (k + 1) (by omega) l hl _ (by omega) ((freeP g).getD (24 * b + 6 * r + m) 0) ?_ (.var (100 + (24 * b + 6 * r + m))) ?_
    · rw [postTag_block (k + 1) l hk]; exact free_kept g H.group _ (by omega)
    · unfold postLeg; rw [postTag_block k l (by omega)]; exact block_keeps g H.group _ _ (Nat.mod_lt _ (by decide)) k (by omega) _ (by omega)

theorem coef {k l b r m u : Nat} (hk : k < 4) (hl : l < 32) (hb : b < 2) (hr : r < 4) (hm : m < 6) (hu : u < 2) :
    bits ((coefKept b r m).eval (ρ (k + 1) l)) (32 * u) 32 = postCoef (postLeg g q last el) ρ (whichCoef m) b l r := by
  show bits (ρ (k + 1) l _) _ _ = _
  rw [H.keeps hl hb hr hm k hk, packed_same _ _ hu]
  · rfl
  · exact Nat.mod_lt _ (by decide)

/-- Sum `n` of a lane before each block: 0, then what the block before left. -/
theorem sums {l n : Nat} (hl : l < 32) (hn : n < 8) :
    ∃ A : Nat → Nat, A 0 = 0 ∧ A 4 = ρ 5 l (100 + n) ∧ ∀ k < 4, A k = ρ (k + 1) l (148 + n) ∧ ∀ t, (postLeg g q last el (k + 1) l).bank.get (1465 + 945 * g + n) = some t → A (k + 1) = t.eval (ρ (k + 1) l) := by
  rw [show 148 + n = 100 + (48 + n) by omega]
  refine ⟨fun k => if k = 4 then ρ 5 l (100 + n) else ρ (k + 1) l (100 + (48 + n)), ?_, rfl, fun k hk => ⟨ite_eq_right (by omega), fun t ht => ?_⟩⟩
  · refine H.next 0 (by decide) l hl (48 + n) (by omega) (1465 + 945 * g + n) ?_ (.lit 0) (before_zero g H.group _ q H.phase n hn)
    rw [postTag_block 0 l (by decide)]; exact (free_sums g H.group n hn).1
  · beta_reduce
    by_cases h : k + 1 = 4
    · obtain rfl : k = 3 := by omega
      exact H.next 4 (by decide) l hl n (by omega) _ (free_sums g H.group n hn).2 t ht
    · rw [ite_eq_right h]
      refine H.next (k + 1) (by omega) l hl (48 + n) (by omega) (1465 + 945 * g + n) ?_ t ht
      rw [postTag_block (k + 1) l (by omega)]; exact (free_sums g H.group n hn).1

theorem mixed {k l t b : Nat} (hk : k < 4) (ht : t < 4) (hb : b < 2) : (∀ r < 4, mixes (postLeg g q last el (k + 1) l) t b r = true) ∧ premixes (postLeg g q last el (k + 1) l) t b = true := by
  have := H.block (l := l) hk
  simp only [blockOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
  exact (this b hb).1.1.1 t ht

theorem at_pos {i h : Nat} (hi : i < 16) (hh : h < 256) (hg : h / 8 % 2 = g) {b : RowOutput} {x1 : Nat → Nat}
    (hb : ∀ r < 4, b.residual r (256 * s + h) = postOut (postLeg g q last el) ρ r i h) (hx : x1 (256 * s + h) = postOut (postLeg g q last el) ρ 4 i h) :
    PostAt (a i) b x1 (256 * s + h) ∧ ∀ r < 4, postCell (postLeg g q last el) ρ r i h = wide (b.residual r (256 * s + h)) := by
  have hl : laneAt i h < 32 := by unfold laneAt; omega
  have hk : h / 64 < 4 := by omega
  have ht : turnAt h < 4 := by unfold turnAt; omega
  have hu : h % 2 < 2 := by omega
  have hb2 : i / 8 < 2 := by omega
  have hr : laneAt i h / 4 + 8 * (i / 8) = i := by unfold laneAt; omega
  have R := H.runs (h / 64 + 1) (by omega)
  obtain ⟨M, X⟩ := H.mixed (l := laneAt i h) hk ht hb2
  have xe := H.x i hi h hh hg
  have re := H.residual i hi h hh hg
  have po := H.post _ hl _ hb2
  have pr := H.pre _ hl _ hb2
  have co := H.comb _ hl _ hb2
  rw [hr] at po pr co
  have C := fun r (hr : r < 4) m (hm : m < 6) => H.coef (u := h % 2) hk hl hb2 hr hm hu
  have o4 : ∀ r < 4, postOut (postLeg g q last el) ρ r i h = bits (((postLeg g q last el (h / 64 + 1) (laneAt i h)).put (10 * turnAt h + (4 * (i / 8) + r)) 1).eval (ρ (h / 64 + 1) (laneAt i h))) (16 * (h % 2)) 16 :=
    fun r hr => by unfold postOut; rw [ite_eq_left hr]
  refine ⟨⟨fun r hr => ?_, ?_⟩, fun r hr => ?_⟩
  · have m := M r hr
    simp only [mixes, Bool.and_eq_true] at m
    obtain ⟨⟨m1, m2⟩, -⟩ := m
    split at m2
    · next t0 e =>
      have f1 := both_lane (R.did hl m2) hu
      have f2 := R.rolled hl e hu
      simp only [List.map_cons, List.map_nil, packed_halves _ _ hu, C r hr 0 (by decide)] at f1
      refine ⟨_, _, ?_, f2.weaken fun j hj c d f => ?_, ?_⟩
      · rw [← xe, ← po r hr]; exact f1
      · simp only [List.map_cons, List.map_nil, packed_halves _ _ hu, C r hr (1 + j) (by omega)] at f
        rw [← re j hj, ← co j hj r hr]
        rw [show whichCoef (1 + j) = j + 2 by unfold whichCoef; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega] at f
        exact f
      · rw [hb r hr, o4 r hr]; exact R.narrowed hl m1 hu
    · cases m2
  · simp only [premixes, Bool.and_eq_true, decide_eq_true_eq] at X
    refine ⟨_, ?_, cast (congrArg (Narrow _) hx.symm) (R.narrowed hl X.1 hu)⟩
    · have f := R.rolled hl X.2 hu
      rw [show bits ((Term.lit 0).eval (ρ (h / 64 + 1) (laneAt i h))) (32 * (h % 2)) 32 = 0 by simp [Term.eval, bits]] at f
      refine f.weaken fun r hr c d f => ?_
      simp only [List.map_cons, List.map_nil, packed_halves _ _ hu, C r hr 5 (by decide)] at f
      rw [hb r hr, o4 r hr, ← pr r hr]; exact f
  · have m := M r hr
    simp only [mixes, Bool.and_eq_true, decide_eq_true_eq] at m
    obtain ⟨-, m1, m2⟩ := m
    rw [hb r hr, o4 r hr]
    unfold postCell
    rcases (by omega : h % 2 = 0 ∨ h % 2 = 1) with e | e <;> rw [e]
    · exact (congrArg (Term.eval _) m1).trans (low_eval _ _)
    · exact (congrArg (Term.eval _) m2).trans (high_eval _ _)


omit H in
/-- The numbers whose squares lane `l` adds up for its row `i`: of the position `h` that comes at turn `t` of block `k`. -/
theorem place {i l' u k t : Nat} (hi : i < 16) (hl : l' < 4) (hu : u < 2) (hk : k < 4) (ht : t < 4) (hg : g < 2) :
    let h := 16 * (4 * k + t) + 8 * g + 2 * l' + u
    h < 256 ∧ h / 8 % 2 = g ∧ legAt h = k + 1 ∧ laneAt i h = 4 * (i % 8) + l' ∧ turnAt h = t ∧ h % 2 = u := by
  unfold legAt laneAt turnAt; omega

theorem held_lt {l b u : Nat} (hl : l < 32) (hb : b < 2) (hu : u < 2) : ∀ k < 4, ρ (k + 1) l (148 + (4 * 1 + 2 * b + u)) < 2 ^ 32 := by
  obtain ⟨A, A0, -, hA⟩ := H.sums (n := 4 * 1 + 2 * b + u) hl (by omega)
  intro k hk
  rw [← (hA k hk).1]
  rcases k with _ | k
  · rw [A0]; decide
  have B := H.block (l := l) (show k < 4 by omega)
  simp only [blockOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at B
  have B := (B b hb).1.1.2
  unfold squares at B
  split at B
  · next v w e0 e1 =>
    rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
    · rw [(hA k (by omega)).2 (.part v 0 32) (by rw [← e0]; congr 1; omega)]; exact Nat.mod_lt _ (by decide)
    · rw [(hA k (by omega)).2 (.part w 32 32) (by rw [← e1]; congr 1; omega)]; exact Nat.mod_lt _ (by decide)
  · cases B

theorem residual_squares {i l' u : Nat} (hi : i < 16) (hl' : l' < 4) (hu : u < 2) {b : RowOutput}
    (hb : ∀ h < 256, h / 8 % 2 = g → ∀ r < 4, b.residual r (256 * s + h) = postOut (postLeg g q last el) ρ r i h) :
    Steps (16 * 4) 0 (ρ 5 (4 * (i % 8) + l') (100 + (4 + 2 * (i / 8) + u))) fun i c d => residualSquare b (256 * s + 16 * (i / 4) + 8 * g + 2 * l' + u) (i % 4) c d := by
  have hl : 4 * (i % 8) + l' < 32 := by omega
  obtain ⟨A, A0, A4, hA⟩ := H.sums (n := 4 + 2 * (i / 8) + u) hl (by omega)
  rw [← A0, ← A4]
  refine Steps.join (K := 4) (n := 16) (by decide) (by decide) A fun k hk => ?_
  have R := H.runs (k + 1) (by omega)
  have B := H.block (l := 4 * (i % 8) + l') hk
  simp only [blockOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at B
  have B := (B (i / 8) (by omega)).1.1.2
  unfold squares at B
  split at B
  · next v w e0 e1 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at B
    obtain ⟨rfl, B⟩ := B
    have f := R.rolled hl B hu
    have e : A (k + 1) = bits (w.eval (ρ (k + 1) (4 * (i % 8) + l'))) (32 * u) 32 := by
      rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
      · exact (hA k hk).2 (.part w 0 32) (by rw [← e0]; congr 1; omega)
      · exact (hA k hk).2 (.part w 32 32) (by rw [← e1]; congr 1; omega)
    have e' : A k = bits ((packed (laneHeld (i / 8) 1 0) (laneHeld (i / 8) 1 1)).eval (ρ (k + 1) (4 * (i % 8) + l'))) (32 * u) 32 := by
      rw [(hA k hk).1]
      simp only [packed, Term.eval, AluOp.apply]
      rw [bits_cat hu (H.held_lt hl (by omega) (by decide) k hk) (H.held_lt hl (by omega) (by decide) k hk)]
      rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
      · simp only [ite_true]
      · simp only [one_ne_zero, ite_false]
    rw [e, e']
    refine f.weaken fun m hm c d f => ?_
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := place (i := i) (t := m / 4) hi hl' hu hk (by omega) H.group
    have o := hb _ p1 p2 (m % 4) (by omega)
    unfold postOut at o
    rw [p3, p4, p5, p6, ite_eq_left (by omega : m % 4 < 4)] at o
    simp only [List.map_cons, List.map_nil, packed_halves _ _ hu] at f
    rw [show (16 * k + m) / 4 = 4 * k + m / 4 by omega, show (16 * k + m) % 4 = m % 4 by omega,
      show 256 * s + 16 * (4 * k + m / 4) + 8 * g + 2 * l' + u = 256 * s + (16 * (4 * k + m / 4) + 8 * g + 2 * l' + u) by omega]
    unfold residualSquare; rw [o]; exact f
  · cases B

theorem x1_squares {i l' u : Nat} (hi : i < 16) (hl' : l' < 4) (hu : u < 2) {x1 : Nat → Nat}
    (hx : ∀ h < 256, h / 8 % 2 = g → x1 (256 * s + h) = postOut (postLeg g q last el) ρ 4 i h) :
    Steps (16 * 1) 0 (ρ 5 (4 * (i % 8) + l') (100 + (2 * (i / 8) + u))) fun i c d => x1Square x1 (256 * s + 16 * (i / 1) + 8 * g + 2 * l' + u) (i % 1) c d := by
  have hl : 4 * (i % 8) + l' < 32 := by omega
  obtain ⟨A, A0, A4, hA⟩ := H.sums (n := 2 * (i / 8) + u) hl (by omega)
  rw [← A0, ← A4]
  refine Steps.join (K := 4) (n := 4) (by decide) (by decide) A fun k hk => ?_
  have R := H.runs (k + 1) (by omega)
  have B := H.block (l := 4 * (i % 8) + l') hk
  simp only [blockOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at B
  have B : presquares (postLeg g q last el (k + 1) (4 * (i % 8) + l')) g (i / 8) u = true := by
    have := B (i / 8) (by omega)
    rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
    exacts [this.1.2, this.2]
  unfold presquares at B
  split at B
  · next v e0 =>
    obtain ⟨z, z0, z1, hz⟩ := R.unroll hl (by simp) 4 (of_decide_eq_true B)
    refine ⟨fun m => (z m).eval (ρ (k + 1) (4 * (i % 8) + l')), ?_, ?_, fun m hm => ?_⟩
    · beta_reduce; rw [z0, (hA k hk).1]; simp only [laneHeld, Term.eval]; congr 1; omega
    · beta_reduce; rw [z1]; exact ((hA k hk).2 v (by rw [← e0]; congr 1; omega)).symm
    · obtain ⟨as, ha, f⟩ := hz m hm
      split at ha
      · next x y =>
        simp only [Bool.and_eq_true] at ha
        obtain ⟨p1, p2, p3, p4, p5, p6⟩ := place (i := i) (t := m) hi hl' hu hk hm H.group
        have o := hx _ p1 p2
        unfold postOut at o
        rw [p3, p4, p5, p6, ite_eq_right (by decide)] at o
        rw [show (4 * k + m) / 1 = 4 * k + m by omega,
          show 256 * s + 16 * (4 * k + m) + 8 * g + 2 * l' + u = 256 * s + (16 * (4 * k + m) + 8 * g + 2 * l' + u) by omega]
        unfold x1Square; rw [o]
        exact ⟨_, _, R.did hl ha.1, R.did hl ha.2, f⟩
      · cases ha
  · cases B

/-- The four lanes of a row add up their pairs, and the first stores the sum: `c` as the text has it. -/
theorem ends {i : Nat} (hi : i < 16) {c : Nat} (hc : c < 4) {update : Nat → Nat → Nat → Nat → Prop} {routes : Nat}
    (hs : ∀ l < 4, ∀ u < 2, Steps (16 * routes) 0 (ρ 5 (4 * (i % 8) + l) (100 + (4 * (1 - c / 2) + 2 * (c % 2) + u))) fun i c d => update (256 * s + 16 * (i / routes) + 8 * g + 2 * l + u) (i % routes) c d) :
    Worked s routes g update (((postLeg g q last el 5 (4 * (i % 8))).put c 1).eval (ρ 5 (4 * (i % 8)))) := by
  have R := H.runs 5 (by decide)
  let e := fun j => 4 * (i % 8) + j
  let x := fun l => (postLeg g q last el 5 l).out (2538 + 963 * g + 5 * c) 0
  have T : ∀ l, postLeg g q last el 5 l = (Tag.postE g (el 5 l) q (l % 4 != 0) last).log := fun _ => rfl
  have F : ∀ j < 4, (∀ k < 2, flies (postLeg g q last el 5) e 4 .add (swaps g c) 0 x k j = true) ∧
      (postLeg g q last el 5 (e j)).alu none (2538 + 963 * g + 5 * c) 0 (one .add) [.var (100 + (4 * (1 - c / 2) + 2 * (c % 2))), .var (100 + (4 * (1 - c / 2) + 2 * (c % 2) + 1))] = true ∧
      (j = 0 → (postLeg g q last el 5 (e j)).put c 1 = (postLeg g q last el 5 (e j)).out (2542 + 963 * g + 5 * c) 0) := fun j hj => by
    have el4 : e j / 4 = i % 8 := by unfold e; omega
    have em4 : e j % 4 = j := by unfold e; omega
    have E := fun b => end_ok g H.group q H.phase last (el 5 (e j)) b (e j) (by unfold e; omega) c hc
    have self : ∀ b, (Tag.postE g (bif Nat.beq (e j) (e j) then el 5 (e j) else b) q (e j % 4 != 0) last).log = postLeg g q last el 5 (e j) := fun b => by
      rw [Nat.beq_refl, Bool.cond_true]; rfl
    have self' : ∀ b, (Tag.postE g (bif Nat.beq (e j) (e j) then el 5 (e j) else b) q (j != 0) last).log = postLeg g q last el 5 (e j) := fun b => by
      rw [← self b, em4]
    simp only [endOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, el4, em4, self'] at E
    have fl : ∀ k < 2, flies (postLeg g q last el 5) e 4 .add (swaps g c) 0 x k j = true := fun k hk => by
      have ne : j ^^^ ((swaps g c).getD k (0, 0)).1 ≠ j := by
        have : ∀ j < 4, j ^^^ 2 ≠ j ∧ j ^^^ 1 ≠ j := by decide
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        exacts [(this j hj).1, (this j hj).2]
      have other : (Tag.postE g (bif Nat.beq (e (j ^^^ ((swaps g c).getD k (0, 0)).1)) (e j) then el 5 (e j) else el 5 (e (j ^^^ ((swaps g c).getD k (0, 0)).1))) q (e (j ^^^ ((swaps g c).getD k (0, 0)).1) % 4 != 0) last).log =
          postLeg g q last el 5 (e (j ^^^ ((swaps g c).getD k (0, 0)).1)) := by
        rw [show Nat.beq (e (j ^^^ ((swaps g c).getD k (0, 0)).1)) (e j) = false from Bool.eq_false_iff.2 fun h => ne (by have := Nat.eq_of_beq_eq_true h; unfold e at this; omega)]; rfl
      have := E (el 5 (e (j ^^^ ((swaps g c).getD k (0, 0)).1)))
      refine (flies_congr (self _).symm other.symm ?_ ?_).trans ((by rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl; exacts [this.1.1.1, this.1.1.2]) :
        flies (fun l' => (Tag.postE g (bif Nat.beq l' (e j) then el 5 (e j) else el 5 (e (j ^^^ ((swaps g c).getD k (0, 0)).1))) q (l' % 4 != 0) last).log) e 4 .add (swaps g c) 0
          (fun l => ((Tag.postE g (bif Nat.beq l (e j) then el 5 (e j) else el 5 (e (j ^^^ ((swaps g c).getD k (0, 0)).1))) q (l % 4 != 0) last).log).out (2538 + 963 * g + 5 * c) 0) k j = true)
      · unfold x; rw [self]
      · unfold x; rw [other]
    refine ⟨fl, (E true).1.2, fun h0 => ?_⟩
    have := (E true).2
    rw [h0] at this
    simpa [h0] using this
  have ad : ∀ j < 4, FP .add [_, _] ((x (e j)).eval (ρ 5 (e j))) := fun j hj => R.alu (by unfold e; omega) (.inl rfl) (F j hj).2.1
  have B := R.fly (e := e) (w := 4) (op := .add) (ps := swaps g c) (n := 0) (x := x) (X := fun j => (x (e j)).eval (ρ 5 (e j)))
    (fun j hj => ⟨rfl, AluOp.gives_f32_lt (ad j hj)⟩) (fun k hk j hj => (F j hj).1 k hk) (by simp)
  exact ⟨_, _, B, congrArg (Term.eval _) (((F 0 (by decide)).2.2 rfl).trans (congrArg (Log.out _ · 0) (by simp; omega))), fun l hl => ⟨fun u => ρ 5 (e l) (100 + (4 * (1 - c / 2) + 2 * (c % 2) + u)), ad l hl, hs l hl⟩⟩

/-- **What a warp of Post reckons in a split.** -/
theorem numbers {b : Nat → RowOutput} {x1 : Nat → Nat → Nat}
    (hb : ∀ i < 16, ∀ h < 256, h / 8 % 2 = g → (∀ r < 4, (b i).residual r (256 * s + h) = postOut (postLeg g q last el) ρ r i h) ∧ x1 i (256 * s + h) = postOut (postLeg g q last el) ρ 4 i h)
    {i : Nat} (hi : i < 16) :
    (∀ h < 256, h / 8 % 2 = g → PostAt (a i) (b i) (x1 i) (256 * s + h) ∧ ∀ r < 4, postCell (postLeg g q last el) ρ r i h = wide ((b i).residual r (256 * s + h))) ∧
    Worked s 4 g (residualSquare (b i)) (postSum (postLeg g q last el) ρ 0 i) ∧ Worked s 1 g (x1Square (x1 i)) (postSum (postLeg g q last el) ρ 1 i) := by
  refine ⟨fun h hh hg => H.at_pos hi hh hg (hb i hi h hh hg).1 (hb i hi h hh hg).2, ?_, ?_⟩
  · refine H.ends (c := 2 * 0 + i / 8) hi (by omega) fun l hl u hu => ?_
    rw [show 4 * (1 - (2 * 0 + i / 8) / 2) + 2 * ((2 * 0 + i / 8) % 2) + u = 4 + 2 * (i / 8) + u by omega]
    exact H.residual_squares hi hl hu fun h hh hg => (hb i hi h hh hg).1
  · refine H.ends (c := 2 * 1 + i / 8) hi (by omega) fun l hl u hu => ?_
    rw [show 4 * (1 - (2 * 1 + i / 8) / 2) + 2 * ((2 * 1 + i / 8) % 2) + u = 2 * (i / 8) + u by omega]
    exact H.x1_squares hi hl hu fun h hh hg => (hb i hi h hh hg).2

end PostRun

#print axioms PostRun.numbers
end Lachesis.MegaMhc

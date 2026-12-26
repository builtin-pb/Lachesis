import Kernels.MegaMoeEightGpus.Jobs2

/-! # Where a scheduler tells a task, and which -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- Which tasks there are: of an expert's block of rows (counted through all experts of the rank) one of 24 slices at the first matrix and 28 at the second; so of the shared expert's. -/
def Is (k : Job) (C : Calls) (kd b s : Nat) : Prop := kd = 1 ∧ b < blocksTo k C 48 ∧ s < 24 ∨ kd = 2 ∧ b < blocksTo k C 48 ∧ s < 28 ∨ kd = 3 ∧ b < Arith.blk k.rows ∧ s < 24 ∨ kd = 4 ∧ b < Arith.blk k.rows ∧ s < 28
theorem Is.kinds {kd b s : Nat} (h : Is k C kd b s) : kd = 1 ∨ kd = 2 ∨ kd = 3 ∨ kd = 4 := by unfold Is at h; omega

theorem left_num {ρ : Valuation} {v q n b : Nat} (h1 : ρ v = b) (h2 : ρ (ans q 0) = n) (hn : n ≤ 2048) (hb : b < blk n) : (leftT v q).eval ρ % 2 ^ 32 = min (n - 192 * b) 192 := by
  have h := (shared_tall (n := n) (m := b) (by omega) hb).1
  simp only [leftT, Term.eval, op_min, op_mad, h1, h2]
  rw [show b * 4294967104 + n = 4294967104 * b + n by ring, h]; omega
theorem is_low {two : Bool} {B a x : Nat} (h : a < Arith.lim B two) (hx : x < 2) : a / wide_ two < B ∧ sliceOf two x a < 2 * wide_ two := ⟨by rw [lim_wide] at h; exact Nat.div_lt_of_lt_mul h, slice_lt hx⟩

/-- A ticket that ends its loop: too large, and the last to be asked for. -/
def Bad (B h : Nat) (x : Draw) : Prop := Arith.lim B x.1 ≤ x.2.2 ∧ (x.2.1 = 1 - h ∨ 2 * Arith.lim B x.1 < 148)
theorem _root_.Lachesis.MegaMoeEightGpus.Arith.Turn.fresh {B h : Nat} (hh : h < 2) {two : Bool} {d : List Draw} {a : Nat} (T : Turn B h two d (some a)) : ∀ x ∈ d, ¬Bad B h x := by
  intro x hx
  unfold Bad
  cases T with
  | home h1 => rw [List.mem_singleton] at hx; subst hx; simp only; omega
  | away h1 h2 h3 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only <;> omega
theorem _root_.Lachesis.MegaMoeEightGpus.Arith.Turn.spoilt {B h : Nat} {two : Bool} {d : List Draw} (T : Turn B h two d none) : ∃ x ∈ d, x.1 = two ∧ Bad B h x := by
  cases T with
  | none h1 h2 => exact ⟨_, .head _, rfl, h1, .inr h2⟩
  | both h1 h2 h3 => exact ⟨_, .tail _ (.head _), rfl, h3, .inl rfl⟩
theorem _root_.Lachesis.MegaMoeEightGpus.Arith.Turn.kind {B h : Nat} {two : Bool} {d : List Draw} {g : Option Nat} (T : Turn B h two d g) : ∀ x ∈ d, x.1 = two := by
  intro x hx; cases T <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> aesop
theorem _root_.Lachesis.MegaMoeEightGpus.Arith.Takes.fresh {B h : Nat} (hh : h < 2) {two on : Bool} {l : List Draw} (T : Takes B h two on l) : on = true → ∀ x ∈ l, ¬Bad B h x := by
  induction T with
  | start => intro _ x hx; cases hx
  | @more l d g _ T ih =>
    intro hg x hx
    obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 hg
    exact (List.mem_append.1 hx).elim (ih rfl x) (T.fresh hh x)
theorem _root_.Lachesis.MegaMoeEightGpus.Arith.Takes.spoilt {B h : Nat} {two : Bool} {l : List Draw} (T : Takes B h two false l) : ∃ x ∈ l, x.1 = two ∧ Bad B h x := by
  generalize ho : false = on at T
  cases T with
  | start => cases ho
  | @more l d g _ T =>
    cases g with
    | some => cases ho
    | none => obtain ⟨x, h1, h2⟩ := T.spoilt; exact ⟨x, List.mem_append_right _ h1, h2⟩
theorem _root_.Lachesis.MegaMoeEightGpus.Arith.Did.fresh {B h : Nat} (hh : h < 2) {φ : Option Nat} {l : List Draw} (D : Did B h φ l) : ∀ x ∈ l, x.1 = true → ¬Bad B h x := by
  induction D with
  | start => intro x hx; cases hx
  | first _ T ih | out _ T ih => intro x hx h1; exact (List.mem_append.1 hx).elim (fun h => ih x h h1) fun h => by have := T.kind x h; rw [h1] at this; cases this
  | second _ T ih | seconds _ T ih => intro x hx h1; exact (List.mem_append.1 hx).elim (fun h => ih x h h1) (T.fresh hh x)
theorem _root_.Lachesis.MegaMoeEightGpus.Arith.Rest.spoilt {B h : Nat} {l : List Draw} (R : Rest B h l none) : ∃ x ∈ l, x.1 = true ∧ Bad B h x := by
  obtain ⟨φ, l', d, -, -, T, rfl⟩ := R
  obtain ⟨x, h1, h2⟩ := T.spoilt
  exact ⟨x, List.mem_append_right _ h1, h2⟩
/-- The loop that tells tasks of a kind. -/
def loopOf (kd : Nat) : Nat := if kd = 3 then 0 else if kd = 4 then 2 else 1
/-- Whether its products are of a second matrix. -/
def twoOf (kd : Nat) : Bool := decide (kd = 2 ∨ kd = 4)
/-- The last line of a turn of loop `m`. -/
def turnEnd (m : Nat) : Nat := if m = 0 then 1210 else if m = 1 then 3117 else 3214

namespace World
variable {u : Thread k} {iu : Nat}
/-- **A task told in turn `n` is the last that the lane has got, of `n + 1`.** -/
structure Tells1 (W : World k C) (u : Thread k) (iu : Nat) (T : List Term) (kd b s : Nat) : Prop where
  got : ∃ l, W.won u iu = l ++ [(kd, b, s)] ∧ l.length = W.tn u iu
  is_ : Is k C kd b s
  words : Words k C kd b s (W.wordsAt u iu T)
  fresh : ∀ x ∈ W.tickets u (loopOf kd) iu, x.1 = decide (kd ≠ 3) → ¬Bad (blksOf k C (loopOf kd)) (home u) x
  ticket : ∃ l x a, goods (blksOf k C (loopOf kd)) (W.tickets u (loopOf kd) iu) = l ++ [(twoOf kd, x, a)] ∧ x < 2 ∧ b = a / wide_ (twoOf kd) ∧ s = sliceOf (twoOf kd) x a ∧ l.length = cnt (W.st u) (turnEnd (loopOf kd)) iu
  at_ : kd = 3 ∧ W.pc u iu = 1199 ∨ (kd = 1 ∨ kd = 2) ∧ W.pc u iu = 3107 ∨ kd = 4 ∧ W.pc u iu = 3203
/-- **The end is told when no counter has any left.** -/
structure Ends3 (W : World k C) (u : Thread k) (iu : Nat) : Prop where
  at_ : W.pc u iu = 3229
  count : (W.won u iu).length = W.tn u iu
  out : Takes (sharedBlks k) (home u) false false (W.tickets u 0 iu) ∧ Rest (expertBlks k C) (home u) (W.tickets u 1 iu) none ∧ Takes (sharedBlks k) (home u) true false (W.tickets u 2 iu)

theorem stands_at (S : Sums W) (hi : iu < (W.runs u).length) (hp : W.Past u iu) {T : List Term} (hT : (W.pc u iu, T) ∈ taskT8) :
    (W.Ends3 u iu ∧ ∀ x < 8, W.wordsAt u iu T x = 0) ∨ ∃ kd b s, W.Tells1 u iu T kd b s := by
  obtain ⟨hR, -, hB⟩ := shared_few W.set
  have hn2 : k.rows ≤ 2048 := by unfold Rows at hR; omega
  have hE := expert_few (C := C) W.set
  have htn := tn_is hi.le hp
  have loop0 := fun (ha : tab [(0, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1211, 0), (2626, 2784, 0)] (W.pc u iu) = some 0) (hl : W.pc u iu < tlen) => no_loop (W := W) (t := u) (m := 1) (K := 3117) (by decide) rfl sc0 scD (by decide) hi.le hp hl ha
  have loop1 := fun (ha : tab [(0, 286, 0), (1088, 1090, 0), (1102, 1106, 0), (1107, 1211, 0), (2626, 3126, 0)] (W.pc u iu) = some 0) (hl : W.pc u iu < tlen) => no_loop (W := W) (t := u) (m := 2) (K := 3214) (by decide) rfl sd0 sdD (by decide) hi.le hp hl ha
  simp only [taskT8, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hT
  rcases hT with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · right
    obtain ⟨l, x, a, a1, a2, a3, a4, a5, a6, a7⟩ := sharedA.telling fitA hi.le hp (by rw [h]; decide) (by rw [h]; decide)
    obtain ⟨c1, c2⟩ := loop0 (by rw [h]; decide) (by rw [h]; decide)
    obtain ⟨d1, d2⟩ := loop1 (by rw [h]; decide) (by rw [h]; decide)
    obtain ⟨b1, b2⟩ := is_low a4 a3
    have a5 : W.ρ u iu 116385 = a / wide_ false := a5
    have a6 : W.ρ u iu 116386 = sliceOf false x a := a6
    have b2 : sliceOf false x a < 24 := b2
    have b1 : a / wide_ false < sharedBlks k := b1
    refine ⟨3, a / wide_ false, sliceOf false x a, ⟨l.map (taskOf 0), ?_, ?_⟩, .inr (.inr (.inl ⟨rfl, b1, b2⟩)), ?_, fun x hx _ => a7.fresh (home_lt u) rfl x hx, ⟨l, x, a, a1, a3, rfl, rfl, a2⟩, .inl ⟨rfl, h⟩⟩
    · unfold won; rw [show goods (sharedBlks k) (W.tickets u 0 iu) = l ++ [(false, x, a)] from a1, c1, d1]; simp only [goods, List.filter_nil, List.map_nil, List.append_nil, List.map_append, List.map_cons]; rfl
    · rw [List.length_map, a2, htn]; omega
    · have hr := sched_rows (W := W) (t := u) hi.le hp (by rw [h]; decide) (by rw [h]; decide)
      have hs : a / wide_ false % 2 ^ 32 = a / wide_ false := Nat.mod_eq_of_lt (by omega)
      refine ⟨rfl, ?_, ?_, fun h => by omega, fun _ => ⟨rfl, ?_, left_num a5 hr hn2 b1⟩, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
      · change W.ρ u iu 116386 % 2 ^ 32 = _; rw [a6]; exact Nat.mod_eq_of_lt (by omega)
      · change W.ρ u iu 116385 % 2 ^ 32 = _; rw [a5]; exact hs
      · change W.ρ u iu 116385 % 2 ^ 32 = _; rw [a5]; exact hs
  · exact (dead hi.le hp (by rw [h]; decide)).elim
  · right
    have F := fitE S u
    obtain ⟨j, j1, j2, j3, j4, j5⟩ := at07 F.one F.two hi.le hp h
    have hj : j < (W.runs u).length := by omega
    have hpj := hp.mono j1
    have j6 := j4 iu j1 le_rfl
    rw [h] at j6
    rcases turn_at F (fun y _ h1 h2 => began F y (by omega) h1 h2) hj hpj j2 with ⟨-, two, φ, x, a, Q⟩ | ⟨h1, -⟩
    swap
    · exact absurd h1 j5
    obtain ⟨l, q1, q2⟩ := Q.good
    obtain ⟨b1, b2⟩ := is_low Q.low.2 Q.low.1
    have b3 : a / wide_ two < 559 := lt_of_lt_of_le b1 hE
    have w1 : wide_ two = 12 ∨ wide_ two = 14 := wide_is two
    obtain ⟨s1, s2⟩ := stays (t := u) (W := W) (K := 1210) (m := 1) calm1.2.1 (by decide) j1 fun y a b => by rw [j4 y a b.le]; omega
    have s3 : cnt (W.st u) 3117 iu = cnt (W.st u) 3117 (j + 1) := cnt_in j1 fun y a b => by rw [j4 y a b.le]; omega
    obtain ⟨-, e0⟩ := after0 hi.le hp (by rw [h]; decide)
    obtain ⟨d1, d2⟩ := loop1 (by rw [h]; decide) (by rw [h]; decide)
    have hc := cut93 S hj hpj j2 j5
    rw [Q.blk] at hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    have c5 := (tall_le (rowsFor k C (W.ρ u (j + 1) 140712)) (W.ρ u (j + 1) 140713)).2
    have g1 := j3 140707 (by decide); have g2 := j3 140709 (by decide); have g3 := j3 140710 (by decide); have g4 := j3 140712 (by decide); have g5 := j3 140713 (by decide); have g6 := j3 140714 (by decide)
    have sizes : (two = false → W.ρ u (j + 1) 140706 = 6144 ∧ W.ρ u (j + 1) 140705 = 7168) ∧ (two = true → W.ρ u (j + 1) 140706 = 7168 ∧ W.ρ u (j + 1) 140705 = 3072) := by
      obtain ⟨z1, z2⟩ := Q.sizes
      constructor <;> rintro rfl <;> exact ⟨z1, z2⟩
    refine ⟨if two then 2 else 1, a / wide_ two, sliceOf two x a, ⟨(goods (sharedBlks k) (W.tickets u 0 iu)).map (taskOf 0) ++ l.map (taskOf 1), ?_, ?_⟩, ?_, ?_, fun x hx h1 => ?_, ⟨l, x, a, ?_, Q.low.1, ?_, ?_, ?_⟩, .inr (.inl ⟨by cases two <;> simp, h⟩)⟩
    · unfold won; rw [s1, q1, d1]; simp only [goods, List.filter_nil, List.map_nil, List.append_nil, List.map_append, List.map_cons, List.append_assoc]; cases two <;> rfl
    · rw [List.length_append, List.length_map, List.length_map, e0, q2, htn, d2, s3]; omega
    · cases two
      · exact .inl ⟨rfl, b1, b2⟩
      · exact .inr (.inl ⟨rfl, b1, b2⟩)
    · have hk : W.ρ u iu 140707 = if two then 2 else 1 := g1.trans Q.kind
      have m1 : W.ρ u iu 140710 = a / wide_ two := g3.trans Q.blk
      have m2 : W.ρ u iu 140709 = sliceOf two x a := g2.trans Q.slice
      have hq : W.ρ u (j + 1) 140713 < 2 ^ 32 := by omega
      refine ⟨?_, ?_, ?_, fun _ => ?_, fun h => by cases two <;> simp at h, ?_, ?_⟩
      · change W.ρ u iu 140707 % 2 ^ 32 = _; rw [hk]; cases two <;> rfl
      · change W.ρ u iu 140709 % 2 ^ 32 = _; rw [m2]; exact Nat.mod_eq_of_lt (by omega)
      · change W.ρ u iu 140710 % 2 ^ 32 = _; rw [m1]; exact Nat.mod_eq_of_lt (by omega)
      · change CutAt k C _ (W.ρ u iu 140712 % 2 ^ 32) (W.ρ u iu 140713 % 2 ^ 32) (W.ρ u iu 140714 % 2 ^ 32)
        rw [g4, g5, g6, Nat.mod_eq_of_lt (show W.ρ u (j + 1) 140712 < 2 ^ 32 by omega), Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (show W.ρ u (j + 1) 140714 < 2 ^ 32 by omega)]
        exact ⟨c1, c2, c3, c4⟩
      · intro h
        have ht : two = false := by cases two <;> simp at h ⊢
        change W.ρ u iu 140706 % 2 ^ 32 = _ ∧ W.ρ u iu 140705 % 2 ^ 32 = _
        rw [j3 140706 (by decide), j3 140705 (by decide), (sizes.1 ht).1, (sizes.1 ht).2]; exact ⟨rfl, rfl⟩
      · intro h
        have ht : two = true := by cases two <;> simp at h ⊢
        change W.ρ u iu 140706 % 2 ^ 32 = _ ∧ W.ρ u iu 140705 % 2 ^ 32 = _
        rw [j3 140706 (by decide), j3 140705 (by decide), (sizes.2 ht).1, (sizes.2 ht).2]; exact ⟨rfl, rfl⟩
    · have e : loopOf (if two then 2 else 1) = 1 := by cases two <;> rfl
      rw [e, s1] at hx
      rw [e]
      exact Q.did.fresh (home_lt u) x hx (by rw [h1]; cases two <;> rfl)
    · rw [show loopOf (if two then 2 else 1) = 1 by cases two <;> rfl, s1, show twoOf (if two then 2 else 1) = two by cases two <;> rfl]; exact q1
    · rw [show twoOf (if two then 2 else 1) = two by cases two <;> rfl]
    · rw [show twoOf (if two then 2 else 1) = two by cases two <;> rfl]
    · rw [show loopOf (if two then 2 else 1) = 1 by cases two <;> rfl]; exact q2.trans s3.symm
  · right
    obtain ⟨l, x, a, a1, a2, a3, a4, a5, a6, a7⟩ := sharedD.telling fitD hi.le hp (by rw [h]; decide) (by rw [h]; decide)
    obtain ⟨-, e0⟩ := after0 hi.le hp (by rw [h]; decide)
    obtain ⟨-, e1⟩ := after1 S hi.le hp (by rw [h]; decide)
    obtain ⟨b1, b2⟩ := is_low a4 a3
    have a5 : W.ρ u iu 142497 = a / wide_ true := a5
    have a6 : W.ρ u iu 142498 = sliceOf true x a := a6
    have b2 : sliceOf true x a < 28 := b2
    have b1 : a / wide_ true < sharedBlks k := b1
    refine ⟨4, a / wide_ true, sliceOf true x a, ⟨(goods (sharedBlks k) (W.tickets u 0 iu)).map (taskOf 0) ++ ((goods (expertBlks k C) (W.tickets u 1 iu)).map (taskOf 1) ++ l.map (taskOf 2)), ?_, ?_⟩, .inr (.inr (.inr ⟨rfl, b1, b2⟩)), ?_, fun x hx _ => a7.fresh (home_lt u) rfl x hx, ⟨l, x, a, a1, a3, rfl, rfl, a2⟩, .inr (.inr ⟨rfl, h⟩)⟩
    · unfold won; rw [show goods (sharedBlks k) (W.tickets u 2 iu) = l ++ [(true, x, a)] from a1]; simp only [List.map_nil, List.map_append, List.map_cons, List.append_assoc]; rfl
    · rw [List.length_append, List.length_append, List.length_map, List.length_map, List.length_map, a2, e0, e1, htn]; omega
    · have hr := sched_rows2 (W := W) (t := u) hi.le hp (by rw [h]; decide) (by rw [h]; decide)
      have hs : a / wide_ true % 2 ^ 32 = a / wide_ true := Nat.mod_eq_of_lt (by omega)
      refine ⟨rfl, ?_, ?_, fun h => by omega, fun _ => ⟨rfl, ?_, left_num a5 hr hn2 b1⟩, fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩
      · change W.ρ u iu 142498 % 2 ^ 32 = _; rw [a6]; exact Nat.mod_eq_of_lt (by omega)
      · change W.ρ u iu 142497 % 2 ^ 32 = _; rw [a5]; exact hs
      · change W.ρ u iu 142497 % 2 ^ 32 = _; rw [a5]; exact hs
  · left
    obtain ⟨o0, e0⟩ := after0 hi.le hp (by rw [h]; decide)
    obtain ⟨o1, e1⟩ := after1 S hi.le hp (by rw [h]; decide)
    obtain ⟨o2, e2⟩ := after2 hi.le hp (by rw [h]; decide)
    refine ⟨⟨h, ?_, o0, o1, o2⟩, fun x hx => ?_⟩
    · unfold won; rw [List.length_append, List.length_append, List.length_map, List.length_map, List.length_map, e0, e1, e2, htn]; omega
    · interval_cases x <;> rfl
end World
end Lachesis.MegaMoeEightGpus

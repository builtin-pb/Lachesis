import Tools.Check
import Mathlib.Data.Finset.Card

/-!
# The checker's search reductions change no verdict

`Prog.admittedRuns` (`Tools/Check.lean`) computes a program's admitted runs faster than its specification,
`admittedRunsFold`: `admitStep` folded over every candidate in `cands`' order, each rendezvous's arrivals taken in one
order (`Prog.oneOrder`, argued there). The search chooses reads-from options depth-first (`cutRuns`, in `cutOrder`),
drops a partial choice once a blocking read whose value the choice fixes fails its exit condition, and puts the kept
leaves back in `cands`' order (`rankLt`). Proved here:
- A candidate failing an exit condition changes no fold (`admitStep_needOk`). Every closure ends (`closureB_isSome`,
  `sat_isSome`), so the step tests no closure for decidedness.
- A value `fixedW` calls fixed is the same in every realization agreeing on the chosen sources (`rval_fixed`). So every
  candidate below a dropped partial choice fails `needOk` (`needOk_false_of_cut`).
- The fold is each candidate's step from the empty accumulator, appended in order (`admitStep_acc`, `foldl_admitStep`).
  So the search may judge its leaves apart and fold their steps in afterwards.
- The program's table of `waitsFor` (`Tabs.waits`) changes no closure: neither execution precedence (`times_tabs`) nor
  the stall search's closedness test and holds (`closed_tabs`, `held_tabs`).
- The unsampled loop over the admitted runs is the loop over `Prog.Admitted` (`Check.lean`'s `forIn_admitted`,
  `runsFold_eq`, `coFold_eq`), the coherence orders and candidates built as the loop reaches them.

**Open: argued, not proved.**
- `P.admittedRuns = admittedRunsFold P` (`AdmittedRunsExact`, whose doc gives the argument).
- `Prog.stalls` tests the fourteen-event bound over every choice before any choice builds its sets, then flat-maps
  the choices' sets and sorts them stably by the free events they do. So it gives `none` when some choice with a
  waiting thread leaves more than fourteen free events, and otherwise every choice's sets, fewer free events first. It
  also gives `none` past 2^16 choices.
- `Wit.axScPerLoc` judges exactly the sets of accesses pairwise atomic with each other that no access extends,
  enumerated by Bron–Kerbosch (`maxCliques`, whose doc gives the argument).
- A search stopped at what its mark needs (`Search.grow`'s `need`) reports only what the full search also finds, since
  what it found only grows (`Search.grow`'s doc). It may be decided where the full search, cut short by a bound after
  the witness, is not.
-/

namespace Lachesis.Exact

open Lachesis Lachesis.Check

/-- A saturation whose start and successors stay below `n` ends within `n + 1 - |S|` rounds. -/
theorem sat_isSome (succ : Nat → List Nat) (n : Nat) (hs : ∀ a, ∀ y ∈ succ a, y < n) :
    ∀ (f : Nat) (S : List Nat), (∀ y ∈ S, y < n) → n < f + S.toFinset.card → (sat succ f S).isSome := by
  intro f
  induction f with
  | zero =>
    intro S hS hlt
    have hsub : S.toFinset ⊆ Finset.range n := fun y hy => Finset.mem_range.2 (hS y (List.mem_toFinset.1 hy))
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  | succ f ih =>
    intro S hS hlt
    simp only [sat]
    split
    · rfl
    · rename_i hne
      have hne' : newOf succ S ≠ [] := by simpa using hne
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne'
      have hy' := hy
      simp [newOf] at hy'
      obtain ⟨⟨a, _, hya⟩, hyS⟩ := hy'
      apply ih
      · intro z hz
        rcases List.mem_append.1 hz with h | h
        · exact hS z h
        · have h' := List.mem_dedup.1 h
          simp [newOf] at h'
          obtain ⟨⟨b, _, hzb⟩, _⟩ := h'
          exact hs b z hzb
      · have hsub : insert y S.toFinset ⊆ (S ++ (newOf succ S).dedup).toFinset := by
          intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz
          · exact List.mem_toFinset.2 (List.mem_append.2 (Or.inr (List.mem_dedup.2 hy)))
          · exact List.mem_toFinset.2 (List.mem_append.2 (Or.inl (List.mem_toFinset.1 hz)))
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (fun h => hyS (List.mem_toFinset.1 h))] at h1
        omega

/-- Every closure the checker takes ends. -/
theorem closureB_isSome (n : Nat) (r : Nat → Nat → Bool) (x : Nat) : (closureB n r x).isSome := by
  have hs : ∀ a, ∀ y ∈ succOf n r a, y < n := by
    intro a y hy
    simp only [succOf, List.mem_filter, List.mem_range] at hy
    exact hy.1
  exact sat_isSome _ n hs (n + 1) _ (hs x) (by omega)

/-- A candidate failing an exit condition changes no fold of `admitStep`. -/
theorem admitStep_needOk (P : Prog) (S : Prog.Tabs) (acc : List (Wit × Facts)) (R : Real)
    (h : Wit.needOk P { R, vs := Real.vals P R, G := Real.withVals P (Real.vals P R) } = false) :
    P.admitStep S acc R = acc := by
  simp [Prog.admitStep, Prog.tabled_eq, h]

/-! ## The value lemma: a value `fixedW` calls fixed is the same in every completion

The values are rounds of `Real.valsStep` to a fixpoint (`Real.vals`). A fixed write's value is the same at every round
(`wval_fixed`), and the rounds stop at a fixpoint or after `n + 1` rounds, so two realizations agreeing on the chosen
sources stop at a round where it is the same (`vals_go`, `stop_eq`). These lemmas take the program's execution to be its
layout's (`P.G = P.toLayout.exec`, as `Layout.prog` builds it): `fixedW` reads what an event reads and writes through
`P.G`, and the values through the events. -/

theorem find?_congr' {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem assembleOf_congr (P : Prog) (src : List (Nat × Nat)) (wv wv' : Nat → Val) (fill : Bool)
    (h : ∀ p ∈ src, wv p.2 = wv' p.2) : Real.assembleOf P src wv fill = Real.assembleOf P src wv' fill := by
  have hm :
      (List.map (fun x : Nat × Nat => ((P.space x.1).bits,
        (wv x.2).part (P.space x.1).bits (Real.lookupPos P (Real.fpBig P src) x.2 x.1))) src) =
      (List.map (fun x : Nat × Nat => ((P.space x.1).bits,
        (wv' x.2).part (P.space x.1).bits (Real.lookupPos P (Real.fpBig P src) x.2 x.1))) src) :=
    List.map_congr_left (fun p hp => by rw [h p hp])
  have hf : src.find? (fun x => (wv x.2).obj) = src.find? (fun x => (wv' x.2).obj) :=
    find?_congr' (fun p hp => by rw [h p hp])
  simp only [Real.assembleOf]
  rw [hf, hm]
  split
  · rename_i heq
    exact h _ (List.mem_of_find?_eq_some heq)
  · rfl

/-- Two realizations agree on the sources of the events `ch` marks. -/
def Agree (R R' : Real) (ch : Nat → Bool) : Prop := ∀ i, ch i = true → R.rf.getD i [] = R'.rf.getD i []

theorem srcs_eq (P : Prog) (R R' : Real) (ch : Nat → Bool) (h : Agree R R' ch) (i : Nat) (hi : ch i = true) :
    Real.srcs P R i = Real.srcs P R' i := by
  simp only [Real.srcs, h i hi]

theorem mem_srcs (P : Prog) (R : Real) (i : Nat) (p : Nat × Nat) (hp : p ∈ Real.srcs P R i) :
    p.2 ∈ R.rf.getD i [] := by
  simp only [Real.srcs] at hp
  exact (List.of_mem_zip hp).2

/-- A write's value reads the values `vs` only at its copy's source read, or at itself where it writes an update of
what it read. -/
theorem wv_congr (P : Prog) (hG : P.G = P.toLayout.exec) (vs vs' : Array Val) (w : Nat)
    (hs : ∀ r, Real.srcOf P w = some r → vs.getD r (.num 0) = vs'.getD r (.num 0))
    (hw : (P.reads w && P.writes w) = true → vs.getD w (.num 0) = vs'.getD w (.num 0)) :
    wvOf (Real.withVals P vs) w = wvOf (Real.withVals P vs') w := by
  have hev : P.G.ev w = P.ev w := by rw [hG]; rfl
  unfold wvOf Exec.wv
  simp only [Real.withVals]
  cases hP : P.ev w with
  | init l v => simp [Event.withVal]
  | own t r k e =>
    cases e with
    | acc a =>
      rcases a with ⟨fp, a⟩
      cases a with
      | rmw s u b v =>
        have h1 : (P.reads w && P.writes w) = true := by
          simp [Prog.reads, Prog.writes, Exec.Writes, Exec.acc?, hev, hP, Op.reads, Op.writes, Op.mapR]
        simp [Event.withVal, Op.withVal, Exec.acc?, Op.mapR, hP, hw h1]
      | _ => simp [Event.withVal, Op.withVal, Exec.acc?, Op.mapR, hP]
    | _ => simp [Event.withVal, Exec.acc?, hP]
  | unit i b =>
    rcases b with ⟨fp, b⟩
    cases b with
    | copy s =>
      have h1 := hs s (by simp [Real.srcOf, hP])
      simp [Event.withVal, Op.withVal, Exec.acc?, Exec.rv, hP, h1]
    | rmw s u b v =>
      have h1 : (P.reads w && P.writes w) = true := by
        simp [Prog.reads, Prog.writes, Exec.Writes, Exec.acc?, hev, hP, Op.reads, Op.writes]
      simp [Event.withVal, Op.withVal, Exec.acc?, hP, hw h1]
    | _ => simp [Event.withVal, Op.withVal, Exec.acc?, hP]

/-- A round's write values, computed once (`Real.valsStep`), are `wvOf`'s. -/
theorem memo_wv (P : Prog) (f : Nat → Val) : (fun w => (P.rng.map f).toArray.getD w (f w)) = f := by
  funext w
  by_cases hw : w < P.n <;> simp [Layout.rng, Array.getD_eq_getD_getElem?, hw]

/-- One round of reading, at one event. -/
theorem valsStep_getD (P : Prog) (R : Real) (vs : Array Val) (i : Nat) :
    (Real.valsStep P R vs).getD i (.num 0) =
      if i < P.n then
        (if P.reads i && !P.isInit i then Real.assembleOf P (Real.srcs P R i) (wvOf (Real.withVals P vs)) (P.isAccess i)
         else .num 0)
      else .num 0 := by
  unfold Real.valsStep
  simp only [memo_wv]
  by_cases hi : i < P.n
  · simp [Layout.rng, hi, Array.getD_eq_getD_getElem?]
  · simp [Layout.rng, hi, Array.getD_eq_getD_getElem?]

/-- The rounds of reading from no values. -/
def rounds (P : Prog) (R : Real) (k : Nat) : Array Val := (Real.valsStep P R)^[k] (Array.replicate P.n (.num 0))

/-- A write whose value `fixedW` calls fixed writes the same value at every round of reading in every realization
agreeing on the chosen sources. -/
theorem wval_fixed (P : Prog) (hG : P.G = P.toLayout.exec) (R R' : Real) (ch : Nat → Bool) (h : Agree R R' ch) :
    ∀ f w, Prog.fixedW P (fun i => R.rf.getD i []) ch f w = true →
      ∀ k, wvOf (Real.withVals P (rounds P R k)) w = wvOf (Real.withVals P (rounds P R' k)) w := by
  -- A chosen read whose sources' values are the same at every round reads the same value at every round.
  have hread : ∀ r, ch r = true →
      (∀ w ∈ R.rf.getD r [], ∀ k, wvOf (Real.withVals P (rounds P R k)) w = wvOf (Real.withVals P (rounds P R' k)) w) →
      ∀ k, (rounds P R k).getD r (.num 0) = (rounds P R' k).getD r (.num 0) := by
    intro r hr hw k
    cases k with
    | zero => rfl
    | succ k =>
      simp only [rounds, Function.iterate_succ_apply']
      rw [valsStep_getD, valsStep_getD]
      rw [srcs_eq P R R' ch h r hr]
      congr 2
      apply assembleOf_congr
      intro p hp
      exact hw p.2 (by rw [← srcs_eq P R R' ch h r hr] at hp; exact mem_srcs P R r p hp) k
  intro f
  induction f with
  | zero => intro w hw; simp [Prog.fixedW] at hw
  | succ f ih =>
    intro w hw k
    apply wv_congr P hG
    · intro r hr
      simp only [Prog.fixedW, hr, Bool.and_eq_true, List.all_eq_true] at hw
      exact hread r hw.1 (fun w' hw' => ih w' (hw.2 w' hw')) k
    · intro hrw
      cases hs : Real.srcOf P w with
      | some r =>
        -- A copy reads nothing: it is no write of an update.
        exfalso
        have hP : ∃ i fp, P.ev w = .unit i ⟨fp, .copy r⟩ := by
          unfold Real.srcOf at hs
          split at hs
          · rename_i i fp s' heq
            simp only [Option.some.injEq] at hs
            exact ⟨i, fp, by rw [heq, hs]⟩
          · simp at hs
        obtain ⟨i, fp, hP⟩ := hP
        simp [Prog.reads, hG, Exec.acc?, Layout.exec, hP, Op.reads] at hrw
      | none =>
        simp only [Prog.fixedW, hs, hrw, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          List.all_eq_true] at hw
        exact hread w hw.1 (fun w' hw' => ih w' (hw.2 w' hw')) k

/-- The rounds of `Real.vals` stop at a fixpoint of `valsStep`, or when they run out. -/
theorem vals_go (P : Prog) (R : Real) : ∀ (fuel : Nat) (vs : Array Val), ∃ m, m ≤ fuel ∧
    Real.vals.go P R fuel vs = (Real.valsStep P R)^[m] vs ∧
    (m = fuel ∨ Real.valsStep P R ((Real.valsStep P R)^[m] vs) = (Real.valsStep P R)^[m] vs) := by
  intro fuel
  induction fuel with
  | zero => intro vs; exact ⟨0, le_refl _, rfl, Or.inl rfl⟩
  | succ k ih =>
    intro vs
    by_cases hq : Real.valsStep P R vs = vs
    · refine ⟨0, Nat.zero_le _, ?_, Or.inr hq⟩
      simp [Real.vals.go, hq]
    · obtain ⟨m, hm, hgo, hst⟩ := ih (Real.valsStep P R vs)
      refine ⟨m + 1, by omega, ?_, ?_⟩
      · simp only [Real.vals.go, beq_iff_eq, hq, ↓reduceIte, hgo, Function.iterate_succ_apply]
      · rcases hst with h | h
        · exact Or.inl (by omega)
        · right; simpa only [Function.iterate_succ_apply] using h

/-- Two sequences equal at every round, each stopped at a round no later than `N` and constant from it unless it is
`N`, agree where they stop. -/
theorem stop_eq {α : Type} (a b : Nat → α) (hab : ∀ k, a k = b k) (N m m' : Nat) (hm : m ≤ N) (hm' : m' ≤ N)
    (sa : m = N ∨ ∀ j, m ≤ j → a j = a m) (sb : m' = N ∨ ∀ j, m' ≤ j → b j = b m') : a m = b m' := by
  by_cases hle : m ≤ m'
  · rcases sa with rfl | sa
    · have : m' = m := by omega
      rw [this, hab]
    · rw [← sa m' hle, hab]
  · rcases sb with rfl | sb
    · omega
    · rw [hab, sb m (by omega)]

theorem rounds_stable (P : Prog) (R : Real) (m : Nat)
    (h : Real.valsStep P R (rounds P R m) = rounds P R m) : ∀ j, m ≤ j → rounds P R j = rounds P R m := by
  intro j hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  simp only [rounds] at h ⊢
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed h]

/-- A read whose sources `ch` fixes reads the same value in every realization agreeing on them. -/
theorem rval_fixed (P : Prog) (hG : P.G = P.toLayout.exec) (R R' : Real) (ch : Nat → Bool) (h : Agree R R' ch)
    (b : Nat) (hb : ch b = true) (hf : (R.rf.getD b []).all (Prog.fixedW P (fun i => R.rf.getD i []) ch P.n) = true) :
    (Real.vals P R).getD b (.num 0) = (Real.vals P R').getD b (.num 0) := by
  simp only [List.all_eq_true] at hf
  -- The read's value is the same at every round.
  have hk : ∀ k, (rounds P R k).getD b (.num 0) = (rounds P R' k).getD b (.num 0) := by
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      simp only [rounds, Function.iterate_succ_apply']
      rw [valsStep_getD, valsStep_getD, srcs_eq P R R' ch h b hb]
      congr 2
      apply assembleOf_congr
      intro p hp
      exact wval_fixed P hG R R' ch h P.n p.2
        (hf p.2 (by rw [← srcs_eq P R R' ch h b hb] at hp; exact mem_srcs P R b p hp)) k
  obtain ⟨m, hm, hgo, hst⟩ := vals_go P R (P.n + 1) (Array.replicate P.n (.num 0))
  obtain ⟨m', hm', hgo', hst'⟩ := vals_go P R' (P.n + 1) (Array.replicate P.n (.num 0))
  simp only [Real.vals, hgo, hgo']
  apply stop_eq (fun k => (rounds P R k).getD b (.num 0)) (fun k => (rounds P R' k).getD b (.num 0)) hk (P.n + 1)
    m m' hm hm'
  · rcases hst with h1 | h1
    · exact Or.inl h1
    · exact Or.inr fun j hj => by simp only [rounds_stable P R m h1 j hj]
  · rcases hst' with h1 | h1
    · exact Or.inl h1
    · exact Or.inr fun j hj => by simp only [rounds_stable P R' m' h1 j hj]

/-- What a read answers reads the values only at itself. -/
theorem answers_congr (P : Prog) (vs vs' : Array Val) (b : Nat) (h : vs.getD b (.num 0) = vs'.getD b (.num 0)) :
    answersOf (Real.withVals P vs) b = answersOf (Real.withVals P vs') b := by
  simp only [answersOf, Exec.acc?, Real.withVals, h]

/-- The cut is sound: a blocking read of the program whose fixed value fails its exit condition makes every realization
agreeing on the chosen sources fail `needOk`. -/
theorem needOk_false_of_cut (P : Prog) (hG : P.G = P.toLayout.exec) (R R' : Real) (ch : Nat → Bool)
    (h : Agree R R' ch) (b : Nat) (hbl : b ∈ P.blockers) (hb : ch b = true)
    (hf : (R.rf.getD b []).all (Prog.fixedW P (fun i => R.rf.getD i []) ch P.n) = true)
    (hans : answersOf (Real.withVals P (Real.vals P R)) b = false) :
    Wit.needOk P { R := R', vs := Real.vals P R', G := Real.withVals P (Real.vals P R') } = false := by
  rw [answers_congr P _ _ b (rval_fixed P hG R R' ch h b hb hf)] at hans
  simp only [Wit.needOk, List.all_eq_false]
  exact ⟨b, hbl, by simp [Wit.leftOpen, hans]⟩

/-! ## The table of `waitsFor` changes no closure

A closure over any table of successors holds what the table's relation reaches (`closureT_mem`). So execution
precedence, built from the table and the reads-from pairs, holds what it holds over `waitsFor` (`times_tabs`). -/

/-- The table of `waitsFor` answers as `waitsFor` below `n`. -/
theorem look_waits (P : Prog) (a b : Nat) (ha : a < P.n) (hb : b < P.n) :
    Wit.look P.tabs.waits a b = P.waitsFor a b := by
  simp [Wit.look, Prog.tabs, Prog.row, Prog.waitsFor, Layout.rng, ha, hb]

/-- A closure over a table of successors below `n` holds exactly what the table's relation reaches. -/
theorem closureT_mem (n : Nat) (t : Array (List Nat)) (ht : ∀ a, ∀ y ∈ t.getD a [], y < n) (x y : Nat) :
    inClosure (closureT n t x) y = true ↔ Relation.TransGen (fun a b => b ∈ t.getD a []) x y := by
  rw [closureT_sat n t x ht]
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1
    (sat_isSome (t.getD · []) n ht (n + 1) (t.getD x []) (ht x) (by omega))
  rw [hT]
  simp only [inClosure, Option.getD_some, List.contains_iff_mem]
  exact sat_spec (t.getD · []) x (n + 1) _ T (fun y hy => Relation.TransGen.single hy) (fun y hy => hy) hT y

/-- Relations agreeing from every event below `n`, each stepping only below `n`, reach alike from below `n`. -/
theorem transGen_congr_lt (n : Nat) (r s : Nat → Nat → Prop) (hr : ∀ a b, r a b → b < n)
    (h : ∀ a b, a < n → r a b → s a b) (x y : Nat) (hx : x < n) (hxy : Relation.TransGen r x y) :
    Relation.TransGen s x y := by
  have key : ∀ y, Relation.TransGen r x y → Relation.TransGen s x y ∧ y < n := by
    intro y hxy
    induction hxy with
    | single hab => exact ⟨.single (h _ _ hx hab), hr _ _ hab⟩
    | tail _ hbc ih => exact ⟨.tail ih.1 (h _ _ ih.2 hbc), hr _ _ hbc⟩
  exact (key y hxy).1

theorem foldl_pairs (n : Nat) (ps : List (Nat × Nat)) (t : Array (List Nat)) :
    (ps.foldl (fun t (p : Nat × Nat) => if p.2 < n then t.modify p.1 (p.2 :: ·) else t) t).size = t.size ∧
    ∀ a b, a < t.size → (b ∈ (ps.foldl (fun t (p : Nat × Nat) => if p.2 < n then t.modify p.1 (p.2 :: ·) else t)
      t).getD a [] ↔ b ∈ t.getD a [] ∨ ((a, b) ∈ ps ∧ b < n)) := by
  induction ps generalizing t with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hs, hm⟩ := ih (if p.2 < n then t.modify p.1 (p.2 :: ·) else t)
    refine ⟨by simp only [List.foldl_cons, hs]; split <;> simp, fun a b ha => ?_⟩
    simp only [List.foldl_cons]
    rw [hm a b (by split <;> simp [ha])]
    split <;> simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, ha] <;> grind

theorem succPairs_size (n : Nat) (ps : List (Nat × Nat)) : (succPairs n ps).size = n := by
  simpa [succPairs] using (foldl_pairs n ps (Array.replicate n [])).1

theorem mem_succPairs (n : Nat) (ps : List (Nat × Nat)) (a b : Nat) (ha : a < n) :
    b ∈ (succPairs n ps).getD a [] ↔ (a, b) ∈ ps ∧ b < n := by
  simp only [succPairs]
  rw [(foldl_pairs n ps (Array.replicate n [])).2 a b (by simpa using ha)]
  simp [Array.getD_eq_getD_getElem?, ha]

theorem mem_succUnion (s t : Array (List Nat)) (a b : Nat) (hs : a < s.size) (ht : a < t.size) :
    b ∈ (succUnion s t).getD a [] ↔ b ∈ s.getD a [] ∨ b ∈ t.getD a [] := by
  simp [succUnion, Array.getD_eq_getD_getElem?, hs, ht]

theorem mem_rfPairs (P : Prog) (R : Real) (a b : Nat) :
    (a, b) ∈ Real.rfPairs P R ↔ b < P.n ∧ Real.rfB P R a b = true := by
  simp only [Real.rfPairs, Real.rfB, List.mem_flatMap, Layout.rng, List.mem_range]
  constructor
  · rintro ⟨b', hb', h⟩
    split at h
    · obtain ⟨h1, h2, rfl⟩ : a ∈ Real.rfOf P R b' ∧ P.writes a = true ∧ b' = b := by simpa using h
      simp_all [List.contains_iff_mem]
    · simp at h
  · rintro ⟨hb, h⟩
    exact ⟨b, hb, by simp_all [List.contains_iff_mem]⟩

/-- Execution precedence (`Wit.times`, built from the program's table of `waitsFor` and the reads-from pairs) holds
exactly the closure over `waitsFor` and `objRf`: the tables change no time closure. -/
theorem times_tabs (P : Prog) (W : Wit) (x y : Nat) (hx : x < P.n) :
    inClosure ((Wit.times P W P.tabs).getD x none) y = true ↔
      Closure P.n (fun a b => P.waitsFor a b || Wit.objRf P W a b) x y := by
  have hws : P.tabs.waitsS.size = P.n := by simp [Prog.tabs, Layout.rng, Layout.n]
  let ps := (Real.rfPairs P W.R).filter fun (p : Nat × Nat) => P.G.obj p.2 || P.G.blocks p.2
  have hmem : ∀ a b, a < P.n →
      (b ∈ (succUnion P.tabs.waitsS (succPairs P.n ps)).getD a [] ↔
        b < P.n ∧ (P.waitsFor a b || Wit.objRf P W a b) = true) := by
    intro a b ha
    rw [mem_succUnion _ _ a b (by rw [hws]; exact ha) (by rw [succPairs_size]; exact ha), mem_succPairs _ _ a b ha]
    have hw : b ∈ P.tabs.waitsS.getD a [] ↔ b < P.n ∧ P.waitsFor a b = true := by
      by_cases hb : b < P.n
      · rw [← look_waits P a b ha hb]
        simp [Prog.tabs, Wit.look, Layout.rng, ha, hb, Array.getD_eq_getD_getElem?]
      · simp [Prog.tabs, Layout.rng, ha, hb, Array.getD_eq_getD_getElem?]
    rw [hw]
    simp only [ps, List.mem_filter, mem_rfPairs, Bool.or_eq_true, Wit.objRf, Wit.rfB, Real.rfB, Bool.and_eq_true]
    grind
  have ht : ∀ a, ∀ b ∈ (succUnion P.tabs.waitsS (succPairs P.n ps)).getD a [], b < P.n := by
    intro a b hb
    by_cases ha : a < P.n
    · exact ((hmem a b ha).1 hb).1
    · have : (succUnion P.tabs.waitsS (succPairs P.n ps)).getD a [] = [] := by
        simp [succUnion, Array.getD_eq_getD_getElem?, hws, succPairs_size, ha]
      rw [this] at hb; simp at hb
  have hget : (Wit.times P W P.tabs).getD x none = closureT P.n (succUnion P.tabs.waitsS (succPairs P.n ps)) x := by
    simp [Wit.times, Prog.closuresOf, Layout.rng, hx, ps]
  rw [hget, closureT_mem _ _ ht]
  constructor
  · exact transGen_congr_lt P.n _ _ ht (fun a b ha h => (hmem a b ha).1 h) x y hx
  · exact transGen_congr_lt P.n _ _ (fun a b h => h.1) (fun a b ha h => (hmem a b ha).2 h) x y hx

theorem all_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.all_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- The stall search's closedness test with the table is the test over `waitsFor`: it asks only about the program's
events. -/
theorem closed_tabs (P : Prog) (D : List Bool) : P.closed P.tabs D =
    P.rng.all fun e => !D.getD e true ||
      (P.rng.all fun a => !P.waitsFor a e || D.getD a true) &&
      (P.rng.all fun u => P.G.issueOf u != some e || D.getD u true) &&
      match Real.srcOf P e with
      | some a => D.getD a true
      | none => true := by
  unfold Prog.closed
  apply all_congr'
  intro e he
  rw [all_congr' (l := P.rng) (g := fun a => !P.waitsFor a e || D.getD a true)
    (fun a ha => by rw [look_waits P a e (List.mem_range.1 ha) (List.mem_range.1 he)])]
  rfl

/-- The stall search's holds from a step of the program (`waitsFor`'s closure) are the same with the table. -/
theorem held_tabs (P : Prog) (b : Nat) (hb : b < P.n) :
    closureB P.n (Wit.look P.tabs.waits) b = closureB P.n P.waitsFor b :=
  closureB_congr _ _ _ (fun a e ha he => look_waits P a e ha he) b hb

/-- One step of the fold appends what the step gives from the empty accumulator. -/
theorem admitStep_acc (P : Prog) (S : Prog.Tabs) (acc : List (Wit × Facts)) (R : Real) :
    P.admitStep S acc R = acc ++ P.admitStep S [] R := by
  simp only [Prog.admitStep]
  split_ifs <;> simp

/-- The fold over any candidates is each candidate's step from the empty accumulator, appended in order. -/
theorem foldl_admitStep (P : Prog) (S : Prog.Tabs) (L : List Real) : ∀ acc : List (Wit × Facts),
    L.foldl (P.admitStep S) acc = acc ++ L.flatMap (fun R => P.admitStep S [] R) := by
  induction L with
  | nil => intro acc; simp
  | cons R L ih =>
    intro acc
    rw [List.foldl_cons, ih, admitStep_acc P S acc R]
    simp [List.append_assoc]

/-- The specification of `Prog.admittedRuns`: `admitStep` folded over every candidate, in `cands`' order, with its time
closures read from the program's table (which changes none: `times_tabs`), built once. -/
def admittedRunsFold (P : Prog) : List (Wit × Facts) :=
  let S := P.tabs
  P.cands.foldl (P.admitStep S) []

/-- The search computes its specification. Open: argued, not proved. A proof still needs the enumeration:
- With no cut, `cutRuns`' leaves are the elements of `List.sections (P.rfOpts co)`, each once. Each leaf picks one
  option per event, and `cutOrder` is a permutation of `P.rng`, so every leaf agrees with its ancestors on their chosen
  events and distinct leaves have distinct choice indices. Sorting the leaves by `rankLt`, which compares indices from
  the last event's, gives Batteries' `List.sections` order, whose first list varies fastest.
- A blocking read that is fixed and meets its exit condition at a node stays so below it: `fixedW` only grows with the
  chosen events, and its value stays the same by `rval_fixed`. So the search tests it once on a path.
- A leaf's array of sources is its candidate's (`List.toArray` of a section).
- The coherence orders and sources the search drops give no admitted candidate. What every realization holds
  (`Prog.fixedCause`, `Prog.fixedBefore`) is contained in each realization's causality and execution precedence: each
  term of `Wit.causeTabs` only grows with the synchronization table, base causality, observation and the joins, and
  `Wit.times` closes `Tabs.waits` with more. So an order putting a writer after one that causes it fails `axCohCause` (the keys'
  orders form one coherence order, `coConsistent`), and a source caused by its read, after it, or older than a write
  causing the read fails `axCohCause` or `Real.ntaB`. Hand-built rows decide these cases (`Tests/Defects.lean`'s
  `rows_exact`). -/
def AdmittedRunsExact : Prop := ∀ P : Prog, P.admittedRuns = admittedRunsFold P

end Lachesis.Exact

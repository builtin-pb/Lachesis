import Kernels.GatedDelta.HangWord

/-! # What the twelve warps have ahead fits together -/

namespace Lachesis.GatedDelta
open Front Flow Protocol

variable {k : KLaunch} {c w : Nat}

theorem Beat.inners.bar {x : Option Bar} {z : Bar} {bs : List Beat} (h : inners x bs) (ne : x ≠ some z) : .bar z ∉ bs := fun m => by
  have := h _ m; simp only [inner, beq_iff_eq] at this; exact ne this
theorem Beat.inners.tmem {x : Option Bar} {bs : List Beat} (h : inners x bs) : ∀ b ∈ bs, b.tmem = false := fun b m => by
  have := h _ m; cases b <;> first | rfl | cases this

/-- The meetings before the first barrier. -/
def rise (w : Nat) : List Beat := List.replicate 3 .meet ++ if w = 0 then List.replicate 32 .meet else []
theorem rise_meet : ∀ b ∈ rise w, b = .meet := fun b m => by
  unfold rise at m; split at m <;> simp at m <;> tauto
theorem rise_count {z : Bar} : (rise w).count (.bar z) = 0 := List.count_eq_zero.2 fun m => by cases rise_meet _ m
theorem rise_key : (rise w).filter Beat.key = [] := List.filter_eq_nil_iff.2 fun b m => by rw [rise_meet b m]; decide

theorem ahead_eq (bs : Nat → Nat → List Beat) (c w : Nat) : ahead bs c w = rise w ++ .bar .start :: ((if w < 8 then [] else [.regs 359]) ++ bs c w) := by
  simp [ahead, rise]

/-- The five kinds of warps. -/
theorem due_forms (k : KLaunch) (c : Nat) :
    (∃ I, Beat.inners (some .inverse) I ∧ ∀ w < 4, dueOf k c w = .regs 365 :: .bar .alloc :: (I ++ [.bar .finish])) ∧
    (∃ I l, Beat.inners (some .state) I ∧ (∃ x y, l = [.op x, .op y]) ∧ ∀ w, 4 ≤ w → w < 8 →
      dueOf k c w = .regs 2141 :: ((if w = 4 then [.take] else []) ++ .bar .alloc :: (I ++ .bar .finish :: ((if w = 4 then [.give, .free] else []) ++ l)))) ∧
    (∀ w, w = 8 ∨ w = 10 → ∃ I, Beat.inners none I ∧ dueOf k c w = .bar .alloc :: I) ∧ (∀ w, w = 9 ∨ w = 11 → Beat.inners none (dueOf k c w)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨I, h1, h2⟩ := Inverse.due_inner k c
    refine ⟨I, h1, fun w hw => ?_⟩
    rw [← h2]; simp [dueOf, role, hw]
  · obtain ⟨I, l, h1, h2, h3⟩ := State.due_inner k c
    refine ⟨I, l, h1, h2, fun w lo hi => ?_⟩
    rw [← h3]; simp [dueOf, role, hi, show ¬w < 4 by omega]
  · rintro w (rfl | rfl)
    · exact First.due_inner k c
    · exact Second.due_inner k c
  · rintro w (rfl | rfl)
    · exact Loader.due_inner k c
    · exact Output.due_inner k c

theorem kinds {w : Nat} (h : w < 12) : w < 4 ∨ (4 ≤ w ∧ w < 8) ∨ (w = 8 ∨ w = 10) ∨ (w = 9 ∨ w = 11) := by omega

/-- How often each kind of warp comes to each barrier. -/
theorem bar_counts (k : KLaunch) (c : Nat) : ∃ a b, ∀ w < 12, ∀ z, (ahead (dueOf k) c w).count (.bar z) = match z with
    | .start => 1 | .alloc => if w ≤ 8 ∨ w = 10 then 1 else 0 | .inverse => if w < 4 then a else 0 | .state => if 4 ≤ w ∧ w < 8 then b else 0 | .finish => if w < 8 then 1 else 0 := by
  obtain ⟨⟨I, i1, i2⟩, ⟨J, l, j1, ⟨x, y, rfl⟩, j2⟩, h3, h4⟩ := due_forms k c
  refine ⟨I.count (.bar .inverse), J.count (.bar .state), fun w hw z => ?_⟩
  have zero {o : Option Bar} {bs : List Beat} (h : Beat.inners o bs) {z : Bar} (ne : o ≠ some z) : bs.count (.bar z) = 0 := List.count_eq_zero.2 (h.bar ne)
  rw [ahead_eq, List.count_append, rise_count]
  rcases kinds hw with h | h | h | h
  · have := @zero _ _ i1
    rw [i2 w h, ite_eq_left (by omega)]
    cases z <;> simp [List.count_cons, List.count_append, this, h] <;> omega
  · have := @zero _ _ j1
    rw [j2 w h.1 h.2, ite_eq_left h.2]
    cases z <;> split <;> simp [List.count_cons, List.count_append, this] <;> omega
  · obtain ⟨K, k1, k2⟩ := h3 w h
    have := @zero _ _ k1
    rw [k2, ite_eq_right (by omega)]
    cases z <;> simp [List.count_cons, this] <;> omega
  · have := @zero _ _ (h4 w h)
    rw [ite_eq_right (by omega)]
    cases z <;> simp [List.count_cons, this] <;> omega

theorem due_tuned (k : KLaunch) : Tuned (ahead (dueOf k)) := by
  have fit : Members (ahead (dueOf k)) := fun c w z hw m => by
    obtain ⟨a, b, e⟩ := bar_counts k c
    have := (List.count_pos_iff.2 m).trans_eq (e w hw z)
    cases z <;> simp only [Bar.seat] at this ⊢ <;> split_ifs at this ⊢ <;> first | rfl | omega
  refine ⟨fit, fun c w w' z hw hw' h h' => ?_, fun c => ?_, fun c w hw _ => ?_, fun c w hw h => ?_, fun c w w' hw hw' e => ?_⟩
  · obtain ⟨a, b, e⟩ := bar_counts k c
    rw [e w hw z, e w' hw' z]
    cases z <;> simp only [Bar.seat] at h h' <;> split_ifs at h h' <;> simp at h h' <;> simp only <;> (try split_ifs) <;> omega
  · obtain ⟨⟨I, i1, i2⟩, ⟨J, l, j1, ⟨x, y, rfl⟩, j2⟩, h3, h4⟩ := due_forms k c
    refine ⟨rise 4 ++ [.bar .start, .regs 2141], _, by rw [ahead_eq, j2 4 (by decide) (by decide)]; simp; rfl, fun b m => ?_, fun m => ?_, fun w ne b m => ?_⟩
    · rcases List.mem_append.1 m with m | m
      · rw [rise_meet b m]; rfl
      · simp at m; rcases m with rfl | rfl <;> rfl
    · simp at m; cases j1.tmem _ m
    · rw [ahead_eq] at m
      rcases List.mem_append.1 m with m | m
      · rw [rise_meet b m]; rfl
      rcases List.mem_cons.1 m with rfl | m
      · rfl
      by_cases lt : w < 12
      swap
      · have : dueOf k c w = Output.due k c := by simp [dueOf, role, show ¬w < 4 by omega, show ¬w < 8 by omega, show w ≠ 8 by omega, show w ≠ 9 by omega, show w ≠ 10 by omega]
        rw [this, ite_eq_right (by omega)] at m
        rcases List.mem_cons.1 m with rfl | m
        exacts [rfl, (Output.due_inner k c).tmem _ m]
      rcases kinds lt with a | a | a | a
      · rw [i2 w a, ite_eq_left (by omega)] at m
        simp at m
        rcases m with rfl | rfl | m | rfl
        exacts [rfl, rfl, i1.tmem _ m, rfl]
      · rw [j2 w a.1 a.2, ite_eq_left a.2, ite_eq_right ne, ite_eq_right ne] at m
        simp at m
        rcases m with rfl | rfl | m | rfl | rfl | rfl
        exacts [rfl, rfl, j1.tmem _ m, rfl, rfl, rfl]
      · obtain ⟨K, k1, k2⟩ := h3 w a
        rw [k2, ite_eq_right (by omega)] at m
        simp at m
        rcases m with rfl | rfl | m
        exacts [rfl, rfl, k1.tmem _ m]
      · rw [ite_eq_right (by omega)] at m
        rcases List.mem_cons.1 m with rfl | m
        exacts [rfl, (h4 w a).tmem _ m]
  · refine ⟨rise w, _, ahead_eq .., rise_meet, fun m => ?_⟩
    obtain ⟨a, b, e⟩ := bar_counts k c
    have := e w hw .start
    rw [ahead_eq, List.count_append, List.count_cons_self] at this
    have := List.count_pos_iff.2 m
    simp only at *; omega
  · obtain ⟨⟨I, i1, i2⟩, ⟨J, l, j1, ⟨x, y, rfl⟩, j2⟩, h3, h4⟩ := due_forms k c
    have go {G B : List Beat} (e : ahead (dueOf k) c w = rise w ++ .bar .start :: (G ++ .bar .alloc :: B)) (h : ∀ b ∈ G, b.key = false) :
        ∃ pre rest, ahead (dueOf k) c w = pre ++ .bar .alloc :: rest ∧ (∀ b ∈ pre, b.key = false ∨ b = .bar .start) ∧ .bar .alloc ∉ rest := by
      refine ⟨rise w ++ .bar .start :: G, B, by rw [e]; simp, fun b m => ?_, fun m => ?_⟩
      · rcases List.mem_append.1 m with m | m
        · rw [rise_meet b m]; exact .inl rfl
        rcases List.mem_cons.1 m with rfl | m
        exacts [.inr rfl, .inl (h b m)]
      · obtain ⟨a, b, e'⟩ := bar_counts k c
        have := e' w hw .alloc
        rw [e, List.count_append, List.count_cons, List.count_append, List.count_cons_self] at this
        have := List.count_pos_iff.2 m
        simp only at *; split_ifs at * <;> omega
    rcases kinds hw with a | a | a | a
    · exact go (G := [.regs 365]) (by rw [ahead_eq, i2 w a, ite_eq_left (by omega)]; rfl) (by simp [Beat.key])
    · exact go (G := .regs 2141 :: if w = 4 then [.take] else []) (B := J ++ .bar .finish :: ((if w = 4 then [.give, .free] else []) ++ [.op x, .op y])) (by rw [ahead_eq, j2 w a.1 a.2, ite_eq_left a.2]; rfl) (by simp [Beat.key])
    · obtain ⟨K, k1, k2⟩ := h3 w a
      exact go (G := [.regs 359]) (B := K) (by rw [ahead_eq, k2, ite_eq_right (by omega)]) (by simp [Beat.key])
    · simp only [Bar.seat] at h; split_ifs at h <;> first | omega | simp at h
  · obtain ⟨⟨I, i1, i2⟩, ⟨J, l, j1, ⟨x, y, rfl⟩, j2⟩, h3, h4⟩ := due_forms k c
    unfold squad at e
    rcases kinds hw with a | a | a | a
    · have a' : w' < 4 := by split_ifs at e <;> omega
      rw [ahead_eq, ahead_eq, i2 w a, i2 w' a', List.filter_append, List.filter_append, rise_key, rise_key, ite_eq_left (by omega), ite_eq_left (by omega)]
    · have a' : 4 ≤ w' ∧ w' < 8 := by split_ifs at e <;> omega
      rw [ahead_eq, ahead_eq, j2 w a.1 a.2, j2 w' a'.1 a'.2, List.filter_append, List.filter_append, rise_key, rise_key, ite_eq_left a.2, ite_eq_left a'.2]
      split <;> split <;> simp [List.filter_cons, Beat.key]
    all_goals
      obtain rfl : w = w' := by split_ifs at e <;> omega
      rfl

/-- A list of lines that are waits and arrivals in turn has as many waits as the beats have. -/
theorem ops_loop {α : Type} {f : α → List Beat} {g : α → List (Nat × Tick)} {l : List α} (h : ∀ a ∈ l, Stall.ops (f a) = Stall.waiting (g a)) : Stall.ops (l.flatMap f) = Stall.waiting (l.flatMap g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, Stall.ops, Stall.waiting, List.filterMap_append, List.filter_append, List.length_append, List.length_append]
    exact congrArg₂ _ (h a (.head _)) (ih fun b hb => h b (.tail _ hb))

theorem ops_append {xs ys : List Beat} : Stall.ops (xs ++ ys) = Stall.ops xs + Stall.ops ys := by simp [Stall.ops]
theorem waiting_append {xs ys : List (Nat × Tick)} : Stall.waiting (xs ++ ys) = Stall.waiting xs + Stall.waiting ys := by simp [Stall.waiting]

set_option maxRecDepth 100000 in
theorem pair_ops {i n : Nat} : Stall.ops ((Inverse.pair 0 i n).flatMap Code.beats) = 12 := by
  have e {p} : (Inverse.powers p n).flatMap Code.beats = [] := List.flatMap_eq_nil_iff.2 (Inverse.powers_all (fun _ => rfl) fun _ _ _ _ => rfl)
  simp only [Inverse.pair, Inverse.part1, Inverse.part2, List.flatMap_append, e]
  simp only [Inverse.gates, Inverse.betas, Inverse.scaled, Inverse.diagonal, Inverse.joined, Inverse.kept, Inverse.weighed, List.flatMap_cons, List.flatMap_nil, Code.beats, Op.meets, Inverse.hold, Inverse.tell, ite_true, ite_false, Nat.one_ne_zero, List.nil_append]
  rfl

set_option maxRecDepth 100000 in
theorem chunk_ops {i n : Nat} : Stall.ops ((State.chunk 0 i n).flatMap Code.beats) = 8 := by
  have r {p} : (State.returned p i n).flatMap Code.beats = [] := by unfold State.returned; split <;> rfl
  simp only [State.chunk, List.flatMap_append, r]
  simp only [State.enter, State.rounded, State.decays, State.values, State.residual, State.corrected, State.room, State.stored, List.flatMap_cons, List.flatMap_nil, Code.beats, Op.meets, Inverse.hold, Inverse.tell,
    ite_true, ite_false, Nat.one_ne_zero, List.nil_append]
  rfl

theorem ahead_ops {bs : Nat → Nat → List Beat} (c w : Nat) : Stall.ops (ahead bs c w) = Stall.ops (bs c w) := by
  have : Stall.ops (rise w) = 0 := by rw [← Stall.ops_key, rise_key]; rfl
  rw [ahead_eq, ops_append, this, Nat.zero_add]
  split <;> rfl

theorem inverse_total {l : Nat} {e : Bool} (hw : w < 4) : Stall.ops (ahead (dueOf k) c w) = Stall.waiting (script k c w l e) := by
  rw [ahead_ops, show dueOf k c w = Inverse.due k c by simp [dueOf, role, hw], Inverse.due]
  change Stall.ops (_ ++ _ ++ _) = _
  rw [ops_append, ops_append, script, waiting_append]
  congr 1
  · rw [show Stall.ops ((Inverse.setup1 ++ Inverse.setup2 ++ Inverse.setup3).flatMap Code.beats) = 0 from rfl, Nat.zero_add]
    refine ops_loop fun i _ => ?_
    simp only [body, hw, ite_true, List.map_flatMap]
    exact ops_loop fun a _ => pair_ops
  · simp only [Protocol.drain, hw, ite_true]; rfl

/-- One task of warps 4 to 7, without the note at its end. -/
def turn (k : KLaunch) (c i : Nat) : List Beat :=
  .op (Channel.take .state true i (prior k c i) 0) :: ((State.fill 0 ++ State.fill 1 ++ State.fill 2).flatMap Code.beats ++ [.meet, .meet, .bar .state] ++
    ((List.range (chunks k c i)).flatMap (fun a => (State.chunk 0 i (prior k c i + a)).flatMap Code.beats) ++
      .op (Channel.take .state false i (prior k c i + chunks k c i) 0) :: (State.empty 0 ++ State.empty 1 ++ State.empty 2 ++ State.empty 3).flatMap Code.beats ++ [.meet]))

theorem state_due (k : KLaunch) (c w : Nat) : ∃ x y, State.due k c w = .regs 2141 :: ((if w = 4 then [.take] else []) ++ .bar .alloc ::
    ((List.range (tasks k c)).flatMap (fun i => turn k c i ++ [.back (prior k c i + chunks k c i + i)]) ++ .bar .finish :: ((if w = 4 then [.give, .free] else []) ++ [.op x, .op y]))) := by
  refine ⟨.wait (Channel.word .output true (prior k c (tasks k c))) (prior k c (tasks k c) / 2),
    .wait (Channel.word .output true (prior k c (tasks k c) + 1)) ((prior k c (tasks k c) + 1) / 2), ?_⟩
  unfold State.due State.later turn
  simp only [List.cons_append, List.append_assoc, List.nil_append]

theorem state_total {l : Nat} {e : Bool} (hw : 4 ≤ w ∧ w < 8) : Stall.ops (ahead (dueOf k) c w) = Stall.waiting (script k c w l e) := by
  obtain ⟨x, y, h⟩ := state_due k c w
  rw [ahead_ops, show dueOf k c w = State.due k c w by simp [dueOf, role, hw.2, show ¬w < 4 by omega], h, script, waiting_append]
  have cons {b : Beat} {l : List Beat} : Stall.ops (b :: l) = b.ask.toList.length + Stall.ops l := by cases h : b.ask <;> simp [Stall.ops, h, Nat.add_comm]
  rw [cons, ops_append, cons, ops_append, cons, ops_append, show Stall.ops (if w = 4 then [Beat.take] else []) = 0 by split <;> rfl,
    show Stall.ops (if w = 4 then [Beat.give, .free] else []) = 0 by split <;> rfl]
  have e1 : Stall.ops ((List.range (tasks k c)).flatMap fun i => turn k c i ++ [.back (prior k c i + chunks k c i + i)]) =
      Stall.waiting ((List.range (tasks k c)).flatMap fun i => (body w l e (chunks k c i)).map (Prod.mk i)) := by
    refine ops_loop fun i _ => ?_
    simp only [body, hw.2, show ¬w < 4 by omega, ite_true, ite_false, List.map_append, List.map_flatMap, turn]
    have e2 : Stall.ops ((List.range (chunks k c i)).flatMap fun a => (State.chunk 0 i (prior k c i + a)).flatMap Code.beats) =
        Stall.waiting ((List.range (chunks k c i)).flatMap fun a => (Protocol.state (32 * w + l - 128) a).map (Prod.mk i)) := by
      refine ops_loop fun a _ => chunk_ops.trans ?_
      unfold Protocol.state; split <;> rfl
    have e3 : Stall.waiting ((init (32 * w + l - 128)).map (Prod.mk i)) = 1 := by unfold init; split <;> rfl
    rw [ops_append, cons, ops_append, ops_append, ops_append, ops_append, cons, e2, waiting_append, waiting_append, e3]
    simp only [show ∀ x y, Stall.waiting ((finish x y).map (Prod.mk i)) = 1 from fun _ _ => rfl]
    change 1 + (0 + (_ + (1 + 0))) + 0 = _
    omega
  rw [e1, show Stall.waiting ((Protocol.drain w).map (Prod.mk (tasks k c))) = 2 by simp only [Protocol.drain, hw.2, show ¬w < 4 by omega, ite_true, ite_false]; rfl]
  change 0 + (0 + (0 + (_ + (0 + (0 + 2))))) = _
  omega

/-- Where a list ends in an arrival between waits, that arrival alone has all but two waits before it. -/
theorem last_post {xs Y : List (Nat × Tick)} {a p x y q : Nat × Tick} {n : Nat} (e : xs = Y ++ [a, p, x, y]) (ha : a.2.seat = none) (hx : x.2.seat = none) (hy : y.2.seat = none)
    (hn : xs[n]? = some q) (hq : q.2.seat ≠ none) (le : Stall.waiting xs ≤ Stall.waiting (xs.take n) + 2) : n = Y.length + 1 := by
  subst e
  rcases Nat.lt_or_ge Y.length n with lt | ge
  · rw [List.getElem?_append_right (by omega)] at hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
    rw [show Y.length + m + 1 - Y.length = m + 1 by omega] at hn
    match m, hn with
    | 0, _ => rfl
    | 1, hn => cases hn; exact absurd hx hq
    | 2, hn => cases hn; exact absurd hy hq
  · have := Stall.waiting_mono (xs := Y ++ [a, p, x, y]) ge
    rw [List.take_left] at this
    rw [waiting_append] at le
    have : 3 ≤ Stall.waiting [a, p, x, y] := by simp only [Stall.waiting, List.filter_cons, ha, hx, hy, Option.isNone_none, ite_true]; split <;> simp
    omega

theorem due_closes (k : KLaunch) : Stall.Closes k (ahead (dueOf k)) := by
  refine ⟨fun {c w l e} hw => ?_, fun {c w l e} hw => ?_⟩
  · rcases Nat.lt_or_ge w 4 with a | a
    exacts [inverse_total a, state_total ⟨a, hw⟩]
  refine ⟨by obtain ⟨a, b, e⟩ := bar_counts k c; rw [e w (by omega) .finish]; exact ite_eq_left hw, ?_⟩
  rcases Nat.lt_or_ge w 4 with a | a
  · obtain ⟨⟨I, i1, i2⟩, -⟩ := due_forms k c
    refine ⟨rise w ++ .bar .start :: .regs 365 :: .bar .alloc :: I, [], by rw [ahead_eq, i2 w a, ite_eq_left hw]; simp, by simp, .inl fun {n q} hn hq => ?_⟩
    obtain ⟨Y, z, e', hz⟩ : ∃ Y z, script k c w l e = Y ++ [z] ∧ z.2.seat = none := by
      refine ⟨((List.range (tasks k c)).flatMap fun i => (body w l e (chunks k c i)).map (Prod.mk i)) ++ ((Protocol.drain w).map (Prod.mk (tasks k c))).dropLast, (tasks k c, wait 4 1 .weights true), ?_, rfl⟩
      rw [script, List.append_assoc]; congr 1
      simp only [Protocol.drain, a, ite_true]; rfl
    rw [e'] at hn ⊢
    have : n < Y.length := by
      rcases Nat.lt_or_ge n Y.length with lt | ge
      · exact lt
      rw [List.getElem?_append_right ge] at hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ge
      rw [Nat.add_sub_cancel_left] at hn
      match m, hn with | 0, hn => cases hn; exact absurd hz hq
    have := Stall.waiting_mono (xs := Y ++ [z]) this.le
    rw [List.take_left] at this
    rw [waiting_append, show Stall.waiting [z] = 1 by simp [Stall.waiting, hz]]
    exact Nat.lt_succ_of_le this
  · obtain ⟨x, y, h⟩ := state_due k c w
    have hT : tasks k c = (tasks k c - 1) + 1 := by have : 0 < tasks k c := Nat.succ_pos _; omega
    generalize tasks k c - 1 = T at hT
    refine ⟨rise w ++ .bar .start :: .regs 2141 :: ((if w = 4 then [.take] else []) ++ .bar .alloc :: ((List.range T).flatMap (fun i => turn k c i ++ [.back (prior k c i + chunks k c i + i)]) ++ turn k c T)) ++
      [.back (prior k c T + chunks k c T + T)], (if w = 4 then [.give, .free] else []) ++ [.op x, .op y], ?_, ?_, .inr ⟨⟨_, _, rfl⟩, ?_⟩⟩
    · rw [ahead_eq, show dueOf k c w = State.due k c w by simp [dueOf, role, hw, show ¬w < 4 by omega], h, hT, List.range_succ, List.flatMap_append, ite_eq_left hw]
      simp
    · intro b m kb
      split at m <;> simp at m <;> rcases m with rfl | rfl | rfl | rfl <;> first | exact ⟨_, rfl⟩ | cases kb
    · rw [show Stall.ops ((if w = 4 then [.give, .free] else []) ++ [.op x, .op y]) = 2 by split <;> rfl]
      obtain ⟨Y, a', p, x', y', e', ha, hx, hy⟩ : ∃ Y a p x y, script k c w l e = Y ++ [a, p, x, y] ∧ a.2.seat = none ∧ x.2.seat = none ∧ y.2.seat = none := by
        refine ⟨((List.range T).flatMap fun i => (body w l e (chunks k c i)).map (Prod.mk i)) ++ (init (32 * w + l - 128) ++ (List.range (chunks k c T)).flatMap (Protocol.state (32 * w + l - 128))).map (Prod.mk T),
          (T, wait (pair (chunks k c T)) (chunks k c T) .state false), (T, post (pair (chunks k c T)+1) (chunks k c T) .state true (32 * w + l - 128)), (T + 1, wait 0 0 .output true), (T + 1, wait 1 1 .output true), ?_, rfl, rfl, rfl⟩
        rw [script, hT, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        simp only [body, Protocol.drain, hw, show ¬w < 4 by omega, ite_true, ite_false, List.append_assoc, List.map_append]
        rfl
      intro n n' q q' hn hn' hq hq' le le'
      exact (last_post e' ha hx hy hn hq le).trans (last_post e' ha hx hy hn' hq' le').symm

/-- No execution of the program stalls. -/
theorem no_hang (h : Setup k d) (hc : ∀ H : History k d, (walks h).toPaths.Checked H) : ¬(k.prog d).Hangs := fun hangs =>
  (Stall.of_hangs h hangs).elim fun S => S.over hc (walks_kept h) (due_tuned k) (due_closes k)

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.no_hang

import Kernels.GatedDelta.JournalOfInverse
import Kernels.GatedDelta.StateFair

/-! # Warps 4 to 7 keep to what is due -/

namespace Lachesis.GatedDelta.State
open Front Flow
open Inverse (hold tell cell gate)
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {p i n s : Nat} {q : Tree} {bs : List Beat} {b f : Bool}

set_option maxRecDepth 100000

theorem chunk_beats : (chunk p i n).flatMap Code.beats = (chunk 0 i n).flatMap Code.beats := by
  have r {p} : (returned p i n).flatMap Code.beats = [] := by unfold returned; split <;> rfl
  simp only [chunk, List.flatMap_append, r]
  simp only [enter, rounded, decays, values, residual, corrected, room, stored, List.flatMap_cons, List.flatMap_nil, Code.beats, Op.meets, hold, tell,
    ite_true, ite_false, Nat.one_ne_zero, List.nil_append]

theorem chunk_inner : Beat.inners (some .state) ((chunk 0 i n).flatMap Code.beats) := by
  refine .all ?_
  have r {p} : (returned p i n).flatMap Code.beats = [] := by unfold returned; split <;> rfl
  simp only [chunk, List.flatMap_append, r]
  simp only [enter, rounded, decays, values, residual, corrected, room, stored, List.flatMap_cons, List.flatMap_nil, Code.beats, Op.meets, hold, tell,
    ite_true, ite_false, Nat.one_ne_zero, List.nil_append]
  rfl

theorem values_clear : ((List.range 128).all fun p => (List.range 3).all fun n => Code.clears (p%32) false (values p 0 n)) = true := by decide +kernel
theorem stored_clear : ((List.range 128).all fun p => (List.range 2).all fun n => Code.clears (p%32) false (stored p 0 n)) = true := by decide +kernel

theorem prod_high {j : Nat} : Nat.ble 1024 (prod n j) = true := by rw [Nat.ble_eq, prod]; omega

theorem chunk_clear (hp : p < 128) : Code.clears (p%32) false (chunk p i n) = true := by
  have v : Code.clears (p%32) false (values p i n) = true := by
    have := all_get (all_get values_clear hp) (Nat.mod_lt n (show 0 < 3 by decide))
    have e : value n = value (n%3) := by unfold value; omega
    unfold values at this ⊢
    rw [e]; exact this
  have s : Code.clears (p%32) false (stored p i n) = true := by
    have := all_get (all_get stored_clear hp) (Nat.mod_lt n (show 0 < 2 by decide))
    have e : output n = output (n%2) := by unfold output; omega
    unfold stored at this ⊢
    rw [e]; exact this
  unfold chunk
  generalize p%32 = l at v s
  refine Code.clears_append (Code.clears_append (Code.clears_append (Code.clears_joined (Code.clears_append (Code.clears_append (Code.clears_append (Code.clears_append
    ?_ ?_) ?_) v) ?_) ?_) ?_) ?_) s
  case refine_5 =>
    rw [List.foldl_append]
    rw [show ∀ b, List.foldl Code.met b (residual p i n) = true from fun b => by simp [residual, Code.met, Op.meets]]
    unfold returned
    split <;> simp [Code.clears, Code.clear, Code.met, Op.meets, tell, Channel.word]
  all_goals
    simp only [enter, rounded, decays, residual, corrected, room, Code.clears, Code.clear, Code.met, hold, tell, Inverse.gate_high, prod_high,
      Channel.word, Op.meets, ite_true, Bool.and_true, Bool.true_and]
    try decide +kernel

theorem filled_beats : (filled p i n).flatMap Code.beats = [.meet, .meet, .bar .state] := by unfold filled; split <;> rfl

theorem fill_clear {l j : Nat} (hj : j < 3) : Code.clears l b (fill j) = true := Code.clears_more (by
  simp only [fill, Code.clears, Code.clear, Bool.true_and]; interval_cases j <;> decide +kernel)
theorem empty_clear {l j : Nat} (hj : j < 4) : Code.clears l b (empty j) = true := Code.clears_more (by
  simp only [empty, Code.clears, Code.clear, Bool.true_and]; interval_cases j <;> decide +kernel)

/-- Two words of the thread's row. -/
theorem _root_.Lachesis.GatedDelta.Host.row {R : Type} {op : _root_.Lachesis.Op R .thread} (hw : 4 ≤ wp t ∧ wp t < 8) {i : Nat} (hi : i < tasks k t.1) {j a slot : Nat} (hj : j < 4) (ha : a < 4)
    (hs : slot = readSlot k (seqNo k t.1 i) ∧ readSlot k (seqNo k t.1 i) ≠ 0xffffffff ∨ op.writes = true ∧ slot = writeSlot k (seqNo k t.1 i)) :
    ∀ fp ∈ pairs k slot (headNo k t.1 i) (seat t) j a, Host t op fp := fun fp m => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
  rw [List.mem_range] at hy
  exact .state (q := 4*(4*j+a)+y) rfl hw hi (by omega) hs rfl

theorem Keeps.loadRow (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) (hi : i < tasks k t.1) (live : .bar .finish ∈ bs) {F : Nat → Nat} {K : (Nat → Nat) → Tree}
    (sub : ∀ F, (K F).Keeps t ⟨none, bs, false, f⟩) :
    (Tree.loadRow d t (readSlot k (seqNo k t.1 i)) (headNo k t.1 i) (fresh k (seqNo k t.1 i)) i n F K).Keeps t ⟨none, (fill 0 ++ fill 1 ++ fill 2).flatMap Code.beats ++ [.meet, .meet, .bar .state] ++ bs, b, f⟩ := by
  have get (j : Nat) (hj : j < 4) {b : Bool} {bs : List Beat} {F K} (sub : ∀ F, Tree.Keeps t ⟨none, bs, b, f⟩ (K F)) :
      (Tree.acts (env k d t) t (zeros j ++ if fresh k (seqNo k t.1 i) then [] else reads k (readSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) j) F K).Keeps t ⟨none, bs, b, f⟩ := by
    rw [Tree.acts_append]
    refine .quiet (Action.quiet_own fun _ _ _ r hr => by rw [hr.1]; simp) fun _ _ => ?_
    cases hf : fresh k (seqNo k t.1 i)
    · change Tree.Keeps t _ (Tree.acts (env k d t) t (reads k (readSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) j) _ K)
      refine .globals (fun c hc => ?_) sub
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
      exact ⟨_, _, _, _, .inl ⟨rfl, fun fp m _ => .row hw hi hj (List.mem_range.1 hy) (.inl ⟨rfl, by simpa [fresh] using hf⟩) fp m⟩⟩
    · exact sub _
  simp only [List.flatMap_append, List.append_assoc]
  rw [← filled_beats (p := seat t) (i := i) (n := n)]
  unfold Tree.loadRow
  refine get 0 (by decide) fun _ => .acts h hw.2 (as := fill 0) (fill_clear (by decide)) (.inr rfl) fun _ => get 1 (by decide) fun _ => .acts h hw.2 (as := fill 1) (fill_clear (by decide)) (.inr rfl) fun _ =>
    get 2 (by decide) fun _ => .acts h hw.2 (as := fill 2) (fill_clear (by decide)) (.inr rfl) fun _ => get 3 (by decide) fun _ => .acts h hw.2 ?_ (.inl live) sub
  unfold filled
  exact Code.clears_append (by simp only [Code.clears, Code.clear, Bool.true_and]; decide +kernel) (by split <;> simp [Code.clears, Code.clear, tell, Channel.word])

theorem Keeps.saveRow (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) (hi : i < tasks k t.1) (live : .bar .finish ∈ bs) {x : Nat} {F : Nat → Nat} {K : (Nat → Nat) → Tree}
    (sub : ∀ F, (K F).Keeps t ⟨none, bs, false, f⟩) :
    (Tree.saveRow d t (writeSlot k (seqNo k t.1 i)) (headNo k t.1 i) x i n F K).Keeps t ⟨none, (empty 0 ++ empty 1 ++ empty 2 ++ empty 3).flatMap Code.beats ++ .meet :: .back (n+i) :: bs, b, f⟩ := by
  have wr (j : Nat) (hj : j < 4) {bs : List Beat} {F K} (sub : ∀ F, Tree.Keeps t ⟨none, bs, false, f⟩ (K F)) :
      (Tree.acts (env k d t) t (writes k (writeSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) j) F K).Keeps t ⟨none, bs, false, f⟩ := by
    refine .globals (fun c hc => ?_) sub
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (show c ∈ writes k (writeSlot k (seqNo k t.1 i)) (headNo k t.1 i) (seat t) j from hc)
    exact ⟨_, _, _, _, .inr ⟨rfl, fun fp m _ => .row hw hi hj (List.mem_range.1 hy) (.inr ⟨rfl, rfl⟩) fp m⟩⟩
  simp only [List.flatMap_append, List.append_assoc]
  unfold Tree.saveRow
  refine .acts h hw.2 (as := empty 0) (empty_clear (by decide)) (.inr rfl) fun _ => wr 0 (by decide) fun _ => .acts h hw.2 (as := empty 1) (empty_clear (by decide)) (.inr rfl) fun _ => wr 1 (by decide) fun _ =>
    .acts h hw.2 (as := empty 2) (empty_clear (by decide)) (.inr rfl) fun _ => wr 2 (by decide) fun _ => .acts h hw.2 (as := empty 3) (empty_clear (by decide)) (.inr rfl) fun _ => wr 3 (by decide) fun _ => ?_
  exact .meet (by decide +kernel) (by simp [Mild]) fun _ _ => .fenced (.quiet (Action.quiet_own fun _ _ _ r hr => by rw [hr.1]; simp) fun _ _ =>
    .ask (.arrive ⟨rfl, rfl, fun ⟨_, e, _⟩ => by
        rw [show Protocol.signal (wp t) (Channel.word .state true n) (seat t) = none by unfold Protocol.signal; rw [ite_eq_right (by simp [Channel.word]; omega), ite_eq_right (by omega)]]; exact ⟨_, e⟩⟩
      (fun ac => by simp [Protocol.across, Channel.word] at ac; omega) (fun _ => live) (.inr ⟨by simp [Channel.word, Channel.depth, Nat.mod_one, Protocol.returned], by simp [Channel.turn]⟩)) fun _ _ _ =>
    .quiet (Action.quiet_own fun _ _ _ r hr => by rw [hr.1]; simp) fun _ _ => (sub _).more (by simp) id)

/-- What is due to warp `w`, one of these, from the barrier that waits for the Tensor Memory. -/
def later (k : KLaunch) (c w : Nat) : List Beat :=
  .bar .alloc :: (((List.range (tasks k c)).flatMap fun i =>
      let n := prior k c i
      let N := chunks k c i
      .op (Channel.take .state true i n 0) :: ((fill 0 ++ fill 1 ++ fill 2).flatMap Code.beats ++ [.meet, .meet, .bar .state] ++
        ((List.range N).flatMap (fun a => (chunk 0 i (n+a)).flatMap Code.beats) ++
          .op (Channel.take .state false i (n+N) 0) :: (empty 0 ++ empty 1 ++ empty 2 ++ empty 3).flatMap Code.beats ++ [.meet, .back (n+N+i)]))) ++
    .bar .finish :: ((if w = 4 then [.give, .free] else []) ++
      [.op (.wait (Channel.word .output true (prior k c (tasks k c))) (prior k c (tasks k c) / 2)),
        .op (.wait (Channel.word .output true (prior k c (tasks k c) + 1)) ((prior k c (tasks k c) + 1) / 2))]))

def due (k : KLaunch) (c w : Nat) : List Beat := .regs 2141 :: ((if w = 4 then [.take] else []) ++ later k c w)

/-- The loop, and what warp 4 does beside the others: it takes the Tensor Memory first and frees it last. -/
theorem due_inner (k : KLaunch) (c : Nat) : ∃ bs l, Beat.inners (some .state) bs ∧ (∃ x y, l = [.op x, .op y]) ∧ ∀ w,
    due k c w = .regs 2141 :: ((if w = 4 then [.take] else []) ++ .bar .alloc :: (bs ++ .bar .finish :: ((if w = 4 then [.give, .free] else []) ++ l))) := by
  refine ⟨_, _, ?_, ⟨_, _, rfl⟩, fun w => rfl⟩
  exact .loop fun _ _ => .cons rfl (((Beat.inners.all rfl).append (.all rfl)).append (((Beat.inners.loop fun _ _ => chunk_inner).append (.cons rfl (.all rfl))).append (.all rfl)))


theorem keeps (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) : (tree d t).Keeps t ⟨none, due k t.1 (wp t), false, false⟩ := by
  obtain ⟨hp, -, hl, -⟩ := seat_warp hw
  unfold tree setup due
  refine .regs (by decide +kernel) ?_
  suffices all : ∀ b, Tree.Keeps t ⟨none, later k t.1 (wp t), b, false⟩ (Tree.tiles k <| Tree.bar t 2147 .alloc <| Tree.handleRead t.1 <| Tree.parameter k 21 0 4 1 <|
      Tree.acts (env k d t) t setup1 (fileOf (seen (seat t) ++ (2318,(k.arg 21).field 0 4) :: aside t)) fun _ =>
      Tree.acts (env k d t) t setup2 (fileOf (placed (seat t) ++ (2354,factor k) :: aside t)) fun _ => (List.range (tasks k t.1)).foldr (body d t) (finish t)) by
    show Tree.Keeps t _ (if wp t = 4 then _ else _)
    split
    · exact .grants (by decide +kernel) (all _)
    · exact all _
  intro b
  unfold later
  refine .parameter (.bar (by decide) (by decide +kernel) (.handle (.inl (by omega)) ?_ (.parameter (.acts h hw.2 (as := setup1) rfl (.inr rfl) fun _ => .acts h hw.2 (as := setup2) rfl (.inr rfl) fun _ => ?_))))
  · obtain ⟨bs, l, h1, ⟨x, y, rfl⟩, h2⟩ := due_inner k t.1
    have h2 := h2 (wp t)
    unfold due later at h2
    rw [(List.cons.inj (List.append_cancel_left (List.cons.inj h2).2)).2]
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨fun hy => (nomatch h1 _ hy), by simp, by split <;> simp, by simp, by simp, by simp⟩
  refine .loop (fun i hi q bs in1 sub => .bounds (h.seq_lt t.1.isLt hi) (.global .rd (by decide) (by omega) (by have := h.seq_lt t.1.isLt hi; simp only [Arr.size]; omega) ?_)) ?_
  · simp only [List.cons_append, List.append_assoc]
    refine .waits (.fenced (Keeps.loadRow h hw hi ?_ fun _ => .loop (fun a _ q bs in2 sub => ?_) (.global .wr (by decide) (by omega) (by have := h.seq_lt t.1.isLt hi; simp only [Arr.size]; omega) (.waits (.fenced (Keeps.saveRow h hw hi (in1 _ (.head _)) fun _ => sub))))))
    · exact List.mem_append_right _ (.tail _ (List.mem_append_right _ (.tail _ (.tail _ (in1 _ (.head _))))))
    rw [← chunk_beats (p := seat t)]
    exact .acts h hw.2 (by rw [hl]; exact chunk_clear hp) (.inl (in2 _ (.tail _ (List.mem_append_right _ (.tail _ (.tail _ (in1 _ (.head _)))))))) fun _ => sub
  · unfold finish
    refine .bar (by decide) (by decide +kernel) ?_
    split
    · exact .returns (by decide +kernel) (.deallocs (by decide +kernel) (.waits (.waits (.quit rfl))))
    · exact .waits (.waits (.quit rfl))

end Lachesis.GatedDelta.State
#print axioms Lachesis.GatedDelta.State.keeps

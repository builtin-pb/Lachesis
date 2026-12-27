import Kernels.GatedDelta.StatePath
import Kernels.GatedDelta.BlockFair
import Kernels.GatedDelta.InverseFair

/-! # Warps 4 to 7: a path of the protocol whose checks hold -/

namespace Lachesis.GatedDelta.State
open Front Flow
open Inverse (hold tell cell)
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {p i n s m : Nat} {q : Tree}

/-! ## The marks -/

set_option maxRecDepth 100000 in
theorem chunk_tick (b a : Nat) : (chunk p i (b+a)).flatMap Code.tick = (Protocol.state p a).map fun t => t.op i b := by
  simp only [chunk, List.flatMap_append]
  have r : (returned p i (b+a)).flatMap Code.tick = if p%32 = 0 then [Channel.give .value true i (b+a) 0 (p/32)] else [] := by
    unfold returned; split <;> rfl
  rw [r]
  unfold Protocol.state
  by_cases e : p%32 = 0 <;> simp only [e, ↓reduceIte] <;> rfl

theorem zeros_tick (j : Nat) : (zeros j).flatMap Code.tick = [] := rfl
theorem get_tick {slot h j : Nat} {f : Bool} : (zeros j ++ if f then [] else reads k slot h p j).flatMap Code.tick = [] := by
  cases f <;> rfl

theorem Projects.loadRow {slot hd : Nat} {fr : Bool} {F : Nat → Nat} {K : (Nat → Nat) → Tree} {ops : List MbOp} (sub : ∀ F, Tree.Projects (K F) ops) :
    Tree.Projects (Tree.loadRow d t slot hd fr i n F K) ((if seat t = 0 then [Channel.give .state false i n 0 0] else []) ++ ops) := by
  have get (j : Nat) {F K ops} (sub : ∀ F, Tree.Projects (K F) ops) :
      Tree.Projects (Tree.acts (env k d t) t (zeros j ++ if fr then [] else reads k slot hd (seat t) j) F K) ops := by
    have := Tree.Projects.acts (e := env k d t) (t := t) (as := zeros j ++ if fr then [] else reads k slot hd (seat t) j) (F := F) sub
    rwa [get_tick] at this
  have fil (j : Nat) {F K ops} (sub : ∀ F, Tree.Projects (K F) ops) : Tree.Projects (Tree.acts (env k d t) t (fill j) F K) ops :=
    Tree.Projects.acts (e := env k d t) (t := t) (as := fill j) (F := F) sub
  unfold Tree.loadRow
  refine get 0 fun _ => fil 0 fun _ => get 1 fun _ => fil 1 fun _ => get 2 fun _ => fil 2 fun _ => get 3 fun _ => ?_
  have e : (filled (seat t) i n).flatMap Code.tick = if seat t = 0 then [Channel.give .state false i n 0 0] else [] := by
    unfold filled; split <;> rfl
  rw [← e]
  exact .acts sub

theorem Projects.saveRow {slot hd x : Nat} {F : Nat → Nat} {K : (Nat → Nat) → Tree} {ops : List MbOp} (sub : ∀ F, Tree.Projects (K F) ops) :
    Tree.Projects (Tree.saveRow d t slot hd x i n F K) (Channel.give .state true i n 0 (seat t) :: ops) := by
  have em (j : Nat) {F K ops} (sub : ∀ F, Tree.Projects (K F) ops) : Tree.Projects (Tree.acts (env k d t) t (empty j) F K) ops :=
    Tree.Projects.acts (e := env k d t) (t := t) (as := empty j) (F := F) sub
  have wr (j : Nat) {F K ops} (sub : ∀ F, Tree.Projects (K F) ops) : Tree.Projects (Tree.acts (env k d t) t (writes k slot hd (seat t) j) F K) ops :=
    Tree.Projects.acts (e := env k d t) (t := t) (as := writes k slot hd (seat t) j) (F := F) sub
  unfold Tree.saveRow
  exact em 0 fun _ => wr 0 fun _ => em 1 fun _ => wr 1 fun _ => em 2 fun _ => wr 2 fun _ => em 3 fun _ => wr 3 fun _ => .acts (as := emptied (seat t) i n) sub

set_option maxRecDepth 100000 in
theorem project (hw : 4 ≤ wp t ∧ wp t < 8) :
    Tree.Projects (tree d t) (Protocol.trace k t.1 (wp t) (ln t) (decide (elected t))) := by
  have hp : 32 * wp t + ln t - 128 = seat t := by unfold seat wp ln; omega
  have n4 : ¬ wp t < 4 := by omega
  have rest {q : Tree} {ops : List MbOp} (sub : Tree.Projects q ops) : Tree.Projects (Tree.tiles k <| Tree.bar t 2147 .alloc <| Tree.handleRead t.1 <| Tree.parameter k 21 0 4 1 <|
      Tree.acts (env k d t) t setup1 (fileOf (seen (seat t) ++ (2318,(k.arg 21).field 0 4) :: aside t)) fun _ =>
      Tree.acts (env k d t) t setup2 (fileOf (placed (seat t) ++ (2354,factor k) :: aside t)) fun _ => q) ops :=
    .silent rfl (.silent rfl (.silent rfl (.silent rfl (Tree.Projects.acts (as := setup1) fun _ => Tree.Projects.acts (as := setup2) fun _ => sub))))
  unfold tree setup Protocol.trace
  refine .silent rfl ?_
  suffices all : Tree.Projects ((List.range (tasks k t.1)).foldr (body d t) (finish t)) _ by
    split
    · exact .silent rfl (rest all)
    · exact rest all
  refine Tree.Projects.loop (fun i q ops sub => ?_) ?_
  · rw [Protocol.body, ite_eq_right n4, ite_eq_left hw.2, hp]
    simp only [List.map_append, List.map_flatMap, List.append_assoc]
    unfold body
    refine .bounds (.silent rfl ?_)
    have e0 : (Protocol.init (seat t)).map (fun a => a.op i (prior k t.1 i)) = Channel.take .state true i (prior k t.1 i) 0 :: if seat t = 0 then [Channel.give .state false i (prior k t.1 i) 0 0] else [] := by
      unfold Protocol.init; split <;> rfl
    rw [e0, List.cons_append]
    refine Tree.Projects.ask fun _ _ _ => .silent rfl (Projects.loadRow fun _ => ?_)
    refine Tree.Projects.loop (fun a q ops sub => ?_) ?_
    · rw [← chunk_tick]; exact .acts fun _ => sub
    · exact .silent rfl (.ask fun _ _ _ => .silent rfl (Projects.saveRow fun _ => sub))
  · rw [Protocol.drain, ite_eq_right n4, ite_eq_left hw.2]
    unfold finish
    have two : Tree.Projects (Loader.returned t.1 .output (prior k t.1 (tasks k t.1)) <| Loader.returned t.1 .output (prior k t.1 (tasks k t.1)+1) Tree.quit)
        ((Protocol.sweep 0 .output).map fun a => a.op (tasks k t.1) (prior k t.1 (tasks k t.1))) :=
      .ask fun _ _ _ => .ask fun _ _ _ => .silent rfl .done
    refine .silent rfl ?_
    split
    · exact .silent rfl (.silent rfl two)
    · exact two

/-! ## The checks -/

set_option maxRecDepth 100000

theorem values_sane : ((List.range 128).all fun p => (List.range 3).all fun n => (values p 0 n).all (Code.sane (p%32))) = true := by decide +kernel
theorem stored_sane : ((List.range 128).all fun p => (List.range 2).all fun n => (stored p 0 n).all (Code.sane (p%32))) = true := by decide +kernel

theorem chunk_sane (hp : p < 128) : (chunk p i n).all (Code.sane (p%32)) = true := by
  have v : (values p i n).all (Code.sane (p%32)) = true := by
    have := all_get (all_get values_sane hp) (Nat.mod_lt n (show 0 < 3 by decide))
    have e : value n = value (n%3) := by unfold value; omega
    unfold values at this ⊢
    rw [e]; exact this
  have s : (stored p i n).all (Code.sane (p%32)) = true := by
    have := all_get (all_get stored_sane hp) (Nat.mod_lt n (show 0 < 2 by decide))
    have e : output n = output (n%2) := by unfold output; omega
    unfold stored at this ⊢
    rw [e]; exact this
  have r : (returned p i n).all (Code.sane (p%32)) = true := by unfold returned; split <;> rfl
  simp only [chunk, List.all_append, v, s, r, Bool.and_true, Bool.true_and]
  generalize p%32 = l
  have a : (enter p i n).all (Code.sane l) = true := rfl
  have b : (rounded p i n).all (Code.sane l) = true := by
    simp only [rounded, List.all_cons, List.all_nil, Code.sane, hold, tell, Bool.and_true, Bool.true_and]; decide +kernel
  have c : (decays p i n).all (Code.sane l) = true := rfl
  have e : (residual p i n).all (Code.sane l) = true := by
    simp only [residual, List.all_cons, List.all_nil, Code.sane, hold, tell, Bool.and_true, Bool.true_and]; decide +kernel
  have f : (corrected p i n).all (Code.sane l) = true := by
    simp only [corrected, List.all_cons, List.all_nil, Code.sane, hold, tell, Bool.and_true, Bool.true_and]; decide +kernel
  have g : (room p i n).all (Code.sane l) = true := rfl
  rw [a, b, c, e, f, g]; rfl

variable {a : Nat}

/-- A store of the row touches no map. -/
theorem fair_writes (h : Setup k d) {slot hd j : Nat} (hs : slot < slots k) (hh : hd < 32) (hj : j < 4) (hp : p < 128) {F : Nat → Nat} {K : (Nat → Nat) → Tree}
    (sub : ∀ F, (K F).Fair t a) : (Tree.acts (env k d t) t (writes k slot hd p j) F K).Fair t a := by
  unfold writes
  have go : ∀ l : List Nat, (∀ i ∈ l, i < 4) → (Tree.acts (env k d t) t (l.map fun i => .op (3779+22*j+i) (.gst 8 (pairs k slot hd p j i)
      [paired j+15-4*i, paired j+14-4*i, paired j+13-4*i, paired j+12-4*i])) F K).Fair t a := by
    intro l
    induction l with
    | nil => intro _; exact sub F
    | cons i l ih =>
      intro hl
      refine .record (fun u => ⟨by simp [StepOut.fails], ?_⟩) (ih fun x hx => hl x (.tail _ hx))
      intro e he _ j' hj' y hy hg
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_map] at he
      obtain ⟨⟨ls, v⟩, hm, e⟩ := he
      cases e
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.of_mem_zip hm).1
      have hz := List.mem_range.1 hz
      have hi := hl i (.head _)
      obtain ⟨w1, w2, -⟩ := h.work_bounds t.1.isLt hj'
      obtain ⟨b1, b2⟩ := Setup.state_bounds hs
      obtain ⟨c1, c2⟩ := pair_bounds (k := k) (slot := slot) (q := 4*(4*j+i)+z) hh hp (by omega)
      exact h.gl_apart (x := .pool) (y := .work) (by simp) (by simp) (b1.trans c1) (c2.trans b2) w1 w2 hy hg
  exact go _ fun i hi => List.mem_range.1 hi

theorem Fair.loadRow (h : Setup k d) {slot hd : Nat} {fr : Bool} {F : Nat → Nat} {K : (Nat → Nat) → Tree} (sub : ∀ F, (K F).Fair t a) :
    (Tree.loadRow d t slot hd fr i n F K).Fair t a := by
  have get (j : Nat) (hj : j < 4) {F K} (sub : ∀ F, Tree.Fair t a (K F)) :
      (Tree.acts (env k d t) t (zeros j ++ if fr then [] else reads k slot hd (seat t) j) F K).Fair t a :=
    .acts h (by cases fr <;> rfl) sub
  have fil (j : Nat) (hj : j < 3) {F K} (sub : ∀ F, Tree.Fair t a (K F)) : (Tree.acts (env k d t) t (fill j) F K).Fair t a :=
    .acts h (by simp only [fill, List.all_cons, List.all_nil, Code.sane, Bool.and_true, Bool.true_and]; interval_cases j <;> decide +kernel) sub
  unfold Tree.loadRow
  refine get 0 (by decide) fun _ => fil 0 (by decide) fun _ => get 1 (by decide) fun _ => fil 1 (by decide) fun _ => get 2 (by decide) fun _ => fil 2 (by decide) fun _ => get 3 (by decide) fun _ => .acts h ?_ sub
  unfold filled
  rw [List.all_append, Bool.and_eq_true]
  exact ⟨by simp only [List.all_cons, List.all_nil, Code.sane, Bool.and_true, Bool.true_and]; decide +kernel, by split <;> rfl⟩

theorem Fair.saveRow (h : Setup k d) {slot hd x : Nat} (hw : 4 ≤ wp t ∧ wp t < 8) (hs : slot < slots k) (hh : hd < 32) {F : Nat → Nat} {K : (Nat → Nat) → Tree} (sub : ∀ F, (K F).Fair t a) :
    (Tree.saveRow d t slot hd x i n F K).Fair t a := by
  obtain ⟨hp, -⟩ := seat_warp hw
  have em (j : Nat) (hj : j < 4) {F K} (sub : ∀ F, Tree.Fair t a (K F)) : (Tree.acts (env k d t) t (empty j) F K).Fair t a :=
    .acts h (by simp only [empty, List.all_cons, List.all_nil, Code.sane, Bool.and_true, Bool.true_and]; interval_cases j <;> decide +kernel) sub
  have wr (j : Nat) (hj : j < 4) {F K} (sub : ∀ F, Tree.Fair t a (K F)) : (Tree.acts (env k d t) t (writes k slot hd (seat t) j) F K).Fair t a := fair_writes h hs hh hj hp sub
  unfold Tree.saveRow
  exact em 0 (by decide) fun _ => wr 0 (by decide) fun _ => em 1 (by decide) fun _ => wr 1 (by decide) fun _ => em 2 (by decide) fun _ => wr 2 (by decide) fun _ => em 3 (by decide) fun _ => wr 3 (by decide) fun _ =>
    .acts h (by simp only [emptied, List.all_cons, List.all_nil, Code.sane, tell, Bool.and_true, Bool.true_and]; decide +kernel) sub

theorem given (h : Setup k d) {x : Arr} (hx : x = .rd ∨ x = .wr) (hs : s < B k) : Given k (x.addr k + 4*s) := by
  have size : x.size k = 4 * B k := by rcases hx with rfl | rfl <;> rw [Arr.size, Nat.mul_comm]
  exact ⟨x, by rcases hx with rfl | rfl <;> decide, by omega, by omega⟩

theorem fair (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) : (tree d t).Fair t 0 := by
  have hl : ln t = seat t % 32 := (seat_warp hw).2.2.1
  have rest {q : Tree} (sub : q.Fair t 0) : (Tree.tiles k <| Tree.bar t 2147 .alloc <| Tree.handleRead t.1 <| Tree.parameter k 21 0 4 1 <|
      Tree.acts (env k d t) t setup1 (fileOf (seen (seat t) ++ (2318,(k.arg 21).field 0 4) :: aside t)) fun _ =>
      Tree.acts (env k d t) t setup2 (fileOf (placed (seat t) ++ (2354,factor k) :: aside t)) fun _ => q).Fair t 0 :=
    .tiles (.bar rfl rfl (.handle (.arg rfl (by decide) (.acts h rfl fun _ => .acts h rfl fun _ => sub))))
  unfold tree setup
  refine .join rfl (fun _ _ => rfl) ?_
  suffices all : ((List.range (tasks k t.1)).foldr (body d t) (finish t)).Fair t 0 by
    show Tree.Fair t 0 (if wp t = 4 then _ else _)
    split
    · exact .grant rfl (rest all)
    · exact rest all
  refine Tree.Fair.loop (I := fun _ => 0) (fun i hi q sub => ?_) ?_
  · have hs := h.seq_lt t.1.isLt hi
    unfold body
    refine .bounds hs (.given (given h (.inl rfl) hs) rfl (.wait (.fence (Fair.loadRow h fun _ => ?_))))
    refine Tree.Fair.loop (I := fun _ => 0) (fun a _ q sub => .acts h (by rw [hl]; exact chunk_sane (seat_warp hw).1) fun _ => sub) ?_
    exact .given (given h (.inr rfl) hs) rfl (.wait (.fence (Fair.saveRow h hw (h.host.indices _ hs).1 (Nat.mod_lt _ (by decide)) fun _ => sub)))
  · have two {x y : Nat} : (Loader.returned t.1 .output x <| Loader.returned t.1 .output y Tree.quit).Fair t 0 := .wait (.wait .quit)
    unfold finish
    refine .bar rfl rfl ?_
    split
    · exact .same rfl rfl (fun _ _ => by split <;> rfl) (.same rfl rfl (fun _ _ => by split <;> rfl) two)
    · exact two

theorem role (h : Setup k d) (hw : 4 ≤ wp t ∧ wp t < 8) : Role.Path d t .state (tree d t) := ⟨path h hw, project hw⟩
end Lachesis.GatedDelta.State
#print axioms Lachesis.GatedDelta.State.role
#print axioms Lachesis.GatedDelta.State.fair

import Kernels.GatedDelta.InversePath
import Kernels.GatedDelta.ProductFair
import Kernels.GatedDelta.BlockFair

/-! # Warps 0 to 3: a path of the protocol whose checks hold -/

namespace Lachesis.GatedDelta.Inverse
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {p i n s m : Nat} {q : Tree}

theorem powers_tick : (powers p n).flatMap Code.tick = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro x hx
  rw [powers, List.mem_append] at hx
  rcases hx with hx | hx
  · split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rfl
    · cases hx
  · obtain ⟨a, -, hx⟩ := List.mem_flatMap.1 hx
    dsimp only at hx
    generalize (if 16 ≤ 1 + a/2 then 16 else 0) = e at hx
    split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    · rcases hx with rfl | rfl | rfl <;> rfl
    · subst hx; rfl

set_option maxRecDepth 100000 in
theorem pair_tick (b a : Nat) : (pair p i (b+2*a)).flatMap Code.tick = (Protocol.inverse p (2*a)).map fun t => t.op i b := by
  simp only [pair, part1, part2, List.flatMap_append, powers_tick, List.nil_append]
  simp only [gates, betas, scaled, diagonal, joined, kept, weighed, List.flatMap_cons, List.flatMap_nil, Code.tick, hold, tell,
    List.nil_append, List.cons_append, List.append_nil, Protocol.inverse, List.map_cons, List.map_nil, Protocol.Tick.op, Protocol.wait, Protocol.post,
    Channel.take, Channel.give, Nat.add_assoc]

theorem powers_sane {l : Nat} : (powers p n).all (Code.sane l) = true := by
  rw [List.all_eq_true]
  intro x hx
  rw [powers, List.mem_append] at hx
  rcases hx with hx | hx
  · split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rfl
    · cases hx
  · obtain ⟨a, -, hx⟩ := List.mem_flatMap.1 hx
    dsimp only at hx
    generalize (if 16 ≤ 1 + a/2 then 16 else 0) = e at hx
    split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    · rcases hx with rfl | rfl | rfl <;> rfl
    · subst hx; rfl

set_option maxRecDepth 100000 in
theorem joined_sane : ((List.range 128).all fun p => (List.range 3).all fun n => (joined p n).all (Code.sane (p%32))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pair_sane (hp : p < 128) : (pair p i n).all (Code.sane (p%32)) = true := by
  have j : (joined p n).all (Code.sane (p%32)) = true := by
    have v {u} : inv n u = inv (n%3) u := inv_mod (by omega)
    have := List.all_eq_true.1 (List.all_eq_true.1 joined_sane p (List.mem_range.2 hp)) (n%3) (List.mem_range.2 (Nat.mod_lt _ (by decide)))
    rw [show joined p n = joined p (n%3) by simp only [joined, v]]
    exact this
  simp only [pair, part1, part2, List.all_append, powers_sane, j, Bool.and_true, Bool.true_and]
  simp only [gates, betas, scaled, diagonal, kept, weighed, List.all_cons, List.all_nil, Code.sane, hold, tell, Bool.and_true, Bool.true_and]
  decide +kernel

theorem drain_tick (hw : m < 4) : (drain i n).flatMap Code.tick = (Protocol.drain m).map fun t => t.op i n := by
  rw [Protocol.drain, ite_eq_left hw]; rfl

theorem drain_sane {l : Nat} : (drain i n).all (Code.sane l) = true := by
  simp only [drain, hold, List.all_cons, List.all_nil, Code.sane, Bool.and_true, Bool.true_and]
  decide +kernel

theorem project (hw : wp t < 4) :
    Tree.Projects (tree d t) (Protocol.trace k t.1 (wp t) (ln t) (decide (elected t))) := by
  have hp : 32 * wp t + ln t = t.2 := by unfold wp ln; omega
  unfold tree setup finish Protocol.trace
  refine .silent rfl (.silent rfl (.silent rfl (.silent rfl ?_)))
  refine Tree.Projects.acts (as := setup1) fun _ => .silent rfl (Tree.Projects.acts (as := setup2) fun _ => Tree.Projects.acts (as := setup3) fun _ => .silent rfl ?_)
  refine Tree.Projects.loop (fun i q ops sub => .bounds ?_) ?_
  · rw [Protocol.body, ite_eq_left hw, List.map_flatMap, hp]
    refine Tree.Projects.loop (fun a q ops sub => ?_) sub
    rw [← pair_tick]
    exact .acts fun _ => sub
  · rw [← drain_tick hw, ← List.append_nil (List.flatMap _ _)]
    exact .acts fun _ => .silent rfl .done

theorem fair (h : Setup k d) (hw : wp t < 4) : (tree d t).Fair t 0 := by
  have hc := t.1.isLt
  unfold tree setup finish
  refine .tiles (.join rfl (fun _ _ => rfl) (.bar rfl rfl (.handle ?_)))
  refine .acts h rfl fun _ => .arg rfl (by decide) (.acts h rfl fun _ => .acts h rfl fun _ => .tiles ?_)
  refine Tree.Fair.loop (I := fun _ => 0) (fun i hi q sub => .bounds (h.seq_lt hc hi) ?_) (.acts h drain_sane fun _ => .quit)
  exact Tree.Fair.loop (I := fun _ => 0) (fun a _ q sub => .acts h (pair_sane (by unfold wp at hw; omega)) fun _ => sub) sub

theorem role (h : Setup k d) (hw : wp t < 4) : Role.Path d t .inverse (tree d t) := ⟨path h hw, project hw⟩

end Lachesis.GatedDelta.Inverse
#print axioms Lachesis.GatedDelta.Inverse.role
#print axioms Lachesis.GatedDelta.Inverse.fair

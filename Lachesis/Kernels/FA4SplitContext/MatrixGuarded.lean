import Kernels.FA4SplitContext.MatrixKey

/-! # Stability of key tests across actual control flow -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Prepare Combine.Control
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {pc : Nat}
  {ds : List Reg} {src : Src Reg} {op : Instr Reg}

noncomputable def depends (pc : Nat) :=
  (targets pc 5311 (lineAt pc).2).all (fun q =>
    (!compareAt (watch q) (lineAt pc) && !control pc (lineAt pc)) ||
    (wants pc).contains 3163)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 65536 in
theorem provision_keys : (List.range 5309).all depends = true := by decide +kernel

theorem Guarded.move (g : Guarded s) (k : Assigned (wants s.pc) s)
    (H : History c S p f a) (ht : t.1.val=1)
    (hi : s.pc < 5309) (step : Next (S.prog.env t) s r z) :
    Guarded z := by
  obtain ⟨_,_,edge,frame⟩ := decoded_step H ht step
  have h := List.all_eq_true.mp guards_ok _ (List.mem_range.mpr hi)
  have m := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 z.pc edge
  have use := List.all_eq_true.mp (List.all_eq_true.mp provision_keys _ (List.mem_range.mpr hi)) z.pc edge
  have need : compareAt (Tensor.watch z.pc) (lineAt s.pc) ∨ control s.pc (lineAt s.pc) →
      ∃ n, s.regs 3163 = some n := by
    intro ok
    rcases Bool.or_eq_true_iff.mp use with no|yes
    · rcases ok with yes|yes <;> simp [yes] at no
    exact k 3163 (List.contains_iff_mem.mp yes)
  have neg (x : Bool) : (!x) = true ↔ ¬x := by cases x <;> decide
  simp only [guardedEdge,Bool.and_eq_true,Bool.or_eq_true,neg,Nat.beq_eq,
    List.contains_iff_mem] at m
  constructor
  · intro nz
    obtain ⟨keep,cmp|⟨same,fresh⟩⟩ := m.1.resolve_left nz
    · obtain ⟨n,hv⟩ := need (.inl cmp)
      rw [frame 3163 keep,hv,Option.map_some]
      exact compare_key H ht step hv cmp
    rw [frame _ fresh,frame _ keep,← same]
    exact g.watch (by rwa [same])
  intro hit
  obtain ⟨keep,path⟩ := m.2.resolve_left (by exact fun f => f hit)
  unfold OpenGate
  rw [frame 3163 keep]
  rcases path with inside|⟨cond,eq⟩
  · exact g.passed inside
  obtain ⟨n,hv⟩ := need (.inr cond)
  exact (g.branch H ht step hv cond).mp eq

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Guarded.move


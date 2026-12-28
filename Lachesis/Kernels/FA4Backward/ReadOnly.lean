import Kernels.FA4Backward.Setup
import Kernels.MegaMoeEightGpus.OrderPlaces
import Proofs.Kit.Warp.Sites

/-! # Every parameter is read-only, even past a line failure

Use the ordinary instruction footprint from Warp.Sites and the separation
of paired instructions in MegaMoeEightGpus.OrderPlaces. The paired product's writes
are confined to the accumulator cells regardless of the read operands.
A polling loop has two reads. The allocation instructions take the same
step with the parameter window removed. -/

namespace Lachesis.Backward.ReadOnly
open Front Warp MegaMoeEightGpus

variable {k : KLaunch} {d : KDecoded} {t : Fin k.nctas × Fin k.nthreads}
  {s z : TState Reg} {r : StepOut Loc} {i : Instr Reg}
  {told : Told} {pick : Pick}

def Kind (i : Instr Reg) : Bool :=
  !writesParam i && match i with
    | .tcCp .. | .spin .. | .casSpin .. | .multimem .. => false
    | _ => true

def Static (d : KDecoded) : Bool :=
  decide (d.V.vars.map (·.name)).Nodup && d.body.all (fun gi => Kind gi.2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem verified : ∀ d ∈ programs, Static d := by
  intro d hd
  simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> decide +kernel

def Preserved (d : KDecoded) (r : StepOut Loc) : Prop :=
  (∀ st ∈ r.own, ∀ b : Access Loc Empty .thread, .acc b ∈ st → b.op.writes →
    ∀ l ∈ b.fp, d.V.spaceOf l ≠ .param) ∧
  ∀ us ∈ r.unit, ∀ b ∈ us, b.op.writes → ∀ l ∈ b.fp, d.V.spaceOf l ≠ .param

abbrev blind (e : Env Reg Loc) : Env Reg Loc :=
  { e with locate := fun w al n => if w = .sp .param then none else e.locate w al n }

theorem inside (t : Fin k.nctas × Fin k.nthreads) (hn : (d.V.vars.map (·.name)).Nodup) :
    Within (blind ((k.prog d).env t)) (fun l => d.V.spaceOf l ≠ .param) where
  locate := by
    intro w al n l h
    simp only at h
    split at h
    · cases h
    next ne => exact (locate_np t h).2 hn ne
  multi := by intro f h; cases h
  bar := by intro b; change d.V.spaceOf (.bar t.1 b) ≠ .param; simp [Vars.spaceOf]
  round := by
    intro m
    change d.V.spaceOf (.cround (k.clusters.clu t.1) m) ≠ .param
    simp [Vars.spaceOf]
  meet := by intro m n; change d.V.spaceOf (.meet t.1 (t.2 / 32) m n) ≠ .param; simp [Vars.spaceOf]
  alloc := by
    intro l hl
    change (k.env d t.1 t.2).alloc = some l at hl
    obtain ⟨_,_,rfl⟩ := KLaunch.env_alloc hl; simp [Vars.spaceOf]
  wg := by
    intro l hl
    obtain rfl : l = .wg t.1 (t.2 / 128) := (Option.some.inj hl).symm
    simp [Vars.spaceOf]
  hand := by
    intro p hp
    change (if d.paired then some (pairOf k.clusters t.1) else none) = some p at hp
    split at hp <;> cases hp
    simp [pairOf,Vars.spaceOf]
  peer := by
    intro p hp l l' h
    change (if d.paired then some (pairOf k.clusters t.1) else none) = some p at hp
    split at hp <;> cases hp
    cases l <;> try cases h
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [Vars.spaceOf]

end Lachesis.Backward.ReadOnly

#print axioms Lachesis.Backward.ReadOnly.verified

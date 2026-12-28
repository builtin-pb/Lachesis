import Kernels.FA4SplitContext.CorrOverlaySites
import Kernels.FA4SplitContext.CorrLowMatrix

/-! # Which matrix records can read Q or publish the final accumulator -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Prepare Tile
open Dispatch (Location Record)
variable {e : Env Reg Location} {winner : Fin 32}
  {pc x b n i j k a l d : Nat} {late : Bool}
  {ls rs : List Location} {es : List (Entry Location)} {y : Entry Location}

def Site (e : Env Reg Location) (winner : Fin 32) (x : Nat) (late : Bool)
    (y : Entry Location) : Prop :=
  ∀ ⦃m r⦄, y.shape m r → r.unit ≠ [] → winner=e.lane ∧
    (∀ d, Ev.issue (.mma d (128,64) false) ∈ r.own.flatten → late=false) ∧
    (∀ u v, Ev.issue .commit ∈ r.own.flatten →
      Access.signal (shared x (160+8*u) 8) (.mb 1 0) v ∈ r.unit.flatten →
      late=true ∧ y.pc=2110+30*u) ∧ Bottom x r

namespace Site

@[simp] theorem load : Site e winner x late (read pc ls i) := by
  rintro _ _ ⟨_,rfl⟩ h; exact (h rfl).elim

@[simp] theorem twins : Site e winner x late (Prepare.twins pc ls rs i j) := by
  rintro _ _ ⟨_,_,rfl⟩ h; exact (h rfl).elim

@[simp] theorem test {odd} : Site e winner x late (observe pc ls odd) := by
  rintro _ _ ⟨_,_,rfl⟩ h; exact (h rfl).elim

@[simp] theorem arrive : Site e winner x late (release pc ls i) := by
  rintro _ _ ⟨_,rfl⟩ h; exact (h rfl).elim

@[simp] theorem swap {op} : Site e winner x late (exchange e pc op) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ h <;> exact (h rfl).elim

@[simp] theorem adjust {w} : Site e winner x late (Tile.adjust e pc w) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ h <;> exact (h rfl).elim

@[simp] theorem bar : Site e winner x late (Prepare.barrier e pc) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ h <;> exact (h rfl).elim

@[simp] theorem named {id wait} : Site e winner x late (Prepare.named e pc id n wait) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ h <;> exact (h rfl).elim

@[simp] theorem group {fn} : Site e winner x late (Matrix.collective e pc n fn) := by
  rintro _ _ ⟨_,_,_,_,_,_,_,rfl|⟨rfl,_⟩⟩ h <;> exact (h rfl).elim

@[simp] theorem start : Site e winner x late Tile.start := by
  rintro _ _ rfl h; exact (h rfl).elim

@[simp] theorem exit : Site e winner x late Tile.leave := by
  rintro _ _ rfl h; exact (h rfl).elim

@[simp] theorem fence {op} : Site e winner x late (fenceAt pc op) := by
  rintro _ _ rfl h; exact (h rfl).elim

@[simp] theorem init : Site e winner x late (initFence pc) := by
  rintro _ _ rfl h; exact (h rfl).elim

theorem signal {off : Nat} (h : ∀ u, off=160+8*u → late=true ∧ pc=2110+30*u) :
    Site e e.lane x late (Matrix.signal pc x off) := by
  intro _ _ shape _
  have low := Bottom.signal shape
  obtain ⟨_,rfl⟩ := shape
  refine ⟨rfl,by simp,?_,low⟩
  intro u v _ fire
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton,
    Access.signal,Access.mk.injEq] at fire
  have eq := congrArg (fun ls : List Location => ls[0]?) fire.1
  change some (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (160+8*u+0)) =
    some (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (off+0)) at eq
  exact h u (by simpa using eq.symm)

@[simp] theorem score :
    Site e e.lane x false (Matrix.score pc x i j k) := by
  intro _ _ shape _
  have low := Bottom.score shape
  obtain ⟨_,_,_,_,rfl⟩ := shape
  exact ⟨rfl,fun _ _ => rfl,by simp [Mma.issue],low⟩

@[simp] theorem sum {acc} :
    Site e e.lane x late (Matrix.sum pc x i j k acc) := by
  intro _ _ shape _
  have low := Bottom.sum shape
  obtain ⟨_,_,_,_,rfl⟩ := shape
  refine ⟨rfl,?_,by simp [Mma.issue],low⟩
  simp [Mma.issue,Matrix.op]

end Site
end Lachesis.FA4SplitContext.Corr.Fix.Overlay

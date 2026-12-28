import Kernels.FA4SplitContext.CopyVisit
import Kernels.FA4SplitContext.MapProtectWrite

/-! # The loader's non-writing actions
Only vector stores and field replacements may alter the descriptor. -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Strip
open Dispatch (Location)

def Blank (x : Entry Location) : Prop :=
  ∀ ⦃m r⦄, x.shape m r → ∀ ⦃D d⦄, MapProtect.Raw D d → Ev.acc d ∉ r.own.flatten

def Unchanged (xs : List (Entry Location)) := ∀ x ∈ xs, Blank x

namespace Blank
variable {e : Env Reg Location} {pc n v j a k : Nat} {x y z w : List Location}

theorem load : Blank (read pc x v) := by
  rintro _ _ ⟨_,rfl⟩ _ _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;>
    simp

theorem twin : Blank (twins pc x y v j) := by
  rintro _ _ ⟨_,_,rfl⟩ _ _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;>
    simp

theorem quad : Blank (Prepare.read4 pc x y z w v j a k) := by
  rintro _ _ ⟨_,_,_,_,rfl⟩ _ _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;>
    simp

theorem wait {odd} : Blank (observe pc x odd) := by
  rintro _ _ ⟨_,_,rfl⟩ _ _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;>
    simp

theorem arrive : Blank (release pc x n) := by
  rintro _ _ ⟨_,rfl⟩ _ _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;>
    simp

theorem endStep : Blank leave := by
  rintro _ _ rfl _ _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;>
    simp

theorem fence {op} : Blank (fenceAt pc op) := by
  rintro _ _ rfl _ _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;>
    simp

theorem meeting {g} : Blank (exchange e pc g) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ _ _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;>
    simp [StepOut.fail,syncEvs,meetEv]

theorem wg {l} : Blank (Tile.adjust e pc l) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ _ _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;>
    simp [StepOut.fail,syncEvs,meetEv]

theorem bar : Blank (Prepare.barrier e pc) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ _ _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;>
    simp [StepOut.fail,syncEvs,barEvs,meetEv]


theorem sync : Blank (warpSync e pc) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ _ _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;>
    simp [StepOut.fail,syncEvs,meetEv]

theorem waitStart : Blank Tile.start := by
  rintro _ _ rfl _ _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;>
    simp

theorem init : Blank (initFence pc) := by
  rintro _ _ rfl _ _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;>
    simp

theorem commit : Blank (mark pc (.commitGroup true)) := by
  rintro _ _ rfl _ _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;>
    simp

theorem readers : Blank (mark pc (.asyncWait (.groupRead 0))) := by
  rintro _ _ rfl _ _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;>
    simp

theorem tile {c kl u buf row h off} : Blank (direct pc c kl u buf n v row h off j) := by
  rintro _ _ ⟨_,_,rfl⟩ _ _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;>
    simp [tileRec]


theorem via {c kl fk u row h off} : Blank (indirect pc c kl fk u n v row h off j) := by
  rintro _ r ⟨_,_,_,⟨tail,eq,clean⟩,_⟩ _ d _ mem
  rw [eq] at mem
  simp only [List.flatten_cons,List.mem_append,List.mem_singleton,List.mem_flatten] at mem
  rcases mem with no|⟨z,hz,ha⟩
  · cases no
  simp [clean _ hz] at ha

end Blank
end Lachesis.FA4SplitContext.Tile.Loader

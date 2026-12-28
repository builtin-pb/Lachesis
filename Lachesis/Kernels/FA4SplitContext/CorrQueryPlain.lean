import Kernels.FA4SplitContext.MapItinerary

/-! # Loader records which cannot issue a tile or pay into a Q barrier -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
open Front Flow Prepare Tile Loader Strip
open Dispatch (Location Record)
variable {e : Env Reg Location} {pc n v j a k b t h : Nat} {x y z w : List Location}

def Wanted (r : Record) : Prop :=
  r.unit ≠ [] ∨ ∃ x o n tx v, o<16 ∧
    Ev.acc ⟨shared x o 8,.rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v⟩
      ∈ r.own.flatten

def Plain (s : Entry Location) : Prop :=
  ∀ ⦃m r⦄, s.shape m r → ¬Wanted r

namespace Plain

@[simp] theorem load : Plain (read pc x v) := by
  rintro _ _ ⟨_,rfl⟩; simp [Wanted]

@[simp] theorem twin : Plain (twins pc x y v j) := by
  rintro _ _ ⟨_,_,rfl⟩; simp [Wanted]

@[simp] theorem quad : Plain (Prepare.read4 pc x y z w v j a k) := by
  rintro _ _ ⟨_,_,_,_,rfl⟩; simp [Wanted]

@[simp] theorem wait {odd} : Plain (observe pc x odd) := by
  rintro _ _ ⟨_,_,rfl⟩; simp [Wanted]

theorem arrive (hi : 16≤j) : Plain (release pc (shared t j 8) n) := by
  rintro _ _ ⟨_,rfl⟩ (no|⟨x,o,n,tx,v,lo,hit⟩)
  · exact no rfl
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton,
    Ev.acc.injEq,Access.mk.injEq] at hit
  have eq := congrArg (fun ls : List Location => ls[0]?) hit.1
  change some (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (o+0)) =
    some (some 1,Loc.byte "__dynamic_shmem__0" (some (t,none)) (j+0)) at eq
  simp at eq
  omega

@[simp] theorem endStep : Plain Tile.leave := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem fence {op} : Plain (fenceAt pc op) := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem meeting {g} : Plain (exchange e pc g) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,Wanted]

@[simp] theorem wg {l} : Plain (Tile.adjust e pc l) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,Wanted]

@[simp] theorem bar : Plain (Prepare.barrier e pc) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;>
    simp [StepOut.fail,syncEvs,barEvs,meetEv,Wanted]

@[simp] theorem sync : Plain (warpSync e pc) := by
  rintro _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,Wanted]

@[simp] theorem waitStart : Plain Tile.start := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem init : Plain (initFence pc) := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem commit : Plain (Loader.mark pc (.commitGroup true)) := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem readers : Plain (Loader.mark pc (.asyncWait (.groupRead 0))) := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem seed {D} : Plain (Tile.seed pc D b j) := by
  rintro _ _ rfl; simp [Wanted]

@[simp] theorem edit {c kl field} : Plain (Tile.edit pc x c kl b field) := by
  rintro _ _ ⟨_,_,rfl,_⟩; simp [Wanted]

end Plain
end Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.Query.Plain.arrive

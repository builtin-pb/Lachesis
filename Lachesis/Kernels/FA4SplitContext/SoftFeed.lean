import Kernels.FA4SplitContext.SoftLink
import Kernels.FA4SplitContext.SoftQuiet
import Kernels.FA4SplitContext.CorrHandshake

/-! # The score test and both probability notifications -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile
open Dispatch (Location Record)

inductive Contact (r : Record) : Nat → Nat → Prop where
  | signal (x off n : Nat) (tx : Int) (v : Val) (lo : off≤136) (raw : r.own[0]? = some [.acc ⟨shared x off 8,
      .rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v⟩]) :
      Contact r 0 off
  | score (x u : Nat) (op) (half : u<2)
      (raw : r.own[1]? = some [.acc ⟨shared x (96+8*u) 8,op⟩]) : Contact r 1 (96+8*u)

def Clear (y : Entry Location) :=
  ∀ ⦃m r k o⦄, y.shape m r → Contact r k o → False

namespace Clear
variable {S : Launches} {t : S.Thread} {pc n v j a i : Nat}
  {x y : List Location} {e : Env Reg Location}

@[simp] theorem short {l : Location} {x o : Nat} : [l] ≠ shared x o 8 := by
  intro h
  have h := congrArg List.length h
  simp [shared] at h

theorem load : Clear (read pc x v) := by
  rintro _ _ _ _ ⟨_,rfl⟩ h; cases h <;> simp at *

theorem twin : Clear (twins pc x y v j) := by
  rintro _ _ _ _ ⟨_,_,rfl⟩ h; cases h <;> simp at *

theorem endStep : Clear Tile.leave := by
  rintro _ _ _ _ rfl h; cases h <;> simp at *

theorem start : Clear Tile.start := by
  rintro _ _ _ _ rfl h; cases h <;> simp at *

theorem initFence : Clear (Tile.initFence pc) := by
  rintro _ _ _ _ rfl h; cases h <;> simp at *

theorem fresh {count} : Clear (Tile.fresh pc x count) := by
  rintro _ _ _ _ rfl h; cases h <;> simp at *

theorem fence {op} : Clear (fenceAt pc op) := by
  rintro _ _ _ _ rfl h; cases h <;> simp at *

theorem meeting {g} : Clear (exchange e pc g) := by
  rintro _ _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ h <;> cases h <;>
    simp [StepOut.fail,syncEvs,meetEv] at *

theorem wg {l} : Clear (Tile.adjust e pc l) := by
  rintro _ _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ h <;> cases h <;>
    simp [StepOut.fail,syncEvs,meetEv] at *

theorem named {id halt} : Clear (Prepare.named e pc id n halt) := by
  rintro _ _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ h <;> cases halt <;> cases h <;>
    simp [StepOut.fail,syncEvs,barEvs,meetEv] at *

theorem barrier : Clear (Prepare.barrier e pc) := by
  rintro _ _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ h <;> cases h <;>
    simp [StepOut.fail,syncEvs,barEvs,meetEv] at *

theorem tc {kind ops check} : Clear (tensor e pc a kind ops check) := by
  rintro _ _ _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ h <;> cases h <;> simp [syncEvs,meetEv] at *

theorem tcDone {store} : Clear (tensorWait e pc store) := by
  rintro _ _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ h <;> cases h <;>
    simp [StepOut.fail,syncEvs,meetEv] at *

theorem warp : Clear (warpSync e pc) := by
  rintro _ _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ h <;> cases h <;> simp [StepOut.fail,syncEvs,meetEv] at *

theorem store {A w} : Clear (scalar pc x A w) := by
  rintro _ _ _ _ ⟨_,_,_,rfl⟩ h; cases h <;> simp at *

theorem source {D} : Clear (retrieve t D j pc i) := tc

theorem placed {D} : Clear (place t D j pc i) := by
  rintro _ _ _ _ ⟨_,_,h⟩
  exact tc h

theorem far {off k : Nat} {odd} (away : 104 < off) :
    Clear (Tile.observe pc (shared k off 8) odd) := by
  rintro _ _ _ _ ⟨_,_,rfl⟩ h
  cases h with
  | signal => simp at *
  | score x u op half raw =>
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq,
      List.cons.injEq,Ev.acc.injEq,Access.mk.injEq] at raw
    have := Corr.Fix.shared_offset raw.1.1
    omega

theorem flag208 : Clear (readFlag t pc 208 j) := far (by unfold flag; omega)

end Clear
end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.Clear.flag208

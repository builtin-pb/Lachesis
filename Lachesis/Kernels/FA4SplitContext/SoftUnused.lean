import Kernels.FA4SplitContext.SoftLink
import Kernels.FA4SplitContext.SoftQuiet

/-! # Instructions that cannot be row handshakes
Meeting records have a wait at index one, but on a different
footprint. The init and allocation barriers have a different count.
-/

namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Tile
open Dispatch (Location Record)

inductive Marker (r : Record) : Bool → Prop where
  | named (l : Location) (v : Val) (raw : r.own[2]? = some [.acc ⟨[l],bar v⟩]) :
      Marker r true
  | wake (x u : Nat) (op) (half : u<2) (raw : r.own[1]? = some [.acc ⟨bell x u,op⟩]) :
      Marker r false

def Unused (y : Entry Location) :=
  ∀ ⦃m r b⦄, y.shape m r → Marker r b → False

namespace Unused
variable {S : Launches} {t : S.Thread} {pc n v j a i : Nat}
  {x y : List Location} {e : Env Reg Location}

@[simp] theorem short {l : Location} {x u : Nat} : [l] ≠ bell x u := by
  intro h
  have h := congrArg List.length h
  simp [bell,shared] at h

theorem load : Unused (read pc x v) := by
  rintro _ _ _ ⟨_,rfl⟩ h; cases h <;> simp at *

theorem twin : Unused (twins pc x y v j) := by
  rintro _ _ _ ⟨_,_,rfl⟩ h; cases h <;> simp at *

theorem endStep : Unused Tile.leave := by
  rintro _ _ _ rfl h; cases h <;> simp at *

theorem start : Unused Tile.start := by
  rintro _ _ _ rfl h; cases h <;> simp at *

theorem initFence : Unused (Tile.initFence pc) := by
  rintro _ _ _ rfl h; cases h <;> simp at *

theorem fresh {count} : Unused (Tile.fresh pc x count) := by
  rintro _ _ _ rfl h; cases h <;> simp at *

theorem fence {op} : Unused (fenceAt pc op) := by
  rintro _ _ _ rfl h; cases h <;> simp at *

theorem meeting {g} : Unused (exchange e pc g) := by
  rintro _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ h <;> cases h <;>
    simp [StepOut.fail,syncEvs,meetEv] at *

theorem wg {l} : Unused (Tile.adjust e pc l) := by
  rintro _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ h <;> cases h <;>
    simp [StepOut.fail,syncEvs,meetEv,bar] at *

theorem other {id halt} (small : n ≠ 64) : Unused (Prepare.named e pc id n halt) := by
  rintro _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ h <;> cases halt <;> cases h <;>
    simp [StepOut.fail,syncEvs,barEvs,meetEv,bar,small] at *

theorem barrier : Unused (Prepare.barrier e pc) := by
  rintro _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ h <;> cases h <;>
    simp [StepOut.fail,syncEvs,barEvs,meetEv,bar] at *

theorem tc {kind ops check} : Unused (tensor e pc a kind ops check) := by
  rintro _ _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ h <;> cases h <;> simp [syncEvs,meetEv,bar] at *

theorem tcDone {store} : Unused (tensorWait e pc store) := by
  rintro _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ h <;> cases h <;>
    simp [StepOut.fail,syncEvs,meetEv] at *

theorem warp : Unused (warpSync e pc) := by
  rintro _ _ _ ⟨s,u,_,_,rfl|⟨rfl,_⟩⟩ h <;> cases h <;> simp [StepOut.fail,syncEvs,meetEv] at *

theorem arrive : Unused (release pc x n) := by
  rintro _ _ _ ⟨_,rfl⟩ h; cases h <;> simp at *

theorem store {A w} : Unused (scalar pc x A w) := by
  rintro _ _ _ ⟨_,_,_,rfl⟩ h; cases h <;> simp at *

theorem source {D} : Unused (retrieve t D j pc i) := tc

theorem placed {D} : Unused (place t D j pc i) := by
  rintro _ _ _ ⟨_,_,h⟩
  exact tc h

theorem far {off k : Nat} {odd} (away : off ≠ 208) (far : off ≠ 216) :
    Unused (observe pc (shared k off 8) odd) := by
  rintro _ _ _ ⟨_,_,rfl⟩ h
  cases h with
  | named => simp at *
  | wake x u op half raw =>
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq,
      List.cons.injEq,Ev.acc.injEq,Access.mk.injEq] at raw
    have eq := congrArg List.head? raw.1.1
    change some (some 1,Loc.byte "__dynamic_shmem__0" (some (k,none)) off) =
      some (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (208+8*u)) at eq
    cases eq
    omega

theorem flag96 (hw : t.2.2.val < 256) : Unused (readFlag t pc 96 j) :=
  far (by unfold flag stage; omega) (by unfold flag stage; omega)

end Unused
end Lachesis.FA4SplitContext.Soft.Link

#print axioms Lachesis.FA4SplitContext.Soft.Link.Unused.flag96

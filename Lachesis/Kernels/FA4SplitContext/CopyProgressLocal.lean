import Kernels.FA4SplitContext.MatrixProgressLocal
import Kernels.FA4SplitContext.CopyProgressReady
import Kernels.FA4SplitContext.CopyClassSender

/-! # A loader command outside the polling loops can only wait for warp peers -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare
open Dispatch (Location Record)
open Matrix.Progress (Local)
open Strip (direct indirect)
variable {e : Env Reg Location} {pc n v j a k b t h : Nat} {x y z w : List Location}
  {l : Location} {c : FA4SplitContext.Call} {p f : KLaunch}

def Peer (e : Env Reg Location) (s : Entry Location) :=
  Local e s ∧ (s.meets=0 ∨ s.pc≠2167)

namespace Peer

@[simp] theorem load : Peer e (read pc x v) := ⟨.load,.inl rfl⟩
@[simp] theorem twin : Peer e (twins pc x y v j) := ⟨.twin,.inl rfl⟩
@[simp] theorem quad : Peer e (read4 pc x y z w v j a k) := ⟨.quad,.inl rfl⟩
@[simp] theorem arrive : Peer e (release pc x n) := ⟨.arrive,.inl rfl⟩
@[simp] theorem endStep : Peer e Tile.leave := ⟨.endStep,.inl rfl⟩
@[simp] theorem fence {op} : Peer e (fenceAt pc op) := ⟨.fence,.inl rfl⟩

@[simp] theorem meeting {g} (ne : pc≠2167) : Peer e (exchange e pc g) :=
  ⟨.meeting,.inr ne⟩

@[simp] theorem wg : Peer e (Tile.adjust e 180 l) := ⟨.wg,.inr (show 180≠2167 by decide)⟩

@[simp] theorem sync (ne : pc≠2167) : Peer e (warpSync e pc) :=
  ⟨.one .warp rfl,.inr ne⟩

@[simp] theorem commit : Peer e (Loader.mark pc (.commitGroup true)) :=
  ⟨.quiet rfl (by rintro _ _ rfl;simp),.inl rfl⟩

@[simp] theorem readers : Peer e (Loader.mark pc (.asyncWait (.groupRead 0))) :=
  ⟨.quiet rfl (by rintro _ _ rfl;simp),.inl rfl⟩

@[simp] theorem seed {D} : Peer e (Tile.seed pc D b j) := by
  refine ⟨.quiet rfl ?_,.inl rfl⟩
  rintro _ _ rfl t h
  simp at h
  rcases h with rfl|rfl|rfl|rfl <;> intro no <;> cases no

@[simp] theorem edit {field} : Peer e (Tile.edit pc x c p b field) := by
  refine ⟨.quiet rfl ?_,.inl rfl⟩
  rintro _ _ ⟨_,_,rfl,_⟩ t h
  simp at h
  subst t
  intro no
  cases no

@[simp] theorem straight {X i} : Peer e (direct pc c p t X n v j a k i) := by
  refine ⟨.quiet rfl ?_,.inl rfl⟩
  rintro _ _ ⟨_,_,rfl⟩
  simp [tileRec]

@[simp] theorem mapped {i} : Peer e (indirect pc c p f t n v j a k i) := by
  refine ⟨.quiet rfl ?_,.inl rfl⟩
  rintro _ _ ⟨_,_,_,⟨tail,eq,fail⟩,_⟩ b mem
  rw [eq,List.flatten_cons,List.mem_append] at mem
  rcases mem with impossible|mem
  · simp at impossible
  obtain ⟨s,hs,hb⟩ := List.mem_flatten.mp mem
  simp [fail s hs] at hb

end Peer

def Peers (e : Env Reg Location) (xs : List (Entry Location)) := ∀ y ∈ xs, Peer e y

namespace Peers
variable {es xs : List (Entry Location)} {u : Entry Location}
@[simp] theorem nil : Peers e [] := by simp [Peers]
@[simp] theorem cons : Peers e (u::xs) ↔ Peer e u ∧ Peers e xs := by simp [Peers]
@[simp] theorem append : Peers e (es++xs) ↔ Peers e es ∧ Peers e xs := List.forall_mem_append

end Peers
end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.Peer.mapped

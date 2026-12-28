import Kernels.FA4SplitContext.InitReport
import Kernels.FA4SplitContext.W15Position
import Kernels.FA4SplitContext.PrepareBarPath
import Kernels.FA4SplitContext.W15Setup

/-! # Visibility through initialization

A step later than the first unsatisfied script entry witnesses every
earlier reply. Thus a later event makes the entire setup visible, up
through the second CTA barrier. This holds at a cut as well. -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {w x i k : Nat} {y : Ev Location} {z : State}

abbrev SetupPath (H : History c S p f a) (t : S.Thread) (z : State) :=
    Combine.Path H t (startup c f t (t.2.2.val/32) ++ [cutoff]) z 181

theorem setupPath (H : History c S p f a) (ht : t.1.val = 1) :
    ∃ z, Nonempty (SetupPath H t z) := by
  obtain ⟨z,iss⟩ := H.issued.1 t
  exact ⟨z,segment (startup_path H ht rfl) iss⟩

theorem setupPaths (H : History c S p f a) :
    W15.Paths H x w (setupTable w) (setupCount w) := by
  intro u hu _ uw
  obtain ⟨z,⟨P⟩⟩ := setupPath H hu
  subst w
  exact ⟨_,_,_,_,⟨[cutoff],rfl⟩,trivial,setup_script H hu _,⟨P⟩⟩

theorem setupDone (F : Frame H) (P : SetupPath H t z) (ht : t.1.val = 1)
    {e : H.E} (ev : H.X.ev e = .own t (t,i) k y) (lt : P.pre.length < i) :
    P.done = startup c f t (t.2.2.val/32) := by
  have post : P.post ≠ [] := by
    obtain ⟨j,b,eq,hb⟩ := H.own ev
    have ji := (Prod.mk.inj eq).2
    obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp hb
    have small := (List.getElem?_eq_some_iff.mp hr).1
    intro emp
    rw [P.steps_eq,emp,List.append_nil] at small
    omega
  have large := W15.past F P ht (K:=setupTable (t.2.2.val/32)) trivial
    ⟨[cutoff],rfl⟩ (setup_script H ht _) (setupPaths H) post
    (fun _ hr => H.visible_before ev lt hr)
  obtain ⟨_,_,hx,_⟩ := P.cut post
  have small := (List.getElem?_eq_some_iff.mp hx).1
  simp only [List.length_append,List.length_cons,List.length_nil] at small
  have eq : P.done.length = (startup c f t (t.2.2.val/32)).length := by omega
  have h := congrArg (List.take P.done.length) P.script_eq
  rw [List.take_append_of_le_length le_rfl,List.take_length,eq,
    List.take_append_of_le_length le_rfl,List.take_length] at h
  exact h.symm

end Lachesis.FA4SplitContext.Tile

namespace Lachesis.FA4SplitContext.Tile
open Front Flow Prepare W15
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {w x i k : Nat} {y : Ev Location} {z : State}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem startup_order (c : FA4SplitContext.Call) (f : Launched) (t : S.Thread) (w : Nat) :
    Ordered (startup c f t w ++ [cutoff]) := by
  suffices h : ((startup c f t w ++ [cutoff]).map Entry.pc).Pairwise
      (fun x y => key x < key y) from by have pair := List.pairwise_map.mp h; exact pair
  simp only [startup,firstSteps,Tile.arguments,broadcasts,initWork,stageInputs,stageOutputs,
    stageCorrections,stageMail,joinInit]
  split_ifs <;> simp only [List.map_append,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,Tile.start,twins,Prepare.read,exchange,Prepare.offered,Prepare.barrier,fresh,initFence,cutoff] <;>
    decide +kernel

theorem setupVisit (P : SetupPath H t z) (done : P.done = startup c f t (t.2.2.val/32))
    {b : Entry Location} (hb : b ∈ startup c f t (t.2.2.val/32)) :
    ∃ i < P.pre.length, Marks P i b ∧ ∃ r m, (H.runs t)[i]? = some r ∧ b.shape m r ∧ b.reply r := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hb
  rw [← done] at hj
  obtain ⟨r,hr,lt,sh,ok⟩ := action P hj
  exact ⟨_,lt,⟨j,by rw [← done,List.getElem?_append_left
    (List.getElem?_eq_some_iff.mp hj).1]; exact hj,
    .inl ⟨(List.getElem?_eq_some_iff.mp hj).1,rfl⟩⟩,r,_,hr,sh,ok⟩

end Lachesis.FA4SplitContext.Tile

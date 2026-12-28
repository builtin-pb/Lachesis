import Kernels.FA4SplitContext.InitCause
import Kernels.FA4SplitContext.MapProtectOrigin

/-! # Creation instructions and initial counts by shared offset -/
namespace Lachesis.FA4SplitContext.Tile.Low
open Front Flow Prepare W15 Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {w i j pc m k x o : Nat} {z : State} {b : Entry Location}
  {d : H.E} {cap : MbCount}

def slot (o : Nat) := o%8 = 0 ∧ (o < 224 ∨ o = 256 ∨ o = 264)

def site : Nat → Nat × MbCount
  | 0 => (54,⟨1,by decide⟩)
  | 8 => (55,⟨1,by decide⟩)
  | 16 => (63,⟨1,by decide⟩)
  | 24 => (64,⟨1,by decide⟩)
  | 32 => (69,⟨1,by decide⟩)
  | 40 => (70,⟨1,by decide⟩)
  | 48 => (71,⟨1,by decide⟩)
  | 56 => (72,⟨1,by decide⟩)
  | 64 => (80,⟨1,by decide⟩)
  | 72 => (81,⟨1,by decide⟩)
  | 80 => (82,⟨1,by decide⟩)
  | 88 => (83,⟨1,by decide⟩)
  | 96 => (88,⟨1,by decide⟩)
  | 104 => (89,⟨1,by decide⟩)
  | 112 => (98,⟨256,by decide⟩)
  | 120 => (99,⟨256,by decide⟩)
  | 128 => (104,⟨4,by decide⟩)
  | 136 => (105,⟨4,by decide⟩)
  | 144 => (113,⟨1,by decide⟩)
  | 152 => (114,⟨1,by decide⟩)
  | 160 => (119,⟨1,by decide⟩)
  | 168 => (120,⟨1,by decide⟩)
  | 176 => (127,⟨128,by decide⟩)
  | 184 => (128,⟨128,by decide⟩)
  | 192 => (133,⟨128,by decide⟩)
  | 200 => (134,⟨128,by decide⟩)
  | 208 => (143,⟨128,by decide⟩)
  | 216 => (144,⟨128,by decide⟩)
  | 256 => (149,⟨4,by decide⟩)
  | 264 => (157,⟨1,by decide⟩)
  | 2368 => (167,⟨1,by decide⟩)
  | 2376 => (175,⟨512,by decide⟩)
  | _ => (0,⟨1,by decide⟩)

set_option maxHeartbeats 3500000 in
theorem mounted (c : FA4SplitContext.Call) (ok : slot o) (lead : Leader f u) :
    fresh (site o).1 (shared u.2.1.val o 8) (site o).2 ∈ startup c f u (u.2.2.val/32) ∧
      key (site o).1 < key 177 := by
  obtain ⟨al,range⟩ := ok
  simp only [startup,lead.1,if_true]
  suffices h : fresh (site o).1 (shared u.2.1.val o 8) (site o).2 ∈
      initWork (S.prog.env u) (shared u.2.1.val)
        (Fin.ofNat 32 (f.ℓ.leader u.2.1.val 0 full)) ∧ key (site o).1 < key 177 from
    ⟨List.mem_append_right _ h.1,h.2⟩
  simp only [initWork,stageInputs,stageOutputs,stageCorrections,lead.2,if_true,
    List.cons_append,List.nil_append,List.append_assoc]
  simp only [List.mem_cons]
  have decomp : o=8*(o/8) := by omega
  generalize o/8 = n at decomp
  have cases_ : n < 28 ∨ n = 32 ∨ n = 33 := by omega
  clear range al
  subst o
  rcases cases_ with lt|rfl|rfl
  · interval_cases n <;> refine ⟨?_,by decide⟩
    all_goals repeat' first | apply Or.inl; rfl | apply Or.inr
  all_goals
    refine ⟨?_,by decide⟩
    repeat' first | apply Or.inl; rfl | apply Or.inr

end Lachesis.FA4SplitContext.Tile.Low
#print axioms Lachesis.FA4SplitContext.Tile.Low.mounted

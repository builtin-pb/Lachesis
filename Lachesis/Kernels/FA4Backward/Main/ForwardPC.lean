import Kernels.FA4Backward.Main.NamedRank

/-! # Only the issuer visits the allocator PCs

Project the allocator exclusion from NamedRoles for each role. -/

namespace Lachesis.Backward.Main

open Front Setup Script

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j pc : Nat}

namespace Forward

def OtherPC (f : List Act) : Prop := (f.filterMap point).all ordinaryPC = true

theorem OtherPC.append {f g : List Act} (l : OtherPC f) (r : OtherPC g) : OtherPC (f ++ g) := by
  rw [OtherPC,List.filterMap_append,List.all_append,l,r]; rfl

open Init in
theorem common (D : Setup S) (t : S.Thread) :
    OtherPC (prologue D t ++ [firstAction t]) := by
  simp only [OtherPC,prologue,headerActs,loader,Init.program,init,seeds,meeting,List.filterMap_append,
    gate_points,List.filterMap_cons,List.filterMap_nil,picked,fixed,elect,together,point,
    ite_self,firstAction,regPC]
  split_ifs <;> rfl

theorem others (D : Setup S) (no : warp t ≠ 12) : OtherPC (role D t) := by
  simp only [role,ite_eq_right no]
  split
  · exact (Reduce.late D t).ordinary
  split
  · exact (Compute.late D t).ordinary
  split
  · exact OtherPC.append (Load.late D t).ordinary (by rfl)
  split
  · exact OtherPC.append (Relay.late D t).ordinary (by rfl)
  rfl

end Forward
end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Forward.others

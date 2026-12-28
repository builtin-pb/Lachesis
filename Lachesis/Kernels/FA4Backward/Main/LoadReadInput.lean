import Kernels.FA4Backward.Main.LoadReadBody
import Kernels.FA4Backward.Main.ComputeValueName

/-! # The only shared event of a paired unit is an input read -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}

theorem not_out {g : Mma} : (some 1,sm c p) ∉ outFp t j g := by
  intro hit
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hit
  simp [sm_eq] at eq

open private Product.classify from Kernels.FA4Backward.Main.ComputeValueName in
theorem mma_input {g : Product t} {a : Told} {d : Pick}
    (hr : (H.runs t)[n]? = some (g.record a d))
    (here : AtIssue H t n x) (hit : H.X.In x (some 1,sm c p)) :
    ∃ o, H.X.ev o = .own t (t,n) 0 (.issue g.x.issue) ∧
      ∃ j < 2, ∃ ls op v, (ls,op) ∈ g.inputs j ∧
        H.X.ev x = .unit o ⟨ls,.read .weak (.feed op) v⟩ ∧ (some 1,sm c p) ∈ ls := by
  rcases here.raw hr with ⟨s,m,y,hb,own⟩|⟨o,u,m,y,b,op,hb,own,hy,ev,_,map⟩
  · cases s <;> rcases m with _|_|m <;> simp [Product.record] at hb
    all_goals
      subst y
      rw [In,fp_own own] at hit
      cases hit
  have hu : u < 2 := by
    rcases u with _|_|u
    · decide
    · decide
    simp [Product.record] at hb
  have he : y = .issue g.x.issue := by interval_cases u <;> exact (Option.some.inj hb).symm
  subst y
  have member : (g.unit u a d)[m]? = some b := by interval_cases u <;> exact hy
  rw [In,fp_unit ev] at hit
  have loc : (some 1,sm c p) ∈ b.fp := unmap hit
  rcases Product.classify member with ⟨ls,k,v,source,rfl⟩|⟨_,_,rfl⟩
  · cases op <;> simp [Op.mapR] at map
    obtain ⟨rfl,rfl,rfl⟩ := map
    exact ⟨o,own,u,hu,_,_,_,source,ev,loc⟩
  exact (not_out loc).elim

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.mma_input

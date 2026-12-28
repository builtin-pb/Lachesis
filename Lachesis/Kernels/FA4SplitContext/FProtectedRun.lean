import Kernels.FA4SplitContext.FVerified
import Kernels.FA4SplitContext.FProtectStep

namespace Lachesis.FA4SplitContext.Tile
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i k : Nat} {r : Record} {y : Ev Location}

theorem protect_run (F : Frame H) (ht : t.1.val = 1) {d : H.E}
    (ev : H.X.ev d = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r) :
    Protected r := by
  by_cases quiet : Seed.Quiet r
  · refine ⟨?_,by simp [quiet.1]⟩
    intro st hst a ha _
    left
    intro l hl x j _ bad
    rcases quiet.2 st hst _ ha _ hl with ⟨_,_,eq⟩|⟨_,_,_,_,eq⟩ <;>
      simp [eq] at bad
  obtain ⟨b,s,z,pc,kn,run,next⟩ := inspect F ht ev hr quiet
  have test : Criterion H t (fun _ => Protected) := by
    refine ⟨fun _ => by constructor <;> simp,fun h => h.fail,?_⟩
    intro s z r u v op small regs _ hline h
    have good := List.all_eq_true.mp all_data _ (List.mem_range.mpr small)
    rw [← hline] at good
    exact protect_step H ht regs good h
  exact test.route ht pc kn run next

end Lachesis.FA4SplitContext.Tile

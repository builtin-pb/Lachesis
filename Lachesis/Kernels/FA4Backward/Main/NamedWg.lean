import Kernels.FA4Backward.Main.NamedRoles
import Kernels.FA4Backward.Main.WgRounds
import Kernels.FA4Backward.Main.Uniform

/-! # Register participation of the actual role paths

All three instruction sites sit immediately after the common path.
Discharging the position assumption of Wg.events works in any admitted
prefix. Closing the held word only requires completion in a full run. -/

namespace Lachesis.Backward.Main.Wg
open Front Setup Exec Script

variable {S : Launches} {D : Setup S} {H : History S} {c g : Nat}

private theorem exclude (D : Setup S) (t : S.Thread) (pc : Nat) (hp : pc ∈ [133,1613,2879]) :
    Point.check pc 0 ∉ (role D t).filterMap point := by
  apply no_return
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  omega

open private role_slot from Kernels.FA4Backward.Main.WgRounds in
theorem actual (D : Setup S) (ok : H.Sound) : Events D H roleSlot c g := by
  apply events D (uniform D ok)
  intro t _ m p hp atP
  exact role_slot (D:=D) (f:=actions D) (t:=t) (tail:=role D t)
    rfl (exclude D t) hp atP

theorem safe (D : Setup S) (ok : H.Sound) :
    H.X.Protected (word c g) (S.prog.Executes H.runs H.X ∧ S.prog.Complete H.runs) := by
  refine protect (actual D ok) ?_
  rintro ⟨all,done⟩ t ht _ _
  obtain ⟨_,sim⟩ := (paths D).run ht
  have path := (uniform D ok).complete D ht.launch sim all done
  obtain ⟨i,m,site⟩ := finished (t:=t) (f:=actions D) (finish:=Main.finish D) path rfl
    (show firstAction t ∈ actions D t from List.mem_append_right _ (.head _))
  exact ⟨i,m,site,fun _ _ _ h => all.own_event h⟩

end Lachesis.Backward.Main.Wg
#print axioms Lachesis.Backward.Main.Wg.actual
#print axioms Lachesis.Backward.Main.Wg.safe

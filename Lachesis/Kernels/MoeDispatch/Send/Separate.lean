import Kernels.MoeDispatch.Send.Store
import Kernels.MoeDispatch.Launch.Address
import Kernels.MoeDispatch.Observed

/-! # A scatter cannot modify the pointer table

This is true even for a destination obtained from an arbitrary reply.
The global window resolves to a heap allocation or resolution fails. -/

namespace Lachesis.Dispatch.History
open Front Exec
variable {S : Launches} {C : Calls} (H : History S C) {t : S.Thread}
    {k c off : Nat} {name : String} {op : Access Location Empty .thread}
include H

theorem scatter_away {x : Nat} {xs : List Nat}
    (hit : AllReduce.Record.Has (vectorStore (S.prog.env t) x xs) k (.acc op)) :
    (some t.1.val,Loc.byte name (some (c,none)) off) ∉ op.fp := by
  intro mem
  obtain ⟨st,hs,hx⟩ := hit.mem
  unfold vectorStore at hs
  split at hs
  next ls loc =>
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨fp,v⟩,hv,eq⟩ := List.mem_map.mp hx
    obtain rfl := Ev.acc.inj eq
    have hf : fp ∈ ls := List.of_mem_zip hv |>.1
    simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at loc
    obtain ⟨_,-,loc⟩ := loc
    obtain ⟨i,-,loc⟩ := mapM_mem loc fp hf
    obtain ⟨b,-,loc⟩ := mapM_mem loc _ mem
    rw [locate] at loc
    simp only [KLaunch.locate,Vars.locateIn,H.global_none] at loc
    obtain ⟨l,hl,e⟩ := Option.map_eq_some_iff.mp loc
    obtain rfl := (Prod.mk.inj e).2
    unfold KLaunch.allocLoc at hl
    split at hl
    · obtain ⟨⟨A,a⟩,_,eq⟩ := List.exists_of_findSome?_eq_some hl
      dsimp only at eq
      split at eq <;> cases eq
    · contradiction
  next =>
    simp [StepOut.fail] at hs
    subst st
    simp at hx

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.scatter_away

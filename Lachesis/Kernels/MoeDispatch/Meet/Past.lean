import Kernels.MoeDispatch.Boundary
import Kernels.MoeDispatch.Observed
import Kernels.MoeDispatch.Code
import Kernels.AllReduce.Meet.Steps

/-! # The first unchecked offer precedes all later meetings -/

namespace Lachesis.Dispatch.Meet
open Front Warp
open AllReduce.Meet (advance through)
variable {l : Location} {o : Offer} {ins : Offers}
variable {S : Launches} {C : Calls} {H : History S C}
  {t : S.Thread} {allow : Record → Prop} (P : H.Prefix t allow)

theorem past {x ins' i k j l'} (hr : (H.runs t)[P.cut]? = some (refused l' o ins))
    (later : P.cut < i) {m mask} (hl : l = (S.prog.env t).meet mask m)
    (hm : ownAt H.runs t i k j = some (.meet l x ins')) : (P.state P.cut).meets < m := by
  obtain ⟨z,post⟩ := P.suffix
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hr).1,
    (List.getElem?_eq_some_iff.mp hr).2] at post
  obtain ⟨b,step,rest⟩ := post
  obtain ⟨m₁,eq₁,inc⟩ := advance step (l := l') (o := o) (ins := ins) ⟨0,0,rfl⟩
  obtain ⟨r,hi,hx⟩ := Option.bind_eq_some_iff.mp hm
  have at_ : ((H.runs t).drop (P.cut+1))[i-(P.cut+1)]? = some r := by
    rw [List.getElem?_drop,Nat.add_sub_of_le later]; exact hi
  obtain ⟨a,d,pre,step',-⟩ := issues_at rest at_
  obtain ⟨m₂,eq₂,-⟩ := advance step' (l := l) (o := x) (ins := ins') ⟨k,j,hx⟩
  have le := through pre
  have eq := hl.symm.trans eq₂
  simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at eq
  omega

end Lachesis.Dispatch.Meet

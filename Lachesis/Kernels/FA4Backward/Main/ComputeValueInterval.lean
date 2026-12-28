import Kernels.FA4Backward.Main.ComputeValueSegments
import Kernels.FA4Backward.Main.ComputeValuePipe

/-! # Interior issues are marked actions

A record between two issued chunks is either a quiet step,
a parameter fetch, or covered by the elected warp's action list.
Only the last alternative can issue a product. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Script Product

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
  {pos : Nat → Nat} {a : Act} {d i k n m : Nat} {f : H.E}
  {sz : Nat × Nat} {b : Bool}

theorem Elected.between (h : Elected D H t pos) (last : (products D t)[k]? = some a)
    (left : pos (site D t i) < n) (right : n < pos (site D t k))
    (work : Work H t n (.mma d sz b) f) :
    ∃ j, i < j ∧ j < k ∧ Destination D t d j := by
  obtain ⟨o,ev,_⟩ := work
  obtain ⟨r,u,eq,hr⟩ := H.own ev
  have index : r = n := (Prod.mk.inj eq).2.symm
  subst r
  obtain ⟨z,atRun,st,hs,he⟩ :
      ∃ z, (H.runs t)[n]? = some z ∧ ∃ st, z.own[0]? = some st ∧
        st[u]? = some (.issue (.mma d sz b)) := by
    simpa only [ownAt,Option.bind_eq_some_iff] using hr
  obtain ⟨log,path⟩ := h.index
  rcases path.cover _ _ atRun with ⟨q,_⟩|⟨y,_,eq⟩
  · rcases q with rfl | ⟨_,us,own,fetch⟩
    · cases hs
    rw [own,List.getElem?_cons_zero] at hs
    obtain rfl := Option.some.inj hs
    obtain ⟨_,_,_,_,_,bad⟩ := fetch _ (List.mem_of_getElem? he)
    cases bad
  rw [← eq] at left right
  have lo := path.mono.lt_iff_lt.mp left
  have hi := path.mono.lt_iff_lt.mp right
  let j := y - site D t 0
  have rest : site D t j = y ∧ i < j ∧ j < k := by
    unfold j
    unfold site at lo hi ⊢
    omega
  have size := (List.getElem?_eq_some_iff.mp last).1
  have bound : j < (products D t).length := rest.2.2.trans size
  have idx := List.getElem?_eq_getElem bound
  obtain ⟨v,_,run,form,_⟩ := path.seen _ _ (h.action idx)
  rw [rest.1,eq,atRun] at run
  obtain rfl := Option.some.inj run
  refine ⟨j,rest.2.1,rest.2.2,destination h.active h.elect idx ?_⟩
  classical
  rw [mark,decide_eq_true_eq]
  exact ⟨_,_,form.1,sz,b,st,List.mem_of_getElem? hs,List.mem_of_getElem? he⟩

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.Elected.between

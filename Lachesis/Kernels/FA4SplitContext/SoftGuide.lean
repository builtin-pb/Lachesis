import Kernels.FA4SplitContext.SoftRule
import Kernels.FA4SplitContext.InitReport
import Kernels.FA4SplitContext.W15Sites

/-! # The common setup segment and the scale argument -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow
open Dispatch (Location Record)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {K Q : W15.Table} {n m j stop : Nat} {z : State}
  {xs es : List (Entry Location)} {x : Entry Location}
  {P : Combine.Path H t xs z n}

theorem Guide.from_script (ok : Q.accepts xs) (A : W15.Script H t Q stop m es)
    (same : ∀ i, m ≤ i → i < stop → K.site i = Q.site i ∧ K.value i = Q.value i) :
    Guide P K m j es := by
  intro d x get
  let a := m + meetings (es.take d)
  have role : W15.Role H t Q a x := A.locate get
  have small : a + x.meets ≤ stop := A.limit get
  refine ⟨?_,?_⟩
  · intro r sh l o ins h
    cases role with
    | plain _ quiet | pinned _ quiet => exact (quiet _ sh _ _ _ h).elim
    | speaks one _ predict =>
      rw [one] at small
      obtain ⟨s,v⟩ := same a (Nat.le_add_right _ _) small
      rw [s,v]
      exact predict r sh l o ins h
  intro F R ht eq hx r hr shape vis sel
  apply (Rule.role ok role).answer F R ht eq hx r hr shape vis
  intro k ins hit
  have sent : Ev.meet ((S.prog.env t).meet full a)
      ⟨Q.site a,Q.value a (S.prog.env t).lane⟩ ins ∈ r.own.flatten := by
    obtain ⟨st,hs,hy⟩ := Option.bind_eq_some_iff.mp hit
    exact List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hy⟩
  cases role with
  | plain _ quiet | pinned _ quiet => exact (quiet _ shape _ _ _ sent).elim
  | speaks one _ _ =>
    rw [one] at small
    obtain ⟨s,v⟩ := same a (Nat.le_add_right _ _) small
    rw [s,v] at sel
    exact sel k ins hit

theorem Guide.startup (H : History c S p f a) (ht : t.1.val = 1) (w : Nat)
    {P : Combine.Path H t xs z n}
    (same : ∀ i < Tile.setupCount w, K.site i = (Tile.setupTable w).site i ∧
      K.value i = (Tile.setupTable w).value i) :
    Guide P K 0 j (Tile.startup c f t w) :=
  Guide.from_script trivial (Tile.setup_script H ht w) (fun i _ hi => same i hi)

theorem scale_param (H : History c S p f a) (ht : t.1.val = 1) (pc : Nat) :
    H.Forced t (read pc (Tile.params t 12) 0x3e47c895) := by
  have eq : Tile.params t 12 = Tile.field t 12 0 4 := by
    unfold Tile.params Tile.field
    rw [Tile.second H ht,Tile.kernel H]
  rw [eq]
  rintro i m r _ ⟨v,rfl⟩ seen
  obtain ⟨e,ev⟩ := seen (k:=0) (j:=0) rfl
  have len : 12 < S.launches[t.1].d.params.length := by rw [Tile.second H ht,Tile.kernel H]; decide
  have arg : S.launches[t.1].d.params[12]? = some (argVar S.launches[t.1].d 12) := by
    simp only [argVar,List.getElem?_eq_getElem len,Option.getD_some]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,scale,_⟩ := H.contract.forwardArgs
  rw [H.param_load arg ev,Tile.second H ht,scale]
  rfl

end Lachesis.FA4SplitContext.Prepare

#print axioms Lachesis.FA4SplitContext.Prepare.scale_param

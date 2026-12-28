import Kernels.FA4SplitContext.InputPhaseUnusedCheck
import Kernels.FA4SplitContext.CorrQueryBook

/-! # Excluding arrivals in the reserved words -/
namespace Lachesis.FA4SplitContext.Tile.Input.Window.Unused
open Front Flow Exec Corr.Fix
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {r : Record} {i x o n : Nat}
  {kind : AsyncOp} {e q : H.E} {tx : Int} {v : Val} {fp : List Location}

private theorem contents (ev : H.X.ev q = .own t (t,i) 0 (.issue kind))
    (sig : H.X.ev e = .unit q (.signal fp (.mb n tx) v)) :
    ∃ r, (H.runs t)[i]?=some r ∧ Access.signal fp (.mb n tx) v ∈ r.unit.flatten := by
  obtain ⟨_,_,_,hn,_⟩ := H.graph
  obtain ⟨_,_,eq,named,_⟩ := Prog.own_name hn ev
  cases eq
  obtain ⟨_,_,_,_,r,⟨ls,y⟩,_,hr,hx,link,same⟩ := Prog.unit_name hn sig
  cases named.symm.trans link
  refine ⟨r,hr,?_⟩
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
  have mem : (⟨ls,y⟩ : Access Location Nat .unit) ∈ r.unit.flatten := List.mem_flatten.mpr
    ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  cases y <;> simp only [Access.signal,Op.mapR,Access.mk.injEq] at same
  all_goals try contradiction
  all_goals obtain ⟨rfl,h⟩ := same
  all_goals cases h
  exact mem

theorem impossible (F : Frame H) (lo : 144≤o) (hi : o<208) (gap : o<160 ∨ 176≤o)
    (sender : Low.Sender H x o e) : False := by
  rcases sender with ⟨t,i,n,tx,v,ht,rfl,_,st⟩|⟨_,t,i,q,n,tx,v,kind,ht,rfl,sig,ev,_⟩
  · obtain ⟨r,hr,hit⟩ := W15.Check.occurs st.event
    have quiet : ¬Seed.Quiet r := by
      obtain ⟨us,hu,mem⟩ := List.mem_flatten.mp hit
      have first : Output.atByte t.2.1.val o ∈ shared t.2.1.val o 8 :=
        List.mem_map.mpr ⟨0,by simp,rfl⟩
      intro good
      rcases good.2 us hu _ mem _ first with ⟨_,_,eq⟩|⟨_,_,_,_,eq⟩ <;>
        simp [Output.atByte] at eq
    obtain ⟨b,s,z,pc,kn,run,next⟩ := inspect F ht st.event hr quiet
    exact ((test H ht).route ht pc kn run next).1 _ _ _ _ _ lo hi gap hit
  obtain ⟨r,hr,hit⟩ := contents ev sig
  have quiet : ¬Seed.Quiet r := by intro h; simp [h.1] at hit
  obtain ⟨b,s,z,pc,kn,run,next⟩ := inspect F ht ev hr quiet
  exact (((test H ht).route ht pc kn run next).2 _ _ _ _ _ lo hi gap hit).elim

end Lachesis.FA4SplitContext.Tile.Input.Window.Unused
#print axioms Lachesis.FA4SplitContext.Tile.Input.Window.Unused.impossible

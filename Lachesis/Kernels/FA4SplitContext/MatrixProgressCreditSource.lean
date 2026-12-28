import Kernels.FA4SplitContext.MatrixProgressCreditCheck
import Kernels.FA4SplitContext.CorrQueryBook

/-! # Each credit comes from its designated warp -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress.Credit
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

def Arrived (H : History c S p f a) (t : S.Thread) (i o : Nat) (e : H.E) :=
  ∃ n tx v, Soft.Link.Stage H t i 0 (shared t.2.1.val o 8)
    (.rmw (.strong (.relaxed,.release) .cta) (.mb n tx) (some .ret) v) e

theorem origins (F : Frame H) (lo : 256≤o) (hi : o<272)
    (sender : Low.Sender H x o e) :
    ∃ t : S.Thread, ∃ i, t.1.val=1 ∧ t.2.1.val=x ∧ Arrived H t i o e ∧
      ((o=256 ∧ t.2.2.val/128=2) ∨ (o=264 ∧ t.2.2.val/32=14)) := by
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
    refine ⟨t,i,ht,rfl,⟨n,tx,v,st⟩,?_⟩
    rcases ((test H ht).route ht pc kn run next).1 _ _ _ _ _ lo hi hit with ⟨eq,rfl⟩|⟨eq,rfl⟩
    · have start : body b.pc := by rw [pc];rfl
      have allow := Overlay.onPath ht start (Visit.seed pc kn) (by rw [pc];rfl) run
        (by rw [eq];decide)
      rw [eq] at allow
      have div := Nat.beq_eq.mp (show Nat.beq (t.2.2.val/32/4) 2 from allow)
      exact .inl ⟨rfl,by omega⟩
    exact .inr ⟨rfl,(atDispatch ht run pc kn).2 (by omega) (by omega)⟩
  obtain ⟨r,hr,hit⟩ := contents ev sig
  have quiet : ¬Seed.Quiet r := by intro h; simp [h.1] at hit
  obtain ⟨b,s,z,pc,kn,run,next⟩ := inspect F ht ev hr quiet
  exact (((test H ht).route ht pc kn run next).2 _ _ _ _ _ lo hi hit).elim

end Lachesis.FA4SplitContext.Tile.Matrix.Progress.Credit

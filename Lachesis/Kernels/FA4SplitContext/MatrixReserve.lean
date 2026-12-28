import Kernels.FA4SplitContext.MatrixReadback
import Kernels.FA4SplitContext.SoftEntrance

/-! # The wait for all 32 lanes and the allocator's extra arrival -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a}
  {i j k l n : Nat} {b : σ.E} {r : Record}

def Posted (H : History c S p f a) (t : S.Thread) (k : Nat) :=
  ∃ a q v, H.X.ev a = .own t q k
    (.acc ⟨[(S.prog.env t).meet full 6],.rmw .weak .rendezvousArrive none v⟩)

theorem Posted.joined (post : Posted H t k) : W15.Joined H t 6 := by
  obtain ⟨_,_,_,ev⟩ := post
  exact ⟨_,_,_,_,_,ev⟩

def Granted (H : History c S p f a) (t : S.Thread) :=
  (∀ u : S.Thread, u.1.val=1 → u.2.1.val=t.2.1.val → u.2.2.val/32=12 → Posted H u 0) ∧
  ∃ u : S.Thread, u.1.val=1 ∧ u.2.1.val=t.2.1.val ∧ u.2.2.val=384 ∧ Posted H u 5

theorem enough {v} (ht : t.1.val=1) (hw : t.2.2.val/32=12)
    (denied : σ.X.Blocked σ.D σ.G b)
    (ev : σ.X.ev b = .own t (t,i) k (.acc ⟨[(S.prog.env t).meet full 6],
      .read .weak (.wait (.reached ((S.prog.env t).peers full + 1))) v⟩)) :
    ¬Granted σ.H t := by
  classical
  rintro ⟨all,u,hu,ux,uw,w,q,y,hw'⟩
  let loc := (some 1,Loc.meet t.2.1.val 12 full 6)
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone loc := inferInstance
  let A := (Counted.finite σ.H.graph loc).toFinset
  have key (a) : a ∈ A ↔ σ.H.X.Arrival loc a := by simp [A]
  have there (j : Fin 32) : ∃ a, a ∈ A ∧ a ≠ w ∧ ∃ u : S.Thread,
      σ.H.X.thOf a = some u ∧ u.2.2.val=384+j.val := by
    obtain ⟨s,hs,sx,sw⟩ := W15.at_lane σ.H ht (l:=384+j.val) (by omega)
    have warp : s.2.2.val/32=12 := by omega
    obtain ⟨a,r,v,h⟩ := all s hs sx warp
    rw [History.meet,hs,sx,warp] at h
    refine ⟨a,(key _).mpr ⟨_,_,_,_,_,h⟩,?_,s,by rw [thOf,h],sw⟩
    intro eq
    subst a
    rw [hw'] at h
    cases h
  choose e he other lane using there
  have inj : Function.Injective e := by
    intro j k eq
    obtain ⟨x,ex,hx⟩ := lane j
    obtain ⟨z,ez,hz⟩ := lane k
    rw [eq,ez] at ex
    cases ex
    exact Fin.ext (by omega)
  rw [History.meet,hu,ux,show u.2.2.val/32=12 by omega] at hw'
  have mem : w ∈ A := (key _).mpr ⟨_,_,_,_,_,hw'⟩
  have le : (S.prog.env t).peers full + 1 ≤ A.card := by
    rw [(Tile.units σ.H ht).1,← Fintype.card_fin 32,← Finset.card_univ,
      ← Finset.card_image_of_injective _ inj]
    have new : w ∉ Finset.univ.image e := by
      rintro h
      obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h
      exact other j eq
    rw [← Finset.card_insert_of_notMem new]
    refine Finset.card_le_card (Finset.insert_subset mem ?_)
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact he j
  obtain ⟨z,wr,hit,last,val⟩ := σ.counted_last (W15.counted σ.H _ _ _ _) key
  rw [History.meet,ht,hw] at ev
  apply σ.answer denied wr hit last rfl val
  · intro l'; simp [In,fp_own ev,Ev.fp,lone.byte,loc]
  simp [acc?,ev,Op.withVal,Op.answers,Cond.eval,le]

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.enough

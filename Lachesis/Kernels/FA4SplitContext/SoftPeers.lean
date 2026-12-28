import Kernels.FA4SplitContext.SoftPulse
import Kernels.FA4SplitContext.W15All
import Kernels.FA4SplitContext.PrepareAnswer

/-! # The missing lane at a warp meeting, in either stage -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {σ : Stall c S p f a} {i k m : Nat}

def Missing (H : History c S p f a) (t : S.Thread) (m : Nat) :=
  ∃ u : S.Thread, u.1.val=1 ∧ u.2.1.val=t.2.1.val ∧ u.2.2.val/32=t.2.2.val/32 ∧
    ¬ W15.Joined H u m

theorem peer_missing {b : σ.E} {sem v} (ht : t.1.val=1)
    (blocked : σ.X.Blocked σ.D σ.G b)
    (ev : σ.X.ev b = .own t (t,i) k (.acc ⟨[(S.prog.env t).meet full m],
      .read sem (.wait (.reached ((S.prog.env t).peers full))) v⟩)) :
    Missing σ.H t m := by
  classical
  by_contra no
  unfold Missing at no
  push Not at no
  let l := (some 1,Loc.meet t.2.1.val (t.2.2.val/32) full m)
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone l := inferInstance
  let A := (Counted.finite σ.H.graph l).toFinset
  have key (a) : a ∈ A ↔ σ.H.X.Arrival l a := by simp [A]
  have present (q : Fin 32) : ∃ a, a ∈ A ∧ ∃ u : S.Thread,
      σ.H.X.thOf a = some u ∧ u.2.2.val=t.2.2.val/32*32 + q.val := by
    have lim := (Tile.limits σ.H ht).2
    obtain ⟨u,hu,hx,hw⟩ := W15.at_lane σ.H ht (l:=t.2.2.val/32*32+q.val) (by omega)
    have same : u.2.2.val/32=t.2.2.val/32 := by omega
    obtain ⟨a,r,k,sem,v,h⟩ := no u hu hx same
    rw [History.meet,hu,hx,same] at h
    exact ⟨a,(key _).mpr ⟨_,_,_,_,_,h⟩,u,by rw [thOf,h],hw⟩
  choose e he lane using present
  have inject : Function.Injective e := by
    intro q r eq
    obtain ⟨u,a,hu⟩ := lane q
    obtain ⟨v,b,hv⟩ := lane r
    rw [eq,b] at a
    cases a
    exact Fin.ext (by omega)
  have le : (S.prog.env t).peers full ≤ A.card := by
    rw [(Tile.units σ.H ht).1,← Fintype.card_fin 32,← Finset.card_univ,
      ← Finset.card_image_of_injective _ inject]
    exact Finset.card_le_card (by
      intro b hb
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hb
      exact he q)
  obtain ⟨w,ww,wl,last,val⟩ := σ.counted_last (W15.counted σ.H _ _ _ _) key
  rw [History.meet,ht] at ev
  apply σ.answer blocked ww wl last rfl val
  · intro l'; simp [In,fp_own ev,Ev.fp,lone.byte,l]
  simp [acc?,ev,Op.withVal,Op.answers,Cond.eval,le]

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.peer_missing

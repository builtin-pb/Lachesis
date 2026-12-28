import Kernels.FA4SplitContext.StartAdjustPath
import Kernels.FA4SplitContext.StartAdvance

/-! # Warps twelve through fifteen reach meeting five -/
namespace Lachesis.FA4SplitContext.Tile.Start
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k l m n w pc : Nat} {r : Record} {x : Entry Location} {z : State}
  {P : SetupPath H t z}

variable {σ : Stall c S p f a} {b : σ.E} {y : Ev Location} {o : Access Location Empty .thread}
variable {Q : SetupPath σ.H t z}

theorem approach (rnd : σ.Round 1) (ht : t.1.val=1) (upper : 12 ≤ t.2.2.val/32) :
    ∃ i r, W15.Approach σ t i r := by
  obtain ⟨_,iss⟩ := σ.H.issued.1 t
  obtain ⟨P⟩ := Prepare.segment (adjustment σ.H ht upper) iss
  obtain ⟨_,⟨Q⟩⟩ := setupPath σ.H ht
  have count : setupCount (t.2.2.val/32) = 5 := by rw [setupCount,if_neg (by omega : t.2.2.val/32 ≠ 0)]
  rcases rnd.peers t ht with fin|⟨b,wait⟩
  · obtain ⟨q,k,e,ev⟩ := fin
    have pres := (σ.H.exit_last ev).1
    obtain ⟨j,rfl,hr,_⟩ := σ.H.exit_pos ev
    have lt := past_exit Q ev
    obtain ⟨A⟩ := startup_prefix Q (setupDone σ.frame Q ht ev lt)
    obtain ⟨i,ij,r,rec,shape⟩ := onward σ.frame ht P A lt.le hr (by simp)
      (fun _ _ _ raw => History.Present.visible σ.H pres raw)
    rw [count] at shape
    refine ⟨_,_,rec,shape,?_⟩
    intro w l s y hw li
    obtain ⟨_,_,_,_,ro,_⟩ := σ.hx.upTo
    exact σ.hang.before (fun _ _ _ => σ.hx.upTo.po_trans) _ _ e.property
      (Prog.po_own ro hw (σ.hp.own_iff.mp ev) (.inl (li.trans_le ij)))
  obtain ⟨j,k,l,y,ev,raw⟩ := W15.wait_pos wait
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp raw
  have lt := after rnd ht wait ev Q
  obtain ⟨A⟩ := startup_prefix Q (beyond ht wait ev lt)
  obtain ⟨i,ij,r',rec,shape⟩ := onward σ.frame ht P A lt.le hr
    (by rintro rfl; simp at hit) (fun _ h _ raw => W15.stage_before wait.1 ev h raw)
  rw [count] at shape
  refine ⟨_,_,rec,shape,?_⟩
  intro w l s z hw li
  obtain ⟨_,_,_,_,ro,_⟩ := σ.hx.upTo
  exact wait.1.2.2 _ (Prog.po_own ro hw ev (.inl (li.trans_le ij)))

end Lachesis.FA4SplitContext.Tile.Start

namespace Lachesis.FA4SplitContext.Tile
open Front
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {σ : Stall c S p f a}

theorem adjusting (rnd : σ.Round 1) (ht : t.1.val=1) (upper : 12 ≤ t.2.2.val/32) :
    W15.Adjusting σ t := by
  intro u hu _ uw
  exact Start.approach rnd ((congrArg Fin.val hu).trans ht) (by omega)

end Lachesis.FA4SplitContext.Tile
#print axioms Lachesis.FA4SplitContext.Tile.adjusting

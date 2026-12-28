import Kernels.FA4SplitContext.CopyProgressBackOrigin
import Kernels.FA4SplitContext.CopyProgressAdvance
import Kernels.FA4SplitContext.CopyProgressBlank

/-! # Query words before the first load, and the alternating copy sequence -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare Exec Classical
open Corr.Fix (Block)
open Corr.Fix.Overlay (traffic traffic_iff)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t v l : S.Thread} {B : Block c} {R : Runner σ.H B t}
  {M : Reader σ.H B l} {j k u i : Nat} {b : σ.E}

theorem back_word (R : Runner σ.H B t) (M : Reader σ.H B l) (hu : u<2)
    (used : Seen σ.H t.2.1.val (16+8*u)) :
    ∃ z, σ.H.X.MbWord (traffic σ.H t.2.1.val (16+8*u)) z ⟨1,by decide⟩ ∧
      σ.H.X.fp z=shared t.2.1.val (16+8*u) 8 ∧
      (traffic σ.H t.2.1.val (16+8*u)).card ≤ 1 := by
  obtain ⟨z,obj,fp⟩ := fresh R (by unfold Low.slot;omega) (by interval_cases u <;> rfl) used
  have same := R.owner.symm.trans M.owner
  rw [same] at obj fp ⊢
  refine ⟨z,⟨obj,?_⟩,fp,Finset.card_le_one.mpr ?_⟩
  · intro e he
    have post := traffic_iff.mp he
    obtain ⟨rd,wr,eq⟩ := post.reading
    obtain ⟨_,_,_,act⟩ := Back.sender M hu post
    exact ⟨rd,wr,rd.not_init,fun _ => by rw [In,In,eq,fp],
      by rw [wv,rv,acc?,act.event];rfl⟩
  exact fun _ he _ hw => (Back.sender M hu (traffic_iff.mp he)).unique
    (Back.sender M hu (traffic_iff.mp hw))

theorem initial (rnd : σ.Round 1) (U : σ.H.Units) (M : Reader σ.H B l) : Start σ R := by
  intro u hu top v h sel i b wait test
  have used := Matrix.Progress.sample wait test
  rw [h.cta] at used
  have answer : ∀ {o z}, σ.H.X.MbWord ∅ z ⟨1,by decide⟩ →
      σ.H.X.fp z=shared t.2.1.val o 8 →
      Soft.Testing σ v b i (shared v.2.1.val o 8) true → False := by
    intro o z word loc tried
    rw [←h.cta] at loc
    exact Matrix.Progress.answered (rnd.blocked v h.launch b wait) tried word loc (by rw [Finset.card_empty];rfl)
  cases sel
  · obtain ⟨z,word,loc,_⟩ := back_word R M hu used
    have none : traffic σ.H t.2.1.val (16+8*u)=∅ := by
      by_contra ne
      obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr ne
      have eq := R.owner.symm.trans M.owner
      rw [eq] at hw
      obtain ⟨q,j,raw,ev⟩ := (Back.sender M hu (traffic_iff.mp hw)).prior hu
      rw [←eq] at ev
      exact no_wait U hu top ev
    rw [none] at word
    exact answer word loc test
  obtain ⟨z,word,loc⟩ := q_blank U hu top used
  exact answer word loc test

theorem paid (rnd : σ.Round 1) (U : σ.H.Units) (ready : Ready σ R M)
    (hk : k<2*Soft.size B) (returned : 4≤k → ∃ e, M.Gave (k-4) e) :
    Paid R k := payments rnd U ready (initial rnd U M) hk returned

theorem back (rnd : σ.Round 1) (U : σ.H.Units) (R : Runner σ.H B t) (M : Reader σ.H B l)
    (last : ∃ e, M.Gave (2*Soft.size B-1) e) (ht : v.1.val=1) (eq : v.2.1.val=t.2.1.val)
    (hu : u<2) (wait : σ.Waiting v b)
    (test : Soft.Testing σ v b i (shared v.2.1.val (16+8*u) 8) false) : False := by
  have used := Matrix.Progress.sample wait test
  rw [eq] at used
  obtain ⟨z,word,loc,one⟩ := back_word R M hu used
  rw [←eq] at loc
  obtain ⟨_,last⟩ := last
  obtain ⟨w,hw⟩ := Back.sent U hu last
  rw [←(R.owner.symm.trans M.owner)] at hw
  apply Matrix.Progress.answered (rnd.blocked v ht b wait) test word loc
  have le := Finset.card_pos.mpr
    (show (traffic σ.H t.2.1.val (16+8*u)).Nonempty from ⟨w,traffic_iff.mpr hw⟩)
  rw [show (traffic σ.H t.2.1.val (16+8*u)).card=1 by omega]
  rfl

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.paid

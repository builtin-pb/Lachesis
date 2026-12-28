import Kernels.FA4SplitContext.InputPhaseCommon
import Kernels.FA4SplitContext.CorrQueryBook
import Kernels.FA4SplitContext.OverlayDrain

/-! # The Q drain witnesses the phase read by the rearm

A read from the update after the drain is excluded by execution precedence.
Every other update of that word reads phase zero, so the successful parity
wait must have seen precisely phase one. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Window
open Front Flow Prepare Exec Classical
open Corr.Fix (Block)
open Corr.Fix.Overlay
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {x o j k i n m s d : Nat} {e w z : H.E} {r : Record}

variable {A : Finset H.E} {rd : H.E → Nat}
  (T : H.X.TxWord A z ⟨1,by decide⟩ (Query.count H) (Query.delta H) rd)

include T

private theorem tx_changed (he : e ∈ A) : H.X.wv e ≠ H.X.rv e := by
  have rv := (T.state H.ok e he).1
  obtain ⟨ne,_,wv⟩ := T.wv_eq H.ok he rv
  rw [wv,rv]
  split
  · intro eq
    have := (MbState.mk.inj (Val.mbar.inj eq)).2.1
    omega
  intro eq
  have d := (MbState.mk.inj (Val.mbar.inj eq)).2.2.2
  rw [Finset.sum_insert ne] at d
  have : Query.delta H e ≠ 0 := by unfold Query.delta;omega
  exact this (add_right_cancel (d.trans (zero_add _).symm))

private theorem no_reset {q : H.E} (he : e ∈ A) (hb : w ∈ A)
    (all : ∀ l, H.X.In q l → H.X.rf w l q) :
    ¬∃ s l f, H.X.rf s l q ∧ ¬H.X.Reads f ∧ H.X.co s f ∧ H.X.co f e := by
  rintro ⟨s,l,f,rf,blank,left,right⟩
  obtain rfl := H.ok.wf.rf_unique _ _ _ _ rf (all l (H.ok.wf.rf_wf _ _ _ rf).2.2.2)
  obtain ⟨wr,_,l',hit,onE⟩ := H.ok.wf.co_wf _ _ right
  obtain ⟨rd,wr',ni,same,_⟩ := T.arr _ hb
  rcases T.writes _ wr ⟨l',hit,((T.arr _ he).2.2.2.1 l').mp onE⟩ with init|rfl|mem
  · obtain ⟨_,_,u,us,uf⟩ := H.ok.wf.co_wf _ _ left
    exact H.ok.co_cycle left (H.ok.wf.co_init _ _ init wr' ⟨u,uf,us⟩
      (by rintro rfl; exact H.ok.wf.co_irrefl _ left))
  · exact H.ok.co_cycle left (H.ok.co_of_cause wr wr' ⟨l',hit,(same l').mpr hit⟩
      (by rintro rfl;exact blank rd) (T.first _ rd same ni))
  exact blank (T.arr _ mem).1

theorem tx_valid (h : Low.Sender H x o e) (he : e ∈ A)
    (later : 1 ≤ rd e → rd e=1 ∧ (∀ b ∈ A, b≠e → rd b=0) ∧
      ∃ q, ∃ t : S.Thread, ∃ n fp v,
        H.X.ev q=.own t (t,n) 1 (.acc ⟨fp,.read (.strong .acquire .cta) (.wait (.parity false)) v⟩) ∧
        H.X.SameFp q z ∧ H.X.po q e) : Valid H e := by
  refine ⟨changed h (tx_changed T he),?_⟩
  rw [(T.state H.ok e he).1]
  change 1 ≤ rd e → _
  intro pos
  obtain ⟨one,other,q,t,n,fp,v,ev,loc,po⟩ := later pos
  have ask : Ring2.Acquire H.X q (.parity false) := ⟨_,_,_,_,_,_,_,ev⟩
  have good := ask.returns H.ok
  have early : H.X.Before q e := .single (.inl (.inl ⟨.inl good.blocks,po,
    .inl (by rw [acq,acc?,ev];rfl)⟩))
  have yes := good.answers
  obtain ⟨_,_,_,_,init⟩ := T.init
  obtain ⟨l,hl⟩ := T.byte
  rcases LemSync.mb_src H.ok T.writes init T.first
      (fun a ha => (T.arr a ha).imp_right fun h => h.imp_right fun h => h.imp_right And.left)
      T.strong good.reads loc good.ni with hall|⟨b,hb,k,rf,hall⟩
  · rw [H.ok.rv_src good.reads hall ((loc l).mpr hl) (by rw [(LemSync.mb_init init).2.2];rfl),
      (LemSync.mb_init init).2.2] at yes
    contradiction
  have ne : b ≠ e := by
    rintro rfl
    exact H.ok.time.1 _ (early.tail (.inr (.inr ⟨k,rf⟩)))
  obtain ⟨_,_,wv⟩ := T.wv_eq H.ok hb (T.state H.ok b hb).1
  have value := (H.ok.rv_src good.reads hall ((loc l).mpr hl) (by rw [wv];rfl)).trans wv
  refine ⟨q,good.query _ rfl,fun l => (loc l).trans ((T.arr e he).2.2.2.1 l).symm,
    ?_,.inr early,no_reset T he hb hall⟩
  rw [one]
  rw [value,other b hb ne] at yes ⊢
  split_ifs at yes ⊢
  · rfl
  simp [Cond.eval] at yes

end Lachesis.FA4SplitContext.Tile.Input.Window
#print axioms Lachesis.FA4SplitContext.Tile.Input.Window.tx_valid

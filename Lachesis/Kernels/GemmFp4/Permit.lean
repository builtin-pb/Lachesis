import Kernels.GemmFp4.Pool

/-! # After a side gives up its permit no update can reallocate its columns -/
namespace Lachesis.GemmFp4
open Front Exec
set_option maxHeartbeats 2400000

theorem Edit.apply {o : Upd} (op : Edit o) (s t : TmemState) {i : Nat} (idx : i < 2) :
    ∃ a b, (o.eval (.tmem [s,t])).getD (.tmem [s,t]) = .tmem [a,b] ∧
      ((if i = 0 then s else t).cap = 0 ∨ o = .relinquish i → (if i = 0 then a else b).cap = 0) ∧
      (o = .dealloc i 0 16 ∨ ((if i = 0 then s else t).cap = 0 ∧ (if i = 0 then s else t).holds 0 16 = false) →
         (if i = 0 then a else b).holds 0 16 = false) := by
  have clear (z : TmemState) : ({z with sizes := z.sizes.set 0 0}).holds 0 16 = false := by
    simp only [TmemState.holds]
    cases z.sizes <;> rfl
  cases op with
  | take x =>
    simp only [Upd.eval,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq]
    split
    · refine ⟨_,_,rfl,?_,?_⟩ <;> simp only [reduceCtorEq,or_false,false_or] <;> split_ifs <;> omega
    exact ⟨_,_,rfl,fun h => h.resolve_right nofun,fun h => (h.resolve_left nofun).2⟩
  | quit j lt =>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
      refine ⟨_,_,rfl,?_,?_⟩ <;> simp [TmemState.holds]
  | free j lt =>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
      simp only [Upd.eval,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.any_some] <;>
      split <;> refine ⟨_,_,rfl,?_,?_⟩ <;>
      simp [clear,show 0 / unitCols = 0 by rfl] <;> simp_all

variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u i : Nat} {q f w : E}

theorem Pool.dropped (pool : Pool X u) (ad : X.Admitted) (idx : i < 2)
    (qw : X.Writes q) (qi : ¬X.IsInit q) (ql : X.In q (.alloc u 2)) (quit : X.upd? q = some (.relinquish i))
    (wr : X.Writes w) (at_ : X.In w (.alloc u 2)) (past : q = w ∨ X.co q w) :
    (X.wv w).obj ∧ (Cond.relinquished i).eval (X.wv w) = some true ∧
    ∀ f, X.Writes f → ¬X.IsInit f → X.In f (.alloc u 2) → X.upd? f = some (.dealloc i 0 16) →
      X.co q f → f = w ∨ X.co f w → (Cond.freed i 0 16).eval (X.wv w) = some true := by
  let P := fun w s t =>
    (q = w ∨ X.co q w → (if i = 0 then s else t : TmemState).cap = 0) ∧
    (∀ f, X.Writes f → ¬X.IsInit f → X.In f (.alloc u 2) → X.upd? f = some (.dealloc i 0 16) →
      X.co q f → f = w ∨ X.co f w → (if i = 0 then s else t : TmemState).holds 0 16 = false)
  suffices ∃ s t, X.wv w = .tmem [s,t] ∧ P w s t by
    obtain ⟨s,t,eq,cap,no⟩ := this
    rw [eq]
    refine ⟨rfl,?_,fun f fw fi fl upd co le => ?_⟩
    · have zero := cap past
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [Cond.eval] <;> exact zero
    have gone := no f fw fi fl upd co le
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp [Cond.eval] <;> exact gone
  apply pool.state ad P _ _ wr at_
  · intro z ini loc
    have first : ∀ e, X.Writes e → ¬X.IsInit e → X.In e (.alloc u 2) → ¬(e = z ∨ X.co e z) := by
      rintro e ew ei el (rfl|before)
      · exact ei ini
      exact ad.co_cycle (ad.wf.co_init z e ini ew ⟨_,loc,el⟩ fun eq => ei (eq ▸ ini)) before
    exact ⟨fun bad => (first q qw qi ql bad).elim,
      fun f fw fi fl _ _ bad => (first f fw fi fl bad).elim⟩
  intro z y zw zl zy yi yw yl prev o op upd s t ih
  obtain ⟨s',t',val,cap,clear⟩ := op.apply s t idx
  refine ⟨s',t',val,fun h => cap ?_,fun f fw fi fl free co earlier => clear ?_⟩
  · rcases h with rfl|before
    · exact .inr (Option.some.inj (upd.symm.trans quit))
    exact .inl (ih.1 (prev _ qi qw ql before))
  rcases earlier with rfl|before
  · exact .inl (Option.some.inj (upd.symm.trans free))
  have past' := ad.wf.co_trans _ _ _ co before ⟨_,ql,yl⟩
  exact .inr ⟨ih.1 (prev _ qi qw ql past'),ih.2 _ fw fi fl free co (prev _ fi fw fl before)⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Edit.apply

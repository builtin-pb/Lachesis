import Kernels.GemmFp4.GrantValue

/-! # Both halves of the allocator state in coherence order -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f q : E} {u : Nat} {t : Thread ℓ} {i : Nat}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
include a h hr hx ad


def Released (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (u i : Nat) (w : E) : Prop :=
  ∃ f, Frees X u i f ∧ (f = w ∨ X.co f w)

/-- A side's columns are still held until that leader has freed them. -/
def Balance (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (u i : Nat) (w : E) (s : TmemState) : Prop :=
  (Released X u i w → s.sizes = TmemState.init.sizes) ∧
  (¬Released X u i w → s.sizes = TmemState.init.sizes.set 0 16)

omit a h hr hx ad in
private theorem Balance.same {w z : E} {s t : TmemState}
    (bal : Balance X u i z s) (same : Released X u i w ↔ Released X u i z)
    (size : t.sizes = s.sizes) : Balance X u i w t := by
  rw [Balance,same,size]
  exact bal

omit a h hr hx ad in
private theorem cleared {s : TmemState} (sz : s.sizes = TmemState.init.sizes.set 0 16) :
    s.sizes.set 0 0 = TmemState.init.sizes := by rw [sz]; rfl

theorem released_after {z : E} (free : Frees X u i e) (co : X.co z e) : ¬Released X u i z := by
  rintro ⟨f,fr,prior⟩
  have eq := update_unique a h hr hx ad (u := u) (e := e) (f := f) (some i) free fr
  subst f
  rcases prior with rfl|p
  · exact ad.wf.co_irrefl _ co
  exact ad.co_cycle co p

theorem pool_balance (wr : X.Writes e) (mem : X.In e (.alloc u 2)) :
    ∃ s t, X.wv e = .tmem [s,t] ∧
      (X.IsInit e ∧ s = .init ∧ t = .init ∨ ¬X.IsInit e ∧ Balance X u 0 e s ∧ Balance X u 1 e t) := by
  let pool := (Window.full hx).pool_state h a hr ad u
  refine pool.state ad (fun w s t => X.IsInit w ∧ s = .init ∧ t = .init ∨
    ¬X.IsInit w ∧ Balance X u 0 w s ∧ Balance X u 1 w t)
    (fun z init _ => .inl ⟨init,rfl,rfl⟩) ?_ wr mem
  intro z w zw zm co hi ww wm near o edit up s t prev
  have chg : Change X u w := ⟨hi,ww,wm⟩
  have rel (i : Nat) : Released X u i w ↔ o = .dealloc i 0 16 ∨ Released X u i z := by
    constructor
    · rintro ⟨f,fr,rfl|pr⟩
      · exact .inl (Option.some.inj (up.symm.trans fr.2))
      exact .inr ⟨f,fr,near f fr.1.real fr.1.writes fr.1.mem pr⟩
    rintro (rfl|⟨f,fr,rfl|pr⟩)
    · exact ⟨w,⟨chg,up⟩,.inl rfl⟩
    · exact ⟨_,fr,.inr co⟩
    exact ⟨f,fr,.inr (ad.wf.co_trans _ _ _ pr co ⟨_,fr.1.mem,wm⟩)⟩
  have later (notTake : ∀ b, o ≠ .alloc b 16) :
      Balance X u 0 z s ∧ Balance X u 1 z t := by
    rcases prev with ⟨init,_⟩|⟨_,bal⟩
    swap
    · exact bal
    rcases pool_prior a h hr hx ad hi ww wm with ⟨b,take⟩|⟨g,b,real,gw,gm,_,gc⟩
    · exact (notTake b (Option.some.inj (up.symm.trans take))).elim
    rcases near g real gw gm gc with rfl|pr
    · exact (real init).elim
    exact (ad.co_cycle pr (ad.wf.co_init z g init gw ⟨_,zm,gm⟩ (by rintro rfl; contradiction))).elim
  cases edit with
  | take b =>
    have grant : Takes X u w := ⟨chg,b,up⟩
    have eq := (grant_value a h hr hx ad grant).2
    rw [up] at eq
    cases eq
    rcases prev with ⟨init,rfl,rfl⟩|⟨real,_⟩
    swap
    · exact (grant_minimal a h hr hx ad grant ⟨real,zw,zm⟩ co).elim
    have no (i) : ¬Released X u i w := by
      rintro ⟨f,fr,rfl|pr⟩
      · rw [fr.2] at up; cases up
      exact grant_minimal a h hr hx ad grant fr.1 pr
    let v : TmemState := ⟨TmemState.init.sizes.set 0 16,16⟩
    exact ⟨v,v,rfl,.inr ⟨hi,⟨fun p => (no 0 p).elim,fun _ => rfl⟩,⟨fun p => (no 1 p).elim,fun _ => rfl⟩⟩⟩
  | quit j lt =>
    obtain ⟨left,right⟩ := later (by simp)
    have same (i) : Released X u i w ↔ Released X u i z := by rw [rel]; simp
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
      refine ⟨_,_,rfl,.inr ⟨hi,left.same (same 0) rfl,right.same (same 1) rfl⟩⟩
  | free j lt =>
    obtain ⟨left,right⟩ := later (by simp)
    have now : Released X u j w := ⟨w,⟨chg,up⟩,.inl rfl⟩
    have notYet := released_after a h hr hx ad (u := u) (i := j) ⟨chg,up⟩ co
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · have same : Released X u 1 w ↔ Released X u 1 z := by rw [rel]; simp
      have held : s.holds 0 16 = true := by rw [TmemState.holds,left.2 notYet]; rfl
      simp only [Upd.eval,List.getElem?_cons_zero,Option.any_some,held,↓reduceIte]
      exact ⟨_,_,rfl,.inr ⟨hi,⟨fun _ => cleared (left.2 notYet),fun bad => (bad now).elim⟩,right.same same rfl⟩⟩
    have same : Released X u 0 w ↔ Released X u 0 z := by rw [rel]; simp
    have held : t.holds 0 16 = true := by rw [TmemState.holds,right.2 notYet]; rfl
    simp only [Upd.eval,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.any_some,held,↓reduceIte]
    exact ⟨_,_,rfl,.inr ⟨hi,left.same same rfl,⟨fun _ => cleared (right.2 notYet),fun bad => (bad now).elim⟩⟩⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.pool_balance

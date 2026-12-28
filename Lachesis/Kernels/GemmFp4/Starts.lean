import Kernels.GemmFp4.CellSafe

/-! # Event order at the boundary of a cluster -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u i n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))



theorem seen_before {I : Ids} {Y : Exec I E} (obs : Y.Obs e f) : Y.Before e f := by
  rcases obs with p|⟨p,_⟩ <;>
    exact Relation.TransGen.mono (fun _ _ h => .inr (.inr h.1.1)) _ _ p

theorem starts_after (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
    (hr : (ℓ.prog text.program).Runs runs) (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
    {k : Nat} {x : Ev Loc} (slot : (tape t (wins ℓ t))[m]? = some c) (late : heading 146 < c.spot)
    (ev : X.ev e = .own t (t,m) k x) (who : e = f ∨ X.issueOf f = some e)
    (near : u / 2 = pair t) : ∃ o, X.IsThread o ∧ X.ctaOf o = u ∧ X.Before o f := by
  have low := h.pair_lt t
  have count := h.ctas
  let s : Thread ℓ := (⟨u,by omega⟩,⟨0,by rw [h.threads]; decide⟩)
  have same : pair s = pair t := near
  obtain ⟨j,d,q,v,lt,_,_,wait⟩ := (Window.full hx).at_gate a h hr ad (fun _ => le_rfl)
    (issued_index hx ev).le slot late
  obtain ⟨nm,inj,_,named,_⟩ := id hx
  obtain ⟨o,_,_,_,_,_,arr,obs⟩ := (Window.full hx).round_seen a h hr ad named inj same wait
  have before : X.Before o e := (seen_before obs).tail (.inl (.inl
    ⟨.inl (by rw [blocks,acc?,wait]; rfl),hx.upTo.order wait ev (.inl lt),
      .inl (by rw [acq,acc?,wait]; rfl)⟩))
  refine ⟨o,⟨_,_,_,_,arr⟩,hx.own_cta arr,?_⟩
  rcases who with rfl|unit
  · exact before
  exact before.tail (.inl (.inr (.inl unit)))

end Lachesis.GemmFp4

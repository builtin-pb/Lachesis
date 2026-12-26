import Kernels.GemmFp4.Freed

/-! # An old read or fill comes before the next load -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec Stall
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {e f g w : E}
  {u k n m : Nat} {t : Thread ℓ} {c : Slot} {name : E → Name (Thread ℓ) Loc}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : (ℓ.prog text.program).Executes runs X) (ad : X.Admitted)
  (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
  (inj : Function.Injective name)

  {p p' : Spot} {N j q : Nat} {r r' : StepOut Loc}
  {t' : Thread ℓ} {N' q' m' o : Nat} {x y i i' s : E} {op : AsyncOp}
  (cover : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, name e = v)

theorem picks_one {v : Nat} (same : t.1.val = t'.1.val) (big : 4 ≤ v)
    (w : kind t = v) (w' : kind t' = v) (win : wins ℓ t) (win' : wins ℓ t') : t = t' := by
  have warp : t.2.val / 32 = t'.2.val / 32 := by
    unfold kind at w w'; split_ifs at w w' <;> omega
  rw [wins,decide_eq_true_eq,GemmFp4.elected,same,warp] at win
  rw [wins,decide_eq_true_eq,GemmFp4.elected] at win'
  exact Prod.ext (Fin.ext same) (Fin.ext (by omega))

theorem plain_issue (own : X.ev i = .own t (t,m) k (.issue .bulkMb)) : X.tcgen05 i = false := by rw [Exec.tcgen05,own]; rfl

include a h hr hx ad named inj cover
/-- **A read comes before every later fill.** -/
theorem Used.filled (U : Used X runs t' N' q' m' u o y i') (w4 : kind t' = 4) (r0 : rank t' = 0) (win : wins ℓ t')
    (F : Fill X runs name t N q m x i s) (w5 : kind t = 5) (lt : N < turns ℓ (pair t) * steps ℓ) (at_ : other t = u) (stage : N' % 5 = N % 5) (less : N' < N) : X.Cause y x := by
  obtain ⟨t₂,m₂,r₂,e,j,w,u₀,odd,z,g,D₂,⟨w4',r0',win'⟩,same,issue,sig,path,ev,wi⟩ := F.freed a h hr hx ad named inj cover w5 lt stage less
  have rl := rank_lt t
  have same' : pair t' = pair t := by rw [← U.near,← at_]; unfold other; omega
  have one : t' = t₂ := by
    have a := home_even r0; have b := home_even r0'
    exact picks_one (by omega) (by decide) w4 w4' win win'
  subst one
  obtain ⟨_,D⟩ := U.did
  obtain ⟨op,com,own⟩ := U.issue
  have before : X.po i' j := hx.upTo.order own issue (.inl (D.lt D₂ (step_lt (.inr ⟨rfl,(by decide : ∀ q ∈ feeds, q < 611) q' U.feed⟩))))
  have done : X.CompletedBy y e := Issued.reported ⟨U.unit,by rw [asyncOp,own]⟩ U.access.mem com before (by rw [asyncOp,issue]) (by rw [issueOf,sig])
  have near : X.ctaOf e = X.ctaOf w := by rw [signal_cta hx issue sig,hx.own_cta ev];rfl
  subst at_
  exact U.access.before F.access (fun e => U.reads (e ▸ F.writes.1)) (done.reach.path ((signal_heard sig ev near path).trans
    (path_plain wi (.inl (by rw [Exec.tcgen05,ev])) (plain_issue F.issue)))) F.unit

/-- **A fill comes before every later fill.** -/
theorem Fill.filled (F' : Fill X runs name t' N' q' m' y i' e) (w5' : kind t' = 5) (F : Fill X runs name t N q m x i s) (w5 : kind t = 5)
    (lt : N < turns ℓ (pair t) * steps ℓ) (at_ : other t' = other t) (stage : N' % 5 = N % 5) (less : N' < N) (ne : y ≠ x) : X.Cause y x := by
  obtain ⟨t₂,m₂,r₂,e₂,j,w,u₀,odd,z,g,D₂,lead,same,issue,sig,path,ev,wi⟩ := F.freed a h hr hx ad named inj cover w5 lt stage less
  have rl := rank_lt t; have rl' := rank_lt t'
  have both : pair t' = pair t ∧ rank t' = rank t := by unfold other at at_; omega
  have lt' : N' < turns ℓ (pair t₂) * steps ℓ := by rw [same]; omega
  obtain ⟨m₁,r₁,w₁,z₁,_,D₁,ev₁⟩ := D₂.gated a h hr hx ad (by decide) lead lt'
  have gates (p : Nat × Fence) (mem : p ∈ gates) := D₂.gate a h hr hx ad (by decide) lead lt' D₁ ev₁ mem
  have heard := F'.heard a h hr hx ad named inj w5' D₁ lead (same.trans both.1.symm) rfl le_rfl ev₁
  have near : X.ctaOf e₂ = X.ctaOf w := by rw [signal_cta hx issue sig,hx.own_cta ev];rfl
  have home := home_even lead.first; have own := own_eq t
  have clu {f : E} {k l : Nat} {b : Ev Loc} (hf : X.ev f = .own t₂ (t₂,k) l b) : X.cluOf f = X.cluOf w := by
    obtain ⟨_,_,_,_,_,_,clu,_⟩ := hx.upTo
    rw [cluOf,cluOf,hx.own_cta hf,hx.own_cta ev,clu]
    exact h.clu_same same
  have back {f : E} {k l : Nat} {b : Ev Loc} (hf : X.ev f = .own t₂ (t₂,k) l b) : X.ScopeIncludes w f := by
    rw [ScopeIncludes,scope?,acc?,ev]; exact (clu hf).symm
  have go {f : E} {k : Nat} {c : Fence} (hf : X.ev f = .own t₂ (t₂,k) 0 (.fence c)) (rel : X.rel f) (plain : X.tcgen05 f = false) (wf : X.po w₁ f)
      (fj : X.po f j) (out : X.ScopeIncludes f w) (all : X.IsRestrictedFence f → X.Restricts f y) : X.BaseCause y x :=
    relay F'.done (heard.trans (path_plain wf (.inl (by rw [Exec.tcgen05,ev₁])) plain))
      (signal_passed sig ev near path hf rel (by rw [asyncOp,issue]) (by decide) fj out (back hf)) ev all
      (path_plain wi (.inl (by rw [Exec.tcgen05,ev])) (plain_issue F.issue)) ⟨F.access.mem,F.unit⟩
  have base : X.BaseCause y x := by
    rcases (show rank t = 0 ∨ rank t = 1 by omega) with e0 | e0
    · obtain ⟨_,f,hf,wf,fi⟩ := gates (465,.thread .release .cta) (by decide)
      refine go hf (by rw [Exec.rel,hf]; rfl) (by rw [Exec.tcgen05,hf]) wf (fi _ _ _ issue) ?_ fun ⟨_,_,_,_,bad⟩ => by rw [hf] at bad; cases bad
      rw [ScopeIncludes,scope?,hf]
      change X.ctaOf f = X.ctaOf w
      rw [hx.own_cta hf,hx.own_cta ev]; exact (show t₂.1.val = t.1.val by omega)
    · obtain ⟨_,f,hf,wf,fi⟩ := gates (466,.restricted (.sharedCta false)) (by decide)
      refine go hf (by rw [Exec.rel,hf]; rfl) (by rw [Exec.tcgen05,hf]) wf (fi _ _ _ issue) (by rw [ScopeIncludes,scope?,hf]; exact clu hf) fun _ => ?_
      rw [Restricts,hf]
      refine ⟨.inr F'.writes.1,fun l hl => ?_⟩
      obtain ⟨_,_,rfl⟩ := F'.span l hl
      rw [(octet_home hx _ _).1,(octet_home hx _ _).2,hx.own_cta hf]
      exact ⟨rfl,show 2 * pair t' + (1 - rank t') = t₂.1.val by omega⟩
  exact .inl (base.one_proxy ne (F'.access.proxy.trans F.access.proxy.symm) (.inr (F'.access.home.trans (at_.trans F.access.home.symm))))

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Fill.filled

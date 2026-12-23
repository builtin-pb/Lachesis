import Proofs.Snapshot.Shared.Project.Election

/-! # Individual elections on issued traces -/

namespace Lachesis.Project.Trace
open Warp Flow Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {wins : Fin ℓ.nctas × Fin ℓ.nthreads → Bool}
  {x : Trace ((ℓ.prog d).env t) (runs t)} {i p dst pred' : Nat} {a : Src Nat}

theorem eligible (win : Elections ℓ d runs wins) (start : x.st 0 = ((ℓ.prog d).env t).start)
    (live : i ≤ (runs t).length) :
    ∃ n < 32, (x.st i).elected = none ∨ (x.st i).elected = some n := by
  induction i with
  | zero => rw [start]; exact ⟨0,by decide,.inl rfl⟩
  | succ i ih =>
    have row := List.getElem?_eq_getElem (show i < (runs t).length from live)
    have prev := ih (by omega)
    rcases x.step row with v|⟨_,_,past⟩
    · cases clean : (x.st (i+1)).fault with
      | true => rw [fault_state v clean]; exact prev
      | false =>
        obtain ⟨hf,g,o,site,facts⟩ := stepFacts v
        by_cases other : g.eval ((ℓ.prog d).env t) (x.st i) ≠ some true ∨ isElect o = false
        · rw [facts.elected clean other]
          exact prev
        push Not at other
        obtain ⟨dst,pred,mask,rfl⟩ : ∃ a b m, o = .elect a b m := by
          cases o <;> simp [isElect] at other ⊢
        obtain ⟨c,step⟩ := took site other.1 hf v
        obtain ⟨n,hn,choice,_⟩ := win row site step clean
        exact ⟨n,hn,.inr choice⟩
    rw [past.1]
    exact prev

theorem canElect (whole : ℓ.nthreads % 32 = 0) (win : Elections ℓ d runs wins)
    (start : x.st 0 = ((ℓ.prog d).env t).start)
    (site : d.body[p]? = some (none,.elect dst pred' a))
    (pc : (x.st i).pc = p) (live : i ≤ (runs t).length)
    (clean : (x.st i).fault = false)
    (mask : (x.st i).val ((ℓ.prog d).env t) a = some full) :
    Ready ((ℓ.prog d).env t) (x.st i) :=
  electReady whole (by rwa [pc]) mask clean (eligible win start live)

theorem elected (whole : ℓ.nthreads % 32 = 0) (win : Elections ℓ d runs wins)
    (start : x.st 0 = ((ℓ.prog d).env t).start)
    (site : d.body[p]? = some (none,.elect dst pred' a))
    (pc : (x.st i).pc = p) (live : i < (runs t).length)
    (clean : (x.st i).fault = false) (post : (x.st (i+1)).fault = false)
    (mask : (x.st i).val ((ℓ.prog d).env t) a = some full) :
    (x.st (i+1)).pc = (x.st i).pc+1 ∧
      (x.st (i+1)).regs pred' = some (wins t).toNat := by
  have ready := canElect whole win start site pc live.le clean mask
  have row := List.getElem?_eq_getElem live
  rw [← pc] at site
  have valid := ready.valid (x.step row)
  obtain ⟨ch,step⟩ := took site rfl clean valid
  obtain ⟨n,hn,_,_,regs⟩ := win row site step post
  obtain ⟨_,_,_,entry,facts⟩ := stepFacts valid
  cases entry.symm.trans site
  exact ⟨(Option.some.inj (facts.pc post)).symm,by rw [regs]; cases wins t <;> simp⟩

end Lachesis.Project.Trace

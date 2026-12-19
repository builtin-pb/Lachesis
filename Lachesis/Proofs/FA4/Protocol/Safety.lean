import Proofs.FA4.Protocol.Blocked

/-!
# The mbarrier and CTA barrier part of safety

`Context.flow`, `orders`, `data`, `no_overwrite`, `defined`, `nonlocal` and
`phases` apply to admitted executions. Here only the events performed in
the stall need form an admitted execution.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {D : E → Prop} {H : Exec (ids (Thread ℓ) Nat Nat Loc) {e // D e}} {rank : E → Nat} {q : E}

theorem Trace.responds (ht : Trace d f) (hm : Matrix.Trace d f) (hb : ℓ.nthreads = 512)
    (hx : (ℓ.prog d).Executes runs G) (hh : G.HangAt D) (hex : Ended d runs G D)
    (he : ElectedPrior f G D) (hr : Ranked f G rank) (hp : G.RestrictsTo D H)
    (ha : H.Admitted) (hq : G.WaitsAt D q) (hmin : ∀ q', G.WaitsAt D q' → rank q ≤ rank q')
    (hl : ∃ l, G.In q l ∧ ¬OffWord l) : G.AnswersLast H q := by
  obtain ⟨t,p,s,w,m,hl,hs,hwait⟩ := ht.pending hx.upTo hq.2.1 hl
  have least : Least d f G D rank q := ⟨ht,hx,hex,hh,hr,hq,hmin⟩
  have hc : Context d f H := ⟨hb,ht,.stall hx hh hp,ha⟩
  apply least.answers hp hc hm (hc.checked hm) he hl hs hwait
  rintro b m rfl
  exact protects (keys_range ℓ).1 (by rw [← hb]; exact t.2.isLt) hl

end Lachesis.FA4.Protocol

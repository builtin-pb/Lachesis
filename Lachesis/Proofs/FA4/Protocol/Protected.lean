import Proofs.FA4.Protocol.Home
import Proofs.Kit.ByLocation

/-! # Every access to one protocol location -/

namespace Lachesis.FA4.Protocol

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {l : Loc}

theorem Context.protected (h : Context d f G) (hm : Matrix.Trace d f) (hl : ¬OffWord l) :
    G.Protected l ((ℓ.prog d).Complete runs) where
  order hne _ _ hi hi' ha hb _ := h.orders hm hne hi hi' ha hb hl
  feed hr hi ho ha _ _ := (hl (h.data hr hi ho ha)).elim
  defined _ {_} _ _ ha := h.defined hm ha hl
  overwrite hc _ ho hw _ _ hb := hl (h.no_overwrite hm hc ho hw hb)
  nonlocal _ {_} _ _ _ _ := h.nonlocal hl
  lifetime _ {_} hr := (h.local_word hr.2.1 hl hr).elim
  owed _ _ {_} hw _ ha _ := h.owed hm hw ha hl

end Lachesis.FA4.Protocol

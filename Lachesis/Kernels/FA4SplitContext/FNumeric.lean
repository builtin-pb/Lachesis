import Kernels.FA4SplitContext.W15Word

/-! # Numeric cells and the data region of forward shared memory -/
namespace Lachesis.FA4SplitContext
open Front Exec
variable {S : Launches} {c : Call} {p f a : Launched}

open Dispatch (Record)
namespace Prepare
def Agrees (pc a : Nat) (r : Record) :=
  ∀ l o ins, (r.own[1]?).bind (·[0]?) = some (Ev.meet l o ins) →
    ∀ d : Fin 32, ins d = some ⟨pc,a⟩

end Prepare

/-- The warp agreed on the issuing instruction and address. The
completion order is needed only when using a load's returned words. -/
def AgreedLoad (H : History c S p f a) (d : H.E) : Prop :=
  ∃ t i r pc addr m ins, H.X.ev d = .own t (t,i) 0 (.issue .tcLd) ∧
    (H.runs t)[i]? = some r ∧ Prepare.Agrees pc addr r ∧
    ownAt H.runs t i 1 0 = some (.meet ((S.prog.env t).meet full m) ⟨pc,addr⟩ ins)

structure Numeric (H : History c S p f a) : Prop where
  shared : ∀ {t : S.Thread} {q k off n r v}, t.1.val=1 → 316 ≤ off →
    H.X.ev r = .own t q k (.acc ⟨Tile.shared t.2.1.val off n,.read .weak .ret v⟩) →
    ∃ x < 2^(8*n), v = .num x
  cell : ∀ {x row col y w v}, H.X.ev y = .unit w
    ⟨[(some 1,Loc.cell x row col)],.read .weak (.feed .tmem) v⟩ →
    AgreedLoad H w → ∃ z < 2^32, v = .num z

end Lachesis.FA4SplitContext

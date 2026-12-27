import Kernels.MoeDispatch.Combine.Choose
import Kernels.MoeDispatch.Combine.Announce
import Kernels.MoeDispatch.Combine.Select

/-! # The output pointer is fixed before any map reads -/

namespace Lachesis.Dispatch.Combine
open Front Flow

variable {C : Calls} {S : Launches} {t : S.Thread} {good : Record → Prop}
    {T : Track (S.prog.env t) good} {i j r m x u : Nat}

theorem advance_output (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hx : x < C.rows j r)
    (p : T.Walk i i 99 m (preserved x u (C.tensor j r 6)) []) :
    T.Walk i (i+3) Site.combineRows m (atCount (output C j r x) u) [] := by
  have small : x < 16384 := by
    have hs := H.contract.valid.step j (hj ▸ H.contract.bound t.1)
    have rank : r < 8 := hr ▸ Nat.mod_lt t.1.val (by decide)
    exact hx.trans_le ((hs.2.2.1 _ rank).trans (hs.2.1.trans H.contract.valid.room))
  have bound := (write_address H t hc hr hj hx (by decide : 0 < 896)).1
  have p := p.alu (ns:=[7168,x]) (w:=7168*x) h rfl rfl rfl rfl rfl
    (by rw [a_mul]; omega)
  have p := p.alu (ns:=[7168*x,2]) (w:=x*rowBytes) h rfl rfl rfl rfl rfl
    (by rw [mulWide32 _ (by omega) (by decide)]; unfold rowBytes; omega)
  have p := p.alu (ns:=[C.tensor j r 6,x*rowBytes]) (w:=output C j r x) h rfl rfl rfl rfl rfl
    (Nat.mod_eq_of_lt bound)
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Combine

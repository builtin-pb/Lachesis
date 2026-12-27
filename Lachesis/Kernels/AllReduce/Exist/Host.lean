import Kernels.AllReduce.Contract

/-! # The text, grid and block at a given index in the launch list -/

namespace Lachesis.AllReduce.Contract
open Front

variable {S : Launches} {C : Calls} (hc : Contract C S [text.program,normText.program])
  (κ : Fin S.launches.length)
include hc

theorem row_at : C.rows[κ.val / 16]? = some (C.rows.getD (κ.val / 16) 0) := by
  have len := hc.calls.2
  have h : κ.val / 16 < C.rows.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem bounds : 75 ≤ C.rows.getD (κ.val / 16) 0 ∧ C.rows.getD (κ.val / 16) 0 ≤ 2048 :=
  hc.rows _ (List.mem_of_getElem? (hc.row_at κ))

theorem pushing (hk : κ.val % 16 < 8) :
    S.launches[κ].d = text.program ∧
    Launch C κ.val (κ.val / 16) (κ.val % 8) (C.rows.getD (κ.val / 16) 0) S.launches[κ] ∧
    S.launches[κ].ℓ.grid = (C.rows.getD (κ.val / 16) 0, 7, 1) ∧ S.launches[κ].ℓ.block = (128, 1, 1) := by
  obtain ⟨g, hg, hd, hl, hs⟩ := hc.pushes _ _ (hc.row_at κ) (κ.val % 8) (by omega)
  have e : push (κ.val / 16) (κ.val % 8) = κ.val := by unfold push; omega
  rw [e, List.getElem?_eq_getElem κ.isLt] at hg
  rw [e] at hl
  cases hg
  exact ⟨(Option.some.inj hd).symm, hl, hs⟩

theorem norming (hk : 8 ≤ κ.val % 16) :
    S.launches[κ].d = normText.program ∧
    Launch C κ.val (κ.val / 16) (κ.val % 8) (C.rows.getD (κ.val / 16) 0) S.launches[κ] ∧
    S.launches[κ].ℓ.grid = (C.rows.getD (κ.val / 16) 0, 1, 1) ∧
    S.launches[κ].ℓ.block = (896, 1, 1) ∧ S.launches[κ].ℓ.dyn = 43008 := by
  obtain ⟨g, hg, hd, hl, hs⟩ := hc.norms _ _ (hc.row_at κ) (κ.val % 8) (by omega)
  have e : norm (κ.val / 16) (κ.val % 8) = κ.val := by unfold norm; omega
  rw [e, List.getElem?_eq_getElem κ.isLt] at hg
  rw [e] at hl
  cases hg
  exact ⟨(Option.some.inj hd).symm, hl, hs⟩

theorem call : Launch C κ.val (κ.val / 16) (κ.val % 8) (C.rows.getD (κ.val / 16) 0) S.launches[κ] := by
  rcases Nat.lt_or_ge (κ.val % 16) 8 with h|h
  · exact (hc.pushing κ h).2.1
  · exact (hc.norming κ h).2.1

end Lachesis.AllReduce.Contract

import Kernels.SparseAttention.GeometryRead
import Kernels.SparseAttention.Transfer
import Proofs.Kit.Events

/-! # From a Tensor Memory load item to the individual read events -/

namespace Lachesis.SparseAttention.Layout
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type}
  {X : Exec (ids (Thread k) Nat Nat Loc) E} {runs : Thread k → List Rec}
  {t : Thread k} {pc m n addr z : Nat} {ls : List Loc} {l : Loc} {x : Tree.Item}
  {ok : Told → Pick → Prop}

theorem read_event (exe : (k.prog d).Executes runs X)
    (hr : (runs t)[n]? = some x.recd)
    (effect : (Tree.tcRead t pc addr ls ok).effect m x.told x.pick x.recd)
    (hl : ls[z]? = some l) :
    ∃ rd u, X.ev u = .own t (t,n) 0 (.issue .tcLd) ∧
      X.ev rd = .unit u ⟨[l],.read .weak (.feed .tmem) (x.told.unit 0 z)⟩ := by
  simp only [Tree.tcRead,Tree.transfer] at effect
  have head : ownAt runs t n 0 0 = some (.issue .tcLd) := by
    simp only [ownAt,hr,Option.bind_some]
    rw [effect]
    rfl
  have access : (x.recd.unit[0]?).bind (·[z]?) =
      some ⟨[l],.read .weak (.feed .tmem) (x.told.unit 0 z)⟩ := by
    rw [effect]
    simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_map,List.getElem?_zipIdx,
      hl,Option.map_some,Nat.zero_add]
  obtain ⟨rd,u,⟨fp,op⟩,rdEv,uEv,_,eq⟩ := exe.unit_event hr access head
  obtain ⟨fpEq,opEq⟩ := Access.mk.inj eq
  dsimp only at fpEq opEq
  subst fp
  cases op <;> cases opEq
  exact ⟨rd,u,uEv,rdEv⟩

end Lachesis.SparseAttention.Layout

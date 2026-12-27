import Kernels.SparseAttention.CancelNames
import Kernels.SparseAttention.OutputProjection

/-! # A single scalar write or a single bulk copy at each output site -/

namespace Lachesis.SparseAttention.Output
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i : Nat} {w w' a : H.E} {r : Rec}

/-- The record can include a trailing failure. Its first stage and
the unit access positions are the same in either case. -/
inductive AtStore (H : History k d) (t : Thread k) (i : Nat) (r : Rec) (w : H.E) : Prop
  | scalar {fp : List Loc} {n : Nat}
      (ev : H.X.ev w = .own t (t,i) 0 (.acc ⟨fp,.write .weak n⟩))
      (first : r.own[0]? = some [.acc ⟨fp,.write .weak n⟩]) : AtStore H t i r w
  | bulk {issue rd : H.E} {src fp : List Loc} {v : Val}
      (head : H.X.ev issue = .own t (t,i) 0 (.issue .bulkGroup))
      (cp : H.X.ev w = .unit issue ⟨fp,.copy rd⟩)
      (first : r.own[0]? = some [.issue .bulkGroup])
      (unit : r.unit = (storeRec src fp v).unit) : AtStore H t i r w

private theorem one_copy {x y : Access Loc H.E .unit} {src fp : List Loc} {v : Val}
    (hw : H.X.ev w = .unit a x) (hw' : H.X.ev w' = .unit a y)
    (head : H.X.ev a = .own t (t,i) 0 (.issue .bulkGroup)) (hr : (H.runs t)[i]? = some r)
    (unit : r.unit = (storeRec src fp v).unit)
    (hx : x.op.writes = true) (hy : y.op.writes = true) : w = w' := by
  obtain ⟨name,hi,_,hn,_⟩ := H.graph
  obtain ⟨_,_,u,j,r₁,b,he,h1,h2,h3,h4⟩ := Prog.unit_name hn hw
  obtain ⟨_,_,u',j',r₂,b',he',h1',h2',h3',h4'⟩ := Prog.unit_name hn hw'
  obtain ⟨_,_,h0,h0',_⟩ := Prog.own_name hn head
  cases h0
  rw [h0'] at h3 h3'
  cases h3; cases h3'
  rw [hr] at h1 h1'
  cases h1; cases h1'
  have last {u j : Nat} {z : Access Loc H.E .unit} {b : Access Loc Nat .unit}
      (pos : (r.unit[u]?).bind (·[j]?) = some b)
      (rename : CLC.renamed (H := H) z b) (writes : z.op.writes = true) : j = 1 := by
    rw [rename.fp.2.1] at writes
    rw [unit] at pos
    rcases u with _ | u <;> rcases j with _ | _ | j <;> simp [storeRec] at pos
    all_goals subst b; first | rfl | cases writes
  obtain rfl := last h2 ⟨_,_,_,_,h4⟩ hx
  obtain rfl := last h2' ⟨_,_,_,_,h4'⟩ hy
  exact hi (he.trans he'.symm)

theorem AtStore.once (h : AtStore H t i r w) (h' : AtStore H t i r w')
    (hr : (H.runs t)[i]? = some r) : w = w' := by
  cases h with
  | scalar ev first =>
    cases h' with
    | scalar ev' _ => exact CLC.one_own ev ev' hr ⟨_,first⟩
    | bulk _ _ f _ => rw [first] at f; cases f
  | bulk head cp first unit =>
    cases h' with
    | scalar _ f => rw [first] at f; cases f
    | bulk head' cp' _ _ =>
      obtain rfl := CLC.one_own head head' hr ⟨_,first⟩
      exact one_copy cp cp' head hr unit rfl rfl

end Lachesis.SparseAttention.Output

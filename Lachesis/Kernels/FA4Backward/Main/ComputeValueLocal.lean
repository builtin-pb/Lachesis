import Kernels.FA4Backward.Main.ComputeValueBrackets
import Kernels.FA4Backward.Main.ComputeValueHearing

/-! # Ordering the local reads and writes of a tensor operand

Phase 0 (2 for dP) separates all readers of the low half from
all writers in that turn. Phase 4 separates those writers from
every transfer in a later turn. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Compute
open Load (statBook stat_exact)

set_option maxHeartbeats 1450000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {e f a : H.E} {t u : S.Thread}
  {k i j n m p s d r c x y g h : Nat} {pos : S.Thread → Nat → Nat} {b : Bool}
  {op : AsyncOp}

theorem Data.here (v : Data D H pos c r d e t n op) : H.Present t (pos t n) := by
  obtain ⟨_,ev,_⟩ := v.work
  exact ⟨_,_,_,ev⟩

theorem Data.incoming (v : Data D H pos c r d e t n op)
    (path : Load.Evidence D H pos)
    (after : H.X.ev f = .own t (t,pos t k) 0 (.fence .tcAfter))
    (lt : k < n) (early : H.X.BaseCause a f) : H.X.BaseCause a e := by
  obtain ⟨o,issue,effect⟩ := v.work
  have head : H.X.BasePath f o := CausalPo.base (.of
    (H.po after issue (.inl ((path.emb v.active).mono lt)))
    (.inl (by simp [tcgen05,after,issue,v.label.after.2.2.2])))
  exact early.path (head.trans (IssueEdge.base ⟨v.payload.1.1,effect⟩))

theorem read_then_write (path : Load.Evidence D H pos)
    (a : Data D H pos c r d e t (readAt D t i x 0) .tcLd)
    (z : Data D H pos c r d f u (writeAt D u j x h) .tcSt)
    (hw : 4 ≤ warp t ∧ warp t < 12) (wu : 4 ≤ warp u ∧ warp u < 12)
    (hi : i < work D t) (hj : j < work D u) (hh : h < 2)
    (same : block t = block u) (le : i ≤ j) : H.X.BaseCause e f := by
  obtain ⟨k,drain,eq⟩ := readDrain hw hi (g:=0) (by decide) x
  simp only [show (0:Nat) ≠ 1 by decide,and_false,ite_false] at eq
  obtain ⟨s,lt,late,entry⟩ := written_after wu hj hh x
  obtain ⟨_,after⟩ := fence path z.active z.here late entry
  have edge := via_three (k:=afterLoad x 0) path a.active z.active same hw wu hi hj
    (by unfold afterLoad; split <;> omega)
    (s:=afterLoad x 0) (by unfold afterLoad; split <;> omega)
    z.here (lt.trans late) (by unfold afterLoad; split <;> omega)
  exact z.incoming path after late
    (edge.published (b:=false) path a z.active drain (by omega) after lt)

theorem write_then_next (path : Load.Evidence D H pos)
    (a : Data D H pos c r d e t (writeAt D t i x g) .tcSt)
    (z : Data D H pos c r d f u n op)
    (hw : 4 ≤ warp t ∧ warp t < 12) (wu : 4 ≤ warp u ∧ warp u < 12)
    (hi : i < work D t) (hj : j < work D u) (hg : g < 2)
    (same : block t = block u) (lt : i < j)
    (early : (statBook D u).baseAt j+2 < n) : H.X.BaseCause e f := by
  have entry : (Main.actions D u)[(statBook D u).baseAt j+2]? = some Issuer.after :=
    (stat_exact D wu).get (i:=j) (x:=2) hj rfl
  obtain ⟨_,after⟩ := fence path z.active z.here early entry
  have before := (last_before_turn D u lt).trans_le
    (Nat.le_add_right ((statBook D u).baseAt j) 2)
  have turn := hi.trans_eq (work_eq D same)
  have edge := via_three (k:=4) (s:=4) path a.active z.active same hw wu hi turn
    (by decide) (by decide) z.here (before.trans early) le_rfl
  exact z.incoming path after early
    (edge.published (b:=true) path a z.active (storeDrain a.active hw hi hg x)
      (store_before_last D t i x) after before)

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.read_then_write
#print axioms Lachesis.Backward.Main.Tensor.write_then_next

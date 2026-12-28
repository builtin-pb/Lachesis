import Kernels.FA4Backward.Main.ComputeValueReceipt
import Kernels.FA4Backward.Main.LoadReadFloor
import Kernels.FA4Backward.Main.LoadReadIssue
import Kernels.FA4Backward.Main.LoadReadTag

/-! # Tensor-memory fence before every paired buffer return -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 1300000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e : H.E} {i : Nat} {u : Told} {z : Feed}

private theorem report_past (s : z.Ticket false D t (block t) i 0)
    (tile : z.localWord = false) :
    (mmaBook D t).pre.length+2 < z.sendAt false D t i 0 := by
  let B := mmaBook D t
  have start : B.baseAt 0 = B.pre.length := by simp [Book.baseAt,Book.page]
  have later (k : Nat) (hk : 0 < k) : B.pre.length+2 < B.baseAt k := by
    rw [← start]
    refine Book.apart B hk ?_
    change 2 < (Issuer.warm D t ++ [Issuer.waitAt t 320 0]).length
    exact (List.getElem?_eq_some_iff.mp
      (show (Issuer.warm D t ++ [Issuer.waitAt t 320 0])[2]? = some Issuer.after from rfl)).1
  have ne : z ≠ .kt := fun kt => Bool.noConfusion (s.kt kt).1
  unfold Feed.sendAt Feed.pageStart
  simp only [Feed.book,s.even tile,tile,Bool.false_eq_true,↓reduceIte]
  by_cases first : z.sectionNo (work D t) i = 0
  · have lt := s.turn
    have ii : i = 0 := by unfold Feed.sectionNo at first; split at first <;> omega
    rw [first]
    subst i
    cases z <;> try contradiction
    case qt =>
      simp only [Feed.sectionNo,↓reduceIte] at first
      omega
    all_goals
      simp only [Feed.send,Feed.sendBack,Feed.sendQ,Feed.usingTile,Book.baseAt,Issuer.warm,
        List.length_append,List.length_cons,List.length_nil,Bool.false_eq_true,↓reduceIte]
      omega
  exact lt_of_lt_of_le (later _ (Nat.pos_of_ne_zero first)) (Nat.le_add_right _ _)

theorem report_receipt (tickets : ∀ r < 2, z.Ticket false D t (block t+r) i 0)
    (tile : z.localWord = false)
    (emb : (schedule (Main.actions D) (finish D) t).Embedding H t (Main.actions D t) (pos t))
    (hr : (H.runs t)[pos t (z.sendAt false D t i 0)]? = some (reported t (z.ready+8) u))
    (place : AtIssue H t (pos t (z.sendAt false D t i 0)) e) (obj : H.X.obj e ∨ H.X.blocks e) :
    ∃ c, Receipt D H pos t (z.sendAt false D t i 0) e c (z.ready+8) (Arr D H pos) (Wait D H pos) := by
  have first := tickets 0 (by decide)
  have where_ := first.role
  simp only [Feed.roleOf,Feed.side,tile,Bool.false_eq_true,↓reduceIte] at where_
  refine Receipt.multicast first.active where_ (first.even tile) emb (report_past first tile) hr place obj ?_
  intro r rank o v own ev
  exact ⟨i,0,(tickets r rank).multicast tile rfl hr own ev⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.report_receipt

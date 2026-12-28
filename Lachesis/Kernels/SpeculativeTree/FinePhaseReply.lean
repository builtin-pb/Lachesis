import Kernels.SpeculativeTree.FinePhaseLater
import Kernels.SpeculativeTree.FineSlotReply

/-! # The answer to every word of a covered load -/

namespace Lachesis.SpeculativeTree.Fine
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {P : Plans H}
  {i v : Nat} {r : Record} {fp : List Location} {a : Val} {e : H.E}

theorem Answer.reply (G : Transfers H) (ok : Before P t (H.barIndex t i))
    (ht : t.1.val%3 = 2)
    (ans : Answer (calls (t.1.val/3)) t (P.atThread t ht).d.y (H.barIndex t i) fp v)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨fp,.read .weak .ret a⟩))
    (nb : ¬H.barAt t i) (nw : ∀ w, H.X.Writes w → ∀ k b, H.X.ev w ≠ .own t (t,i) k (.acc b))
    (cut : (P.atThread t ht).lane.cut = i)
    (plan : (i,r) ∈ ((P.atThread t ht).d.plan (calls (t.1.val/3)) t).events)
    (head : Ev.acc ⟨fp,.read .weak .ret (.num v)⟩ ∈ r.own.flatten) :
    a = .num v := by
  cases ans with
  | shared h =>
    exact ok.reply ht ev h (ok.later ht ev h nb nw cut plan head
      ⟨rfl,Bool.false_ne_true,.inr ⟨_,rfl⟩⟩)
  | minimum lo hi => exact ok.index_reply ht ev lo hi
  | @argument p j hp =>
    have small : S.launches[t.1].ℓ.arg j < 256^p.size := by
      rw [KLaunch.arg,List.getD_eq_getElem?_getD]
      cases h : S.launches[t.1].ℓ.args[j]? with
      | none => simp
      | some v =>
        exact (H.admits t.1).sizes p v
          (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hp,h⟩))
    rw [H.param_load hp ev]
    simp [Nat.field]
    exact Nat.mod_eq_of_lt small
  | metadata h => exact G.metadata ht ev h
  | coin => exact G.coin ht ev
  | plane h hs => exact G.plane ht ev h hs
  | token h hv => exact G.token ht ev h hv

end Lachesis.SpeculativeTree.Fine

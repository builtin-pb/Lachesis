import Kernels.MoeDispatch.Maps.Answers
import Kernels.MoeDispatch.Reads.Rows

/-! # Map reads and writes are ordered even for incomplete calls -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {route : Combine.Router}
    (D : H.Sends) (R : H.Ready) (A : Combine.Replay H route) {m b : Nat}
include D R A

theorem map_safe (tag : Area.atByte C.capacity m b = .maps) : ¬H.X.RaceAt (byte m b) := by
  rintro ⟨w,e,wr,mem,nw,ne,wl,el,diff,weak,ab,ba,_⟩
  cases D.by_area R tag wr nw wl with
  | @map t ht o _ _ y live rank lane which hy pos _ =>
    have hr : m < 8 := by omega
    have ho : MapBase C o := which.imp And.left And.left
    have hz : t.2.1.val < C.rows (t.1.val/48) m := by
      have := (H.kernel_dims t ht).1
      rw [rank] at this
      omega
    subst b
    have member {f : H.E} := D.entry (e:=f) R hr (row_bound (H:=H) (H.contract.bound t.1) hr hz) lane ho hy
    have a := member wr nw wl
    rcases mem with rd|we
    · cases D.load_by_area R A tag rd ne el with
      | @map s _ _ _ _ code here _ _ _ _ _ _ ev =>
        have p := a.order code here (e:=e) (by simp [thOf,ev])
          (by simp [Plain,tcgen05,issueOf,ev]) (proxy_own ev)
        exact (le_or_gt (H.X.launchAt w/48) (s.1.val/48)).elim (ab ∘ p.1) (ba ∘ p.2)
    have d := member we ne el
    rcases lt_trichotomy (H.X.launchAt w) (H.X.launchAt e) with lt|eq|gt
    · exact ab (a.cause d lt)
    · exact ne_of_conflict wr nw diff weak (a.same d lane ho eq)
    exact ba (d.cause a gt)

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.map_safe

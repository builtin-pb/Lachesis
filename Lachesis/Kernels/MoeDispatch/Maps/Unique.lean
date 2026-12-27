import Kernels.MoeDispatch.Maps.Line
import Kernels.MoeDispatch.Area.All
import Kernels.MoeDispatch.Send.Publish
import Kernels.MoeDispatch.Launch.Order

/-! # A lane owns its map entries for the duration of a call

The row and lane are recovered from the byte address, even on the
two sides of a change in the number of tokens. The stride between
the two maps depends only on capacity. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends)
    {e f : H.E} {r z u o b : Nat}

def Entry (r z u o : Nat) (e : H.E) : Prop :=
  ∃ t : S.Thread, ∃ ht, t.1.val%8=r ∧ t.2.1.val=z ∧ t.2.2.val=u ∧
    C.rows (t.1.val/48) r ≠ 0 ∧ D.Recorded t ht o e

theorem entry (R : H.Ready) (hr : r < 8) (hz : z < C.capacity) (hu : u < 8)
    (ho : MapBase C o) (hb : b < 4) (wr : H.X.Writes e) (ni : ¬H.X.IsInit e)
    (hit : H.X.In e (byte r (o+(32*z+4*u)+b))) : D.Entry r z u o e := by
  cases D.by_area R (Area.at_map hr ho hz hu hb) wr ni hit with
  | @map t ht off v i y live rank lane which hy pos ev =>
    have row := (H.kernel_dims t ht).1
    rw [rank] at row
    have bound := H.contract.valid.step _ (H.contract.bound t.1)
    have cap : t.2.1.val < C.capacity := by
      have := bound.2.2.1 r hr
      omega
    have eq : o=off ∧ t.2.1.val=z ∧ t.2.2.val=u := by
      have := At.ranks_le C.capacity
      rcases ho with h|h <;> rcases which with ⟨a,-,-⟩|⟨a,-,-⟩ <;> omega
    obtain ⟨rfl,block,lid⟩ := eq
    refine ⟨t,ht,rank,block,lid,live,?_⟩
    unfold Recorded
    simp only [Send.Plan.line, Send.Plan.mapped, rank]
    rcases which with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · simpa only [↓reduceIte] using ev
    · simpa only [H.contract.valid.different,↓reduceIte] using ev

namespace Entry
variable {D : H.Sends} (a : D.Entry r z u o e) (d : D.Entry r z u o f)
include a

theorem idx : H.X.launchAt e%8=r ∧ H.X.launchAt e/8%6=1 := by
  obtain ⟨t,hk,rank,-,-,-,ev⟩ := a
  rw [H.own_launch ev]
  exact ⟨rank,hk⟩

theorem thread : ∃ t : S.Thread, H.X.thOf e = some t ∧ H.X.launchAt e = t.1.val ∧
    H.X.Plain e ∧ H.X.proxy e = .generic := by
  obtain ⟨t,hk,-,-,-,-,ev⟩ := a
  unfold Recorded at ev
  exact ⟨t,by simp [thOf,ev],H.own_launch ev,by simp [Plain,tcgen05,issueOf,ev],proxy_own ev⟩

include d
theorem same (hu : u < 8) (ho : MapBase C o) (eq : H.X.launchAt e=H.X.launchAt f) : e=f := by
  obtain ⟨t,ht,rfl,rfl,rfl,live,ev⟩ := a
  obtain ⟨w,hw,-,block,lane,-,fv⟩ := d
  rw [H.own_launch ev,H.own_launch fv] at eq
  obtain rfl := thread_ext eq.symm block lane
  exact Prefix.same_event (D.aligned _ ht) ev fv ((D.plan _ ht).map_record_at live hu ho)

theorem cause (lt : H.X.launchAt e < H.X.launchAt f) : H.X.Cause e f := by
  have i := a.idx
  have j := d.idx
  obtain ⟨t,h,ht,-⟩ := a.thread
  obtain ⟨w,k,hw,p,g⟩ := d.thread
  exact H.stream_cause h k (by omega) (by omega) (.inl (by omega)) p g

end Entry
end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.Entry.same

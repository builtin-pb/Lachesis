import Kernels.MoeDispatch.Maps.Unique
import Kernels.MoeDispatch.Maps.Route
import Kernels.MoeDispatch.Launch.Writer
import Kernels.MoeDispatch.Launch.Latest
import Kernels.MoeDispatch.Area.Input
import Kernels.MoeDispatch.Area.Control

/-! # Evidence of the map store in a completed dispatch launch -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends) (R : H.Ready)
    {j r z u o : Nat}

structure Mapping (D : H.Sends) (j r z u o : Nat) (e : H.E) : Prop where
  entry : D.Entry r z u o e
  which : H.X.launchAt e = Dispatch.launch j 1 r
  small : H.field j r z u o < 2^32
  store : ∃ t : S.Thread, ∃ i, H.X.ev e = .own t (t,i) 0
    (.acc ⟨heapBytes t.1.val r (o+(32*z+4*u)) 4,.write .weak (H.field j r z u o)⟩)

include D R in
theorem mapping (hj : j < C.count) (hr : r < 8) (hz : z < C.rows j r)
    (hu : u < 8) (ho : MapBase C o)
    (exits : ∀ t : S.Thread, t.1.val = Dispatch.launch j 1 r → ∃ q k e, H.X.ev e = .own t q k .exit) :
    ∃ e, D.Mapping j r z u o e := by
  obtain ⟨t,idx,block,lane⟩ := H.contract.lane hj (s:=1) (by decide) hr (x:=z) (u:=u)
    (by change z < max (C.rows j r) 1; omega) (by change u < 256; omega)
  have hk : t.1.val/8%6 = 1 := by unfold Dispatch.launch at idx; omega
  have call : t.1.val/48 = j := by unfold Dispatch.launch at idx; omega
  have rank : t.1.val%8 = r := by unfold Dispatch.launch at idx; omega
  have live : C.rows (t.1.val/48) (t.1.val%8) ≠ 0 := by rw [call,rank]; omega
  obtain ⟨e,ev⟩ := D.recorded hk live (lane ▸ hu) ho (exits t idx)
  obtain ⟨eq,lt⟩ := (D.counters R).written (D.ids R) live (lane ▸ hu) ev
  refine ⟨e,⟨t,hk,rank,block,lane,by rwa [← rank],ev⟩,(H.own_launch ev).trans idx,?_,?_⟩
  · rwa [call,rank,block,lane] at lt
  unfold Recorded at ev
  dsimp only at ev
  rw [eq] at ev
  rw [← call,← rank,← block,← lane]
  exact ⟨t,_,ev⟩

include H in
theorem row_bound (hj : j < C.count) (hr : r < 8) (hz : z < C.rows j r) :
    z < C.capacity := by
  obtain ⟨_,cap,dim,_⟩ := H.contract.valid.step j hj
  exact hz.trans_le ((dim _ hr).trans cap)

include D R in
theorem map_word (hj : j < C.count) (hr : r < 8) (hz : z < C.rows j r)
    (hu : u < 8) (ho : MapBase C o)
    (exits : ∀ t : S.Thread, t.1.val = Dispatch.launch j 1 r → ∃ q k e, H.X.ev e = .own t q k .exit) :
    word H.X (Dispatch.launch j 1 r) r (o+(32*z+4*u)) (H.field j r z u o) := by
  obtain ⟨e,M⟩ := D.mapping R hj hr hz hu ho exits
  obtain ⟨t,i,ev⟩ := M.store
  refine ⟨?_,fun b hb => ⟨e,not_init_own ev,M.which,put_word hr hb ev⟩⟩
  intro b hb
  have put := put_word hr hb ev
  have a := M.which
  unfold Dispatch.launch at a ⊢
  refine ⟨e,put,.inr (by omega),H.latest_store put ?_⟩
  intro f wr ni hit bound
  have d := D.entry R hr (row_bound (H:=H) hj hr hz) hu ho hb wr ni hit
  have := d.idx
  rcases lt_or_ge (H.X.launchAt f) (H.X.launchAt e) with lt|le
  · exact .inr (d.cause M.entry lt)
  exact .inl (d.same M.entry hu ho (by omega))

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.map_word

import Kernels.MoeDispatch.Global
import Kernels.MoeDispatch.Bar.Events

/-! # From a byte of the execution back to a thread and an allocation -/

namespace Lachesis.Dispatch.History
open Front Exec
variable {S : Launches} {C : Calls} (H : History S C)
    {t : S.Thread} {q : S.Thread × Nat} {i k m b off n a : Nat} {e : H.E}
    {op : Op Empty .thread} {l : Location}

theorem global_event (ni : ¬H.X.IsInit e) (hit : H.X.In e l) (sp : H.X.space l = .global) :
    ∃ t i k, H.Global t i k e := by
  cases ev : H.X.ev e with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | unit f a =>
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    obtain ⟨u,n,d,p,r,x,_,hr,hx,-⟩ := Prog.unit_name hn ev
    rw [H.noUnits u n r hr] at hx
    simp at hx
  | own t q k y =>
    obtain ⟨i,j,rfl,_⟩ := H.own ev
    exact ⟨t,i,k,⟨y,ev⟩,l,hit,sp⟩

theorem byte_event (ni : ¬H.X.IsInit e) (hit : H.X.In e (byte m b)) :
    ∃ t i k, H.Global t i k e :=
  H.global_event ni hit (by rw [H.graph.space]; rfl)

theorem buffer_fp (ev : H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val a off n,op⟩))
    (ha : a < 8) : H.X.fp e = globalBytes a off n :=
  H.heap_own ev (H.buffers_at t.1 ha).memory

theorem byte_of (fp : H.X.fp e = globalBytes a off n) (hit : H.X.In e (byte m b)) :
    m=a ∧ ∃ s < n, b=off+s := by
  rw [In,fp] at hit
  obtain ⟨s,hs,h⟩ := AllReduce.globalBytes.mem.mp hit
  have := Loc.heap.inj (Prod.mk.inj h).2
  exact ⟨this.1,s,hs,this.2⟩

theorem at_buffer (ev : H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val a off n,op⟩))
    (ha : a < 8) (hit : H.X.In e (byte m b)) : m=a ∧ ∃ s < n, b=off+s :=
  H.byte_of (H.buffer_fp ev ha) hit

theorem at_tensor {p : Nat} (ev : H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val (8+a) off n,op⟩))
    (hp : (C.tensors (t.1.val/48) (t.1.val%8) (t.1.val/8%6))[a]? = some p)
    (hit : H.X.In e (byte m b)) :
    m=localMem (t.1.val/48) (t.1.val%8) p ∧ ∃ s < n, b=off+s :=
  H.byte_of (H.heap_own ev (H.tensor_at t.1 hp).memory) hit

theorem on_heap (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val a off 4,op⟩)) :
    H.Global t i k e := by
  refine ⟨⟨_,ev⟩,byte (S.launches[t.1].memory a) off,?_,by rw [H.graph.space]; rfl⟩
  rw [In,H.heap_own ev rfl]
  exact AllReduce.globalBytes.mem.mpr ⟨0,by decide,rfl⟩

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.on_heap

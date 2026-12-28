import Kernels.MoeDispatch.Launch.Vector

/-! # Which thread wrote a byte of a vector

A byte fixes the word within an aligned sixteen-byte vector. Given
the thread and the record number, it then fixes the event name.
-/

namespace Lachesis.Dispatch.History
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {i k q base z : Nat} {e f : H.E}

/-- A store component covering byte z. -/
structure Writer (H : History S C) (t : S.Thread) (i q base z : Nat) (e : H.E) : Prop where
  path : ∃ allow, ∃ P : H.Prefix t allow, ∃ xs, P.Aligned ∧
    P.recd i = writeVec (heapVec t.1.val q base 4 4) .weak 4 xs
  store : ∃ b < 4, ∃ d < 4, ∃ v, z = base+4*b+d ∧
    H.X.ev e = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val q (base+4*b) 4,.write .weak v⟩)

namespace Writer

theorem of_hit {allow : Record → Prop} {P : H.Prefix t allow} {xs b v}
    (hq : q < 8) (pa : P.Aligned)
    (step : P.recd i = writeVec (heapVec t.1.val q base 4 4) .weak 4 xs)
    (hb : b < 4)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val q (base+4*b) 4,.write .weak v⟩))
    (hit : H.X.In e (byte q z)) : H.Writer t i q base z e := by
  rw [In,H.heap_own ev (H.buffers_at t.1 hq).memory] at hit
  obtain ⟨d,hd,h⟩ := AllReduce.globalBytes.mem.mp hit
  simp only [byte,Prod.mk.injEq,Loc.heap.injEq] at h
  exact ⟨⟨allow,P,xs,pa,step⟩,b,hb,d,hd,v,h.2.2,ev⟩

theorem span (h : H.Writer t i q base z e) : base ≤ z ∧ z < base+16 := by
  obtain ⟨_,hb,_,hd,_,pos,_⟩ := h.store
  omega

theorem once (h : H.Writer t i q base z e) (h' : H.Writer t i q base z f) : e = f := by
  obtain ⟨b,hb,d,hd,_,pos,he⟩ := h.store
  obtain ⟨c,hc,g,hg,_,pos',hf⟩ := h'.store
  obtain rfl : b = c := by omega
  obtain ⟨_,_,_,pa,step⟩ := h.path
  exact Prefix.once4 pa step he hf

end Writer

theorem put_word {b v} (hq : q < 8) (hb : b < 4)
    (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val q base 4,.write .weak v⟩)) :
    puts H.X e q (base+b) (bits v (8*b) 8) := by
  refine ⟨by simp [Writes,acc?,ev,Op.writes],b,?_,?_⟩
  · rw [H.heap_own ev (H.buffers_at t.1 hq).memory]
    exact AllReduce.globalBytes.get hb
  rw [wv,acc?,ev]
  rfl

end Lachesis.Dispatch.History

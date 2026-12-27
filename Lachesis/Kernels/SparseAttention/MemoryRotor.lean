import Kernels.SparseAttention.MemoryArrival

/-! # The noinc arrive-on following a rotary fill -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {r p I i j g c z n m o seat : Nat} {e u a w : H.E} {v : Val}

theorem Rope.stamp (a : Rope H c z e t n r p I j g) :
    Stamp H t (rotaryBlock p I j g) (time (I+j)+(if j=0 then 101 else 100)) := by
  unfold rotaryBlock
  split
  · subst j
    exact ⟨_,on_route a.visit,_,rfl,by simp only [MbOp.offset,Bank.Cell];omega,.rotaryStart a.warp⟩
  · exact ⟨_,on_route a.visit,_,rfl,by simp only [MbOp.offset,Bank.Cell];omega,.rotaryFree a.warp a.tile⟩

theorem Rope.ready (O : Order H) (F : Fences H) (a : Rope H c z e t n r p I j g) :
    Ready H c e (time (I+j)+136) := by
  constructor
  intro s hw same
  have eq : t.1 = s.1 := Fin.ext (a.cta.trans same.symm)
  have vis := a.visit
  rw [eq] at vis
  have cell : Bank.Cell 229536 := by unfold Bank.Cell; decide
  refine ⟨_,on_route vis,_,_,cell,.rotaryReady hw a.tile,fun _ => rfl,?_⟩
  intro l y v tick ey
  have give := Pulse.rotaryFull (z := (⟨r,p,I⟩ : Job)) a.warp a.tile
  obtain ⟨i,b,_,tag,index,pay⟩ := O.paid eq cell (on_route a.visit) give tick ey
  obtain ⟨R,hr,shape⟩ := F.reported a.warp tag
  have head {u : H.E} {x : Ev Loc} (h : H.X.ev u = .own t (t,i) 0 x) : x = .issue .cpArrive := by
    obtain ⟨_,l,ok,hx⟩ := H.own h
    cases ok
    rw [own_at hr,shape] at hx
    cases l <;> simp at hx
    exact hx.symm
  obtain ⟨u,hu,link⟩ := a.body.head
  have ni : n < i := by
    refine lt_of_le_of_ne (a.stamp.until O.clock a.prior tag cell (on_route a.visit) give
      (by dsimp; split <;> omega)) ?_
    rintro rfl
    cases head hu
  cases pay with
  | own h _ => cases head h
  | @signal x op upd _ h eb =>
    cases head h
    have sync := O.sync eq cell tag tick (.signal h eb) (by rw [rel,eb,acc?,eb];rfl) ey
    have done : H.X.CompletedBy e b := by
      refine ⟨a.body.payload.data.1,.inr ⟨u,.cpAsync,⟨link,by rw [asyncOp,hu]⟩,?_⟩⟩
      rw [TrackedByArm,eb]
      exact ⟨H.po hu h (.inl ni),.inr ⟨by rw [asyncOp,h],rfl⟩⟩
    exact done.reach.path (sync.base (by rintro ⟨_,_,_,_,h⟩;cases eb.symm.trans h)
      (not_restrictedFence_acc ey))

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Rope.ready

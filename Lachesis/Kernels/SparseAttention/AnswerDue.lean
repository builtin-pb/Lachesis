import Kernels.SparseAttention.AnswerSeat

namespace Lachesis.SparseAttention.CLC.Clock
open Front Progress Shield Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i n p : Nat} {b : Bool} {x y : Val}

theorem due (C : Clock H H.start) (past : H.Past t i)
    (tick : H.AtTick t i (.wait (offset b) n))
    (hr : (H.runs t)[i]? = some (waitRec t.1 (offset b) n x y)) :
    C.Due t i b n := by
  obtain ⟨r,m,l,hr',_,hit,hm,num⟩ := C.marked past tick
    (by cases b <;> simp [offset,MbOp.offset])
  have eq := Option.some.inj (hr'.symm.trans hr)
  cases b <;> simp only [offset] at eq num
  · cases hm with
    | wait ht =>
      simp [Numbered] at num
      subst n
      exact .wait hit
    | _ => cases eq
  · cases hm with
    | ready hw =>
      simp [Numbered] at num
      obtain rfl := num.1
      exact .ready hw hit
    | _ => cases eq

theorem filled (C : Clock H H.start)
    (done : Bank.Supplied H t (offset b) (n+1)) :
    (C.plan t.1).Filled b n := by
  intro p hp
  obtain ⟨u,j,hc,here,site⟩ := done p
    (.inl (by cases b <;> exact hp)) (by omega)
  obtain ⟨e,he⟩ := C.supplied here site
  exact ⟨e,u,j,congrArg Fin.val hc,he⟩

end Lachesis.SparseAttention.CLC.Clock


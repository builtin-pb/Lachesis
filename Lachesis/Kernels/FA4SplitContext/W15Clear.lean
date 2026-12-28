import Kernels.FA4SplitContext.W15Ring

/-! # No reading from a future store

The producer waited for every earlier return. In particular it waited
for this return, which follows the receiving lane's vector load even
when the next publication has not yet released the full word. -/

namespace Lachesis.FA4SplitContext.W15.Cycle
open Front Exec Classical
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched} {t u : S.Thread} {x i j k n m : Nat}
  {H : History c S p f a} {e w z q q' zF zE : H.E} {ord : S.Thread → Nat → Nat}
  {seq : Nat → Nat} {turn : Nat → Prop} {odd : Bool}

theorem earlier_take (P : Producer H t seq turn) (hi : turn i) (h : Taking H t i odd q)
    (le : n ≤ seq i) : ∃ j ≤ i, turn j ∧ seq j = n ∧ ∃ b w, Taking H t j b w := by
  induction i using Nat.strong_induction_on generalizing q odd with
  | ind i ih =>
    rcases le.eq_or_lt with eq|lt
    · exact ⟨i,le_rfl,hi,eq.symm,_,_,h⟩
    obtain ⟨j,lt',hj,b,w,prev,at_⟩ := P.earlier (n:=seq i - 1) hi h (by omega)
    obtain ⟨k,hk,tk,ord,wit⟩ := ih j lt' hj prev (by omega)
    exact ⟨k,hk.trans lt'.le,tk,ord,wit⟩

theorem later_arrival (hu : u.1.val = 1) (ux : u.2.1.val = x) (C : Consumer H u (ord u))
    (heard : Hearing H u i odd q) (he : e ∈ arrivals H x true)
    (l : member H e = lane u) (tag : useAt H x ord seq e = ord u i) :
    ∃ j, i+1 < j ∧ Giving H u j e := by
  obtain ⟨y,j,hy,yx,give,le,ne⟩ := receiver (ord:=ord) (seq:=seq) he
  obtain rfl := same_lane H hy hu (yx.trans ux.symm) (le.symm.trans l)
  obtain ⟨k,lt,b,v,prev,at_⟩ := C.wait give
  obtain rfl := C.unique prev heard (at_.trans (ne.symm.trans tag))
  obtain ⟨_,hp⟩ := prev
  obtain ⟨_,hq⟩ := heard
  rw [hp] at hq
  have eq := (Prod.mk.inj (Event.own.inj hq).2.1).2
  exact ⟨j,by omega,give⟩

theorem cleared (R : RingAt H t ord seq turn zF zE)
    (P : Producer H t seq turn) (C : Consumer H u (ord u))
    (hu : u.1.val = 1) (ux : u.2.1.val = t.2.1.val)
    (heard : Hearing H u i odd q) {b : Bool} (hm : turn m) (take : Taking H t m b q')
    (future : ord u i < seq m) (lt : m < j)
    {fp fp' : List Location} {v : Val} {value : Nat}
    (rd : H.X.ev e = .own u (u,i+1) 0 (.acc ⟨fp,.read .weak .ret v⟩))
    (wr : H.X.ev w = .own t (t,j) k (.acc ⟨fp',.write .weak value⟩)) : H.X.BasePath e w := by
  obtain ⟨n,le,active,tag,b',v,hv⟩ := earlier_take P hm take future
  have ready : taking H t seq turn () (ord u i+1) v := ⟨n,b',active,tag,hv⟩
  obtain ⟨a,ha,who,use⟩ := R.arrived_empty H.ok ready (lane u) le_rfl
  obtain ⟨r,after,_,ev⟩ := later_arrival hu ux C heard ha who use
  obtain ⟨_,vv⟩ := hv
  have past := CausalPo.ordinary (H.po rd ev (.inl after)) (by simp [tcgen05,rd]) (by simp [tcgen05,ev])
  have next := CausalPo.ordinary (H.po vv wr (.inl (le.trans_lt lt)))
    (by simp [tcgen05,vv]) (by simp [tcgen05,wr])
  exact R.free H.ok ha (k:=()) (by rw [use]; exact ready) past next

end Lachesis.FA4SplitContext.W15.Cycle

#print axioms Lachesis.FA4SplitContext.W15.Cycle.cleared

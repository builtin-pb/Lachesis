import Kernels.FA4Backward.Private
import Kernels.FA4Backward.Post.Bytes

/-! # Locating accesses in a prefix of any grid

A unit's CTA can be the destination, including a peer CTA. Every
shared byte of such a unit is still tagged with the issuer's launch.
For grids with no units, recover the exact action in the issuing
thread's log. The two vector rules select an element from either end:
from a read or write event to a bounded, aligned host byte range.
-/

namespace Lachesis.Backward
open Front Setup Script Exec
open AllReduce (readVec writeVec)

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {S : Launches} {D : Setup S} {H : History S} {e : H.E} {l : Place}
  {t : S.Thread} {x : Buffer} {a w n i k j : Nat} {op : Op Empty .thread}
  {q : S.Thread × Nat} {u : Told} {vs : List Nat} {y : Ev Place}

theorem History.issuer (H : History S) {e : H.E} (ni : ¬H.X.IsInit e) :
    ∃ t : S.Thread, H.X.thOf e = some t ∧ (H.X.ctaOf e).1 = t.1.val := by
  cases he : H.X.ev e with
  | init => exact (ni ⟨_,_,he⟩).elim
  | own t rr k a => exact ⟨t,by rw [thOf,he],by rw [H.graph.own_cta he]; rfl⟩
  | unit b y =>
    obtain ⟨_,_,_,hn,_,cta,_,_,home,_⟩ := H.graph
    obtain ⟨t,n,d,j,r,y',_,hr,hj,issuer,eq⟩ := Prog.unit_name hn he
    have valid := hn b
    rw [issuer,Prog.evAt] at valid
    obtain ⟨v,atV,_⟩ := Option.map_eq_some_iff.mp valid
    have atB := Prog.ev_own hn issuer atV
    have who : H.X.thOf e = some t := by simp only [thOf,he,atB]
    refine ⟨t,who,?_⟩
    simp only [ctaOf,he,who,cta,home]
    cases found : y.fp.find? (H.X.space · = .shared) with
    | none => rfl
    | some p =>
      obtain ⟨o,z⟩ := p
      have mem := List.mem_of_find?_eq_some found
      simp only [Lachesis.Access.mk.injEq] at eq
      rw [eq.1] at mem
      obtain ⟨us,hus,atJ⟩ := Option.bind_eq_some_iff.mp hj
      have tag := H.unit_launch (List.mem_of_getElem? hr) (List.mem_of_getElem? hus)
        (List.mem_of_getElem? atJ) mem
      subst o
      rfl

theorem History.thread_event (H : History S) {e : H.E} (who : H.X.thOf e = some t)
    (plain : H.X.IsThread e) :
    ∃ i k j y, H.X.ev e = .own t (t,i) k y ∧ ownAt H.runs t i k j = some y := by
  obtain ⟨v,rr,k,y,he⟩ := plain
  rw [thOf,he] at who
  obtain rfl : v = t := Option.some.inj who
  obtain ⟨i,j,rfl,hj⟩ := H.own he
  exact ⟨i,k,j,y,he,hj⟩

theorem Setup.Access.location (h : D.Access x a n)
    (he : H.X.ev e = .own t q j (.acc ⟨D.localBytes t a n,op⟩))
    (hi : H.X.In e l) :
    ∃ b < D.c.bytes x, ∃ loc, D.A.ℓ.allocLoc 1 (D.c.base x+b) = some loc ∧ l = (none,loc) := by
  obtain ⟨ls,bytes,_,_⟩ := h.bytes t (win:=.sp .global) (.inl rfl)
  rw [In,Post.Bytes.footprint bytes he] at hi
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
  obtain ⟨p,hp,loc⟩ := mapM_mem bytes z hz
  have small := List.mem_range.mp hp
  have lo := h.lo
  have up := h.hi
  refine ⟨a+p-D.c.base x,by omega,z,?_,rfl⟩
  rw [Nat.add_sub_of_le (by omega)]
  exact loc

theorem Setup.Access.load (h : D.Access x a (w*n))
    (hr : (H.runs t)[i]? = some (readVec (D.vector t a w n) .weak u))
    (hj : ownAt H.runs t i k j = some y) :
    k = 0 ∧ D.Access x (a+j*w) w ∧
      y = .acc ⟨D.localBytes t (a+j*w) w,.read .weak .ret (u.own j)⟩ := by
  cases k with
  | succ k => simp [ownAt,hr,readVec] at hj
  | zero =>
    have atJ := hj
    simp only [ownAt,hr,readVec,Option.bind_some,List.getElem?_cons_zero] at atJ
    have lt : j < n := by simpa [Setup.vector] using (List.getElem?_eq_some_iff.mp atJ).1
    exact ⟨rfl,h.part lt,Option.some.inj (hj.symm.trans (History.load hr lt))⟩

theorem Setup.Access.store (h : D.Access x a (w*n))
    (hr : (H.runs t)[i]? = some (writeVec (D.vector t a w n) .weak w vs))
    (hj : ownAt H.runs t i k j = some y) :
    k = 0 ∧ D.Access x (a+j*w) w ∧
      ∃ v, y = .acc ⟨D.localBytes t (a+j*w) w,.write .weak v⟩ := by
  cases k with
  | succ k => simp [ownAt,hr,writeVec] at hj
  | zero =>
    have atJ := hj
    simp only [ownAt,hr,writeVec,Option.bind_some,List.getElem?_cons_zero] at atJ
    have lt : j < n ∧ j < vs.length := by
      simpa [Setup.vector] using (List.getElem?_eq_some_iff.mp atJ).1
    exact ⟨rfl,h.part lt.1,_,Option.some.inj
      (hj.symm.trans (History.store hr lt.1 (List.getElem?_eq_getElem lt.2)))⟩

/-- An actual thread element of an ordinary global load or store. -/
def HeapEvent (D : Setup S) (H : History S) (e : H.E) (t : S.Thread)
    (inputs outputs : Buffer → Prop) : Prop :=
  ∃ x a n i, D.Access x a n ∧
    ((inputs x ∧ ∃ v, H.X.ev e = .own t (t,i) 0
        (.acc ⟨D.localBytes t a n,.read .weak .ret v⟩)) ∨
     (outputs x ∧ ∃ v, H.X.ev e = .own t (t,i) 0
        (.acc ⟨D.localBytes t a n,.write .weak v⟩)))

theorem HeapEvent.space {inputs outputs} (h : HeapEvent D H e t inputs outputs)
    (hi : H.X.In e l) : H.X.space l = .global := by
  obtain ⟨b,a,n,i,hb,⟨_,_,he⟩|⟨_,_,he⟩⟩ := h <;>
    obtain ⟨_,_,_,_,rfl⟩ := hb.location he hi <;> rw [H.graph.space] <;> rfl

theorem HeapEvent.location {inputs outputs} (h : HeapEvent D H e t inputs outputs)
    (hi : H.X.In e l) :
    ∃ b d, l = (none,Loc.heap b d) := by
  obtain ⟨x,a,n,i,hb,⟨_,_,he⟩|⟨_,_,he⟩⟩ := h <;>
    obtain ⟨_,_,loc,atL,rfl⟩ := hb.location he hi <;>
    obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte atL <;> exact ⟨_,_,rfl⟩

theorem HeapEvent.reader {inputs outputs} (h : HeapEvent D H e t inputs outputs)
    (no : ¬H.X.Writes e) :
    ∃ x a n i v, D.Access x a n ∧ inputs x ∧
      H.X.ev e = .own t (t,i) 0 (.acc ⟨D.localBytes t a n,.read .weak .ret v⟩) := by
  obtain ⟨x,a,n,i,hb,⟨hx,v,he⟩|⟨_,_,he⟩⟩ := h
  · exact ⟨x,a,n,i,v,hb,hx,he⟩
  exact (no (by rw [Writes,acc?,he]; rfl)).elim

theorem HeapEvent.writer {inputs outputs} (h : HeapEvent D H e t inputs outputs)
    (wr : H.X.Writes e) :
    ∃ x a n i v, D.Access x a n ∧ outputs x ∧
      H.X.ev e = .own t (t,i) 0 (.acc ⟨D.localBytes t a n,.write .weak v⟩) := by
  obtain ⟨x,a,n,i,hb,⟨_,_,he⟩|⟨hx,v,he⟩⟩ := h
  · simp [Writes,acc?,he,Op.writes] at wr
  exact ⟨x,a,n,i,v,hb,hx,he⟩

end Lachesis.Backward
#print axioms Lachesis.Backward.History.issuer
#print axioms Lachesis.Backward.Setup.Access.location
#print axioms Lachesis.Backward.Setup.Access.load
#print axioms Lachesis.Backward.Setup.Access.store

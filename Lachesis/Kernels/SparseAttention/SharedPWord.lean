import Kernels.SparseAttention.SharedPCheck
import Kernels.SparseAttention.MemoryUnit

/-! # A byte of a probability vector identifies the lane, vector, and word -/

namespace Lachesis.SparseAttention.Memory.Publication
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {c z i a b u v : Nat} {x y : H.E} {r : Rec}

def Vector (t : Thread k) (a : Nat) (f : Nat → Nat) : Tree :=
  Tree.store 4 ((List.range 4).map fun u => smBytesAt t.1 (Soft.prob t a+u*4) 4)
    ((List.range 4).map fun u => f (4*a+u)) .done

theorem owner (ht : wp t < 4) (hs : wp s < 4) (ha : a < 4) (hb : b < 4)
    (ca : t.1.val = c) (cb : s.1.val = c) (za : Soft.prob t a ≤ z) (za' : z < Soft.prob t a+16)
    (zb : Soft.prob s b ≤ z) (zb' : z < Soft.prob s b+16) :
    t = s ∧ a = b := by
  unfold Soft.prob Layout.p at za za' zb zb'
  unfold wp at *
  exact ⟨Prod.ext (Fin.ext (ca.trans cb.symm)) (Fin.ext (by omega)),by omega⟩

variable {f : Nat → Nat} {n : Nat} {fp : List Loc} {ev : Ev Loc}

private theorem word (rec_ : Effect none r (Vector t a f))
    (index : r.own[0]?.bind (·[n]?) = some ev) :
    n < 4 ∧ ev = .acc ⟨smBytesAt t.1 (Soft.prob t a+n*4) 4,.write .weak (f (4*a+n)%2^32)⟩ := by
  obtain ⟨_,_,_,_,rfl⟩ := rec_
  have lt : n < 4 := by
    obtain ⟨stage,hs,hz⟩ := Option.bind_eq_some_iff.mp index
    cases hs
    exact (List.getElem?_eq_some_iff.mp hz).1
  refine ⟨lt,?_⟩
  have hz : (((List.range 4).map fun u => smBytesAt t.1 (Soft.prob t a+u*4) 4).zip
      ((List.range 4).map fun u => f (4*a+u)))[n]? =
      some (smBytesAt t.1 (Soft.prob t a+n*4) 4,f (4*a+n)) := by
    rw [List.getElem?_zip_eq_some,List.getElem?_map,List.getElem?_map,List.getElem?_range lt]
    exact ⟨rfl,rfl⟩
  simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_map,hz,Option.map_some] at index
  exact (Option.some.inj index).symm

private theorem offset {w : H.E} {v : Nat}
    (hit : H.X.In w (sm c z))
    (ew : H.X.ev w = .own t (t,i) 0
      (.acc ⟨smBytesAt t.1 (Soft.prob t a+n*4) 4,.write .weak v⟩)) :
    t.1.val = c ∧ Soft.prob t a+n*4 ≤ z ∧ z < Soft.prob t a+n*4+4 := by
  have data : sm c z ∈ smBytesAt t.1 (Soft.prob t a+n*4) 4 := by
    simpa [Exec.In,Exec.fp,ew,Ev.fp] using hit
  obtain ⟨_,hy,eq⟩ := List.mem_map.mp data
  obtain ⟨_,ct,slot⟩ := Loc.byte.inj eq
  have := List.mem_range.mp hy
  exact ⟨(Prod.mk.inj (Option.some.inj ct)).1,by omega,by omega⟩

structure Word (H : History k d) (t : Thread k) (i c z a : Nat) (x : H.E) : Prop where
  cta : t.1.val = c
  min : Soft.prob t a ≤ z
  max : z < Soft.prob t a+16
  event : ∃ fp v, H.X.ev x = .own t (t,i) 0 (.acc ⟨fp,.write .weak v⟩)
  record : ∃ r, (H.runs t)[i]? = some r ∧ Four r ∧ Cursor.isStore r = true
  single : ∀ y e, H.X.In y (sm c z) → H.X.ev y = .own t (t,i) 0 e → x = y

theorem located (hit : H.X.In x (sm c z)) (rec_ : Effect none r (Vector t a f))
    (hr : (H.runs t)[i]? = some r) (ew : H.X.ev x = .own t (t,i) 0 ev) :
    Word H t i c z a x := by
  obtain ⟨_,inj,_,hn,_⟩ := H.graph
  obtain ⟨_,m,eq,nx,hx⟩ := Prog.own_name hn ew
  cases eq
  rw [own_at hr] at hx
  obtain ⟨lt,rfl⟩ := word rec_ hx
  obtain ⟨ct,low,high⟩ := offset hit ew
  refine ⟨ct,by omega,by omega,⟨_,_,ew⟩,⟨r,hr,?_,?_⟩,?_⟩
  · obtain ⟨_,_,_,_,rfl⟩ := rec_
    exact ⟨_,rfl,rfl,_,_,.head _⟩
  · obtain ⟨_,_,_,_,rfl⟩ := rec_
    rfl
  · intro y e hy ey
    obtain ⟨_,n,eq,ny,h⟩ := Prog.own_name hn ey
    cases eq
    rw [own_at hr] at h
    obtain ⟨_,rfl⟩ := word rec_ h
    obtain ⟨_,l,u⟩ := offset hy ey
    obtain rfl : m = n := by omega
    exact inj (nx.trans ny.symm)

theorem vector (hit : H.X.In x (sm c z)) (rec_ : Effect none r (Vector t a f))
    (hr : (H.runs t)[i]? = some r) (occ : Occurs H x t i r) : Word H t i c z a x := by
  cases occ with
  | @own p j u hx index =>
    have eq : p = 0 := by
      obtain ⟨_,_,_,_,rfl⟩ := rec_
      cases p with
      | zero => rfl
      | succ => simp at index
    subst p
    exact located hit rec_ hr hx
  | unit _ _ h _ =>
    obtain ⟨_,_,_,_,rfl⟩ := rec_
    simp at h

end Lachesis.SparseAttention.Memory.Publication
#print axioms Lachesis.SparseAttention.Memory.Publication.vector

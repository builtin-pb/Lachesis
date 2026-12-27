import Kernels.AllReduce.CountPosition
import Kernels.AllReduce.Ring.Thread

/-! # One increment per block and one rewrite per word

The execution's own event names are injective. The increment is the only event of its unit, the only unit of this step. For a vector store, the word address fixes the component. -/

namespace Lachesis.AllReduce.History.Control
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} (A : H.Control)
    {t : S.Thread} {i j r b : Nat} {x y : H.E}

variable {name : H.E → Name S.Thread Location}
    (valid : ∀ x, S.prog.evAt H.runs (name x) = some ((H.X.ev x).mapE name))

include valid A in
private theorem add_name {y v}
    (hn : 8 ≤ t.1.val%16) (lane : t.2.2.val = 0)
    (hy : H.X.ev y = .own t (t,entry t.1.val+52) 0 (.issue .elem))
    (hx : H.X.ev x = .unit y v) :
    name x = .unit t (entry t.1.val+52) 0 0 := by
  obtain ⟨s,p,u,k,rc,_,nx,hr,hu,ny,_⟩ := Prog.unit_name valid hx
  obtain ⟨q,l,eq,ey,_⟩ := Prog.own_name valid hy
  rw [ey] at ny
  cases ny
  obtain rfl : entry t.1.val+52 = p := (Prod.mk.inj eq).2
  have seen := (A.path t).seen (A.aligned t) hy
  have same := Option.some.inj (((A.path t).agree _ seen).symm.trans hr)
  obtain ⟨_,v,hv⟩ := (A.norm t hn).2.1 lane
  rw [← same,hv] at hu
  cases u <;> cases k <;> simp [countAdd] at hu
  exact nx

include A in
theorem add_once (hr : r < 8) (hx : H.Added r j b x) (hy : H.Added r j b y) : x = y := by
  obtain ⟨t,_,_,ht,hb,hu,ix,ex⟩ := hx
  obtain ⟨s,_,_,hs,ha,hv,iy,ey⟩ := hy
  have eq : s = t := thread_ext (hs.trans ht.symm) (ha.trans hb.symm) (hv.trans hu.symm)
  subst s
  have hn : 8 ≤ t.1.val%16 := by unfold AllReduce.norm at ht; omega
  obtain ⟨_,inj,_,h,_⟩ := H.graph
  exact inj ((A.add_name h hn hu ix ex).trans (A.add_name h hn hu iy ey).symm)

private theorem component {a d v : Nat} {xs : List Nat}
    (h : ((writeVec (heapVec a 8 d 4 4) .weak 4 xs).own[0]?).bind (·[j]?) =
      some (.acc ⟨heapBytes a 8 (4*i) 4,.write .weak v⟩)) : d + j*4 = 4*i := by
  simp only [writeVec,List.getElem?_cons_zero,Option.bind_some] at h
  obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem_map,List.getElem_zip] at eq
  simp only [heapVec,List.getElem_map,List.getElem_range] at eq
  have fp := congrArg (fun a => a.fp) (Ev.acc.inj eq)
  have head := congrArg (fun f => f[0]?) fp
  simpa [heapBytes] using head

include valid in
private theorem store_name {v} (hn : 8 ≤ t.1.val%16) (hc : t.2.1.val=0) (hu : t.2.2.val=0)
    (hi : i < 8)
    (hx : H.X.ev x = .own t (t,A.atStore t i) 0 (.acc ⟨heapBytes t.1.val 8 (4*i) 4,
      .write .weak v⟩)) :
    name x = .own t (A.atStore t i) 0 (i%4) := by
  obtain ⟨p,l,eq,nx,h⟩ := Prog.own_name valid hx
  obtain rfl : A.atStore t i = p := (Prod.mk.inj eq).2
  rw [ownAt,(A.path t).agree _ ((A.path t).seen (A.aligned t) hx)] at h
  have pos := A.positions hn hc hu
  have part : l = i%4 := by
    by_cases low : i < 4
    · rw [atStore,ite_eq_left low] at h
      change (((A.path t).recd (A.grid t+42)).own[0]?).bind (·[l]?) = _ at h
      rw [pos.low] at h
      have := component h
      omega
    · rw [atStore,ite_eq_right low] at h
      change (((A.path t).recd (A.grid t+47)).own[0]?).bind (·[l]?) = _ at h
      rw [pos.high] at h
      have := component h
      omega
  rwa [← part]

theorem store_once (hr : r < 8) (hx : A.Store r j i x) (hy : A.Store r j i y) : x = y := by
  obtain ⟨t,ht,hb,hu,hi,ex⟩ := hx
  obtain ⟨s,hs,ha,hv,_,ey⟩ := hy
  have eq : s = t := thread_ext (hs.trans ht.symm) (ha.trans hb.symm) (hv.trans hu.symm)
  subst s
  have hn : 8 ≤ t.1.val%16 := by unfold AllReduce.norm at ht; omega
  obtain ⟨_,inj,_,h,_⟩ := H.graph
  exact inj ((A.store_name h hn hb hu hi ex).trans (A.store_name h hn hb hu hi ey).symm)

end Lachesis.AllReduce.History.Control

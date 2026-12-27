import Kernels.MoeDispatch.Launch.Dims
import Kernels.MoeDispatch.Combine.Hit
import Kernels.MoeDispatch.Combine.Fold
import Kernels.MoeDispatch.Combine.Control

/-! # Global actions in the vector loops -/

namespace Lachesis.Dispatch.Combine
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {i k : Nat} {e : H.E} {r : Record} {q x a off : Nat}

private theorem only {xs : List (Ev Location)} (h : Hit H t i k e ⟨[xs],[]⟩) :
    k = 0 ∧ ∃ y ∈ xs, H.X.ev e = .own t (t,i) k y := by
  obtain ⟨st,y,hs,hy,ev,_⟩ := h
  cases k with
  | zero =>
    cases hs
    exact ⟨rfl,y,hy,ev⟩
  | succ k => simp at hs

theorem Hit.store {v : Nat → Nat} (h : Hit H t i k e (Combine.store t.1.val x a v)) :
    k = 0 ∧ ∃ w < 4, ∃ z,
      H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val 8 (x*rowBytes+16*a+w*4) 4,.write .weak z⟩) := by
  obtain ⟨stage,y,hy,ev⟩ := only h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
  obtain ⟨w,hw,he⟩ := List.mem_map.mp (List.of_mem_zip hp).1
  refine ⟨stage,w,List.mem_range.mp hw,p.2 % 2^32,?_⟩
  change H.X.ev e = .own t (t,i) k (.acc ⟨p.1,.write .weak (p.2 % 2^32)⟩) at ev
  rw [← he] at ev
  exact ev

theorem Hit.read {f : Told} (h : Hit H t i k e (readVec (heapVec t.1.val q off 4 4) .weak f)) :
    k = 0 ∧ ∃ w < 4, H.X.ev e = .own t (t,i) k
      (.acc ⟨heapBytes t.1.val q (off+w*4) 4,.read .weak .ret (f.own w)⟩) := by
  obtain ⟨stage,y,hy,ev⟩ := only h
  obtain ⟨⟨fp,w⟩,hp,rfl⟩ := List.mem_map.mp hy
  have member := List.mk_mem_zipIdx_iff_getElem?.mp hp
  have hw : w < 4 := by simpa [heapVec] using (List.getElem?_eq_some_iff.mp member).1
  simp only [heapVec,List.getElem?_map,List.getElem?_range hw,Option.map_some,Option.some.injEq] at member
  subst fp
  exact ⟨stage,w,hw,ev⟩

theorem loop_access {d : Rows} {vs : Nat → Vector} {st : Nat} {f : Bool}
    (hc : t.1.val/8%6 = 5) (hx : t.2.1.val < C.rows (t.1.val/48) (t.1.val%8))
    (hd : d.Valid (C.slots (t.1.val/48)))
    (bar : H.barAt t (barAt t.2.1.val t.2.2.val (entry t.1.val+14)))
    (later : barAt t.2.1.val t.2.2.val (entry t.1.val+14) < i)
    (hit : Hit H t i k e r)
    (mem : (i,r) ∈ activity t.1.val t.2.1.val C (t.1.val/48) (t.1.val%8)
      d t.2.2.val st vs f) : Access H t i k e := by
  simp only [activity,List.mem_append] at mem
  rcases mem with ((count|vectors')|trig)|exit
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp count)
    exact hit.shared.elim
  · obtain ⟨z,hz,step⟩ := List.mem_flatMap.mp vectors'
    have hv := (cover _ (H.combine_dims t hc).2 z).mp (List.mem_range.mp hz)
    rcases List.mem_append.mp step with pulls'|save
    · obtain ⟨m,hm,hread⟩ := List.mem_flatMap.mp pulls'
      obtain ⟨peer,ticket⟩ := hd.bounds _ (List.mem_range.mp hm)
      rcases List.mem_cons.mp hread with ptr|load
      · obtain ⟨_,rfl⟩ := Prod.mk.inj ptr
        exact hit.shared.elim
      obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp load)
      obtain ⟨stage,w,hw,ev⟩ := hit.read
      exact .pull peer ticket hv hw hx stage bar later ev
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp save)
      obtain ⟨stage,w,hw,y,ev⟩ := hit.store
      exact .output hv hw hx stage ev
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp trig)
    exact (hit.empty rfl).elim
  obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp exit)
  exact (hit.empty rfl).elim

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.loop_access

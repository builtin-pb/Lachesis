import Kernels.FA4Backward.Pre.SafeAux
import Kernels.FA4Backward.Pre.Unique

/-! # Every preprocessing access

Use the actual index in the successful part of the script for guarded
loads and stores. A disputed shuffle contributes only rendezvous traffic.
-/

namespace Lachesis.Backward.Pre
open Front Setup Script Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S} {e : H.E} {l : Place}
  {t : S.Thread} {i : Nat}

private theorem saved_live (hr : (program D t)[i]? = some .saved) : tid t < left D t := by
  by_contra no
  have mem := List.mem_of_getElem? hr
  simp only [program,ite_eq_right no,body,dotActions] at mem
  split_ifs at mem <;> simp [actions] at mem

open private indices from Kernels.FA4Backward.Pre.Workspace in
theorem Active.events (h : Active D t) (ok : H.Sound) (who : H.X.thOf e = some t)
    (hi : H.X.In e l) :
    Auxiliary H e l ∨ HeapEvent D H e t (fun x => x.input = true)
      (fun x => x = .dot ∨ x = .log₂ ∨ x = .accum .q) := by
  obtain ⟨i,k,j,y,he,atJ⟩ := H.thread_event who (h.isThread ok who)
  have entry := atJ
  obtain ⟨q,hr,hk⟩ := Option.bind_eq_some_iff.mp entry
  obtain ⟨st,hs,hy⟩ := Option.bind_eq_some_iff.mp hk
  have mem := List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hy⟩
  obtain ⟨_,seen⟩ := (uniform D ok).logged D (simulate h) h.launch
  rcases seen hr ⟨_,_,_,he⟩ with quiet|⟨a,m,form,path⟩
  · exact .inl (Auxiliary.quiet D quiet he mem hi)
  have reached (pass : (script D t).reply a m q) : ∃ p : Nat, (program D t)[p]? = some a := by
    obtain ⟨_,_,_,_,_,p,_,seq,_,line,_⟩ := path pass
    exact ⟨p,by rw [seq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp line).1,line]⟩
  obtain ⟨_,dots,logsAt,clears⟩ := indices h
  change Shape D t a m q at form
  cases a <;> simp only [Shape] at form
  case start | exit =>
    subst q
    simp [grid,exitRecord] at mem
    subst y
    simp [In,fp_own he,Ev.fp] at hi
  case signal =>
    obtain ⟨_,rfl⟩ := form
    simp [signal] at mem
    subst y
    simp [In,fp_own he,Ev.fp] at hi
  case shuffle =>
    obtain ⟨_,_,_,rfl⟩ := form
    exact .inl (Auxiliary.shuffle he mem hi)

  case saved =>
    obtain ⟨_,line⟩ := reached trivial
    obtain ⟨_,rfl⟩ := form
    have a := h.log_access (saved_live line)
    obtain ⟨rfl,part,rfl⟩ := a.load (w:=4) (n:=1) hr atJ
    exact .inr ⟨.lse,_,_,i,part,.inl ⟨rfl,_,he⟩⟩
  case input b v =>
    obtain ⟨hv,kind,_,rfl⟩ := form
    have input : b.input = true := by rcases kind with rfl|rfl <;> rfl
    obtain ⟨rfl,part,rfl⟩ := (h.slice_access kind hv).load (w:=4) (n:=4) hr atJ
    exact .inr ⟨b,_,_,i,part,.inl ⟨input,_,he⟩⟩
  case dot v =>
    obtain ⟨p,line⟩ := reached trivial
    obtain ⟨_,rfl⟩ := form
    have a := h.stat_access (.inl rfl) (h.part_lt (dots p v line).1)
    obtain ⟨rfl,part,_,rfl⟩ := a.store (w:=4) (n:=1) hr atJ
    exact .inr ⟨.dot,_,_,i,part,.inr ⟨.inl rfl,_,he⟩⟩
  case zero v =>
    obtain ⟨p,line⟩ := reached trivial
    subst q
    obtain ⟨rfl,part,_,rfl⟩ := (h.clear_access (clears p v line)).store (w:=8) (n:=2) hr atJ
    exact .inr ⟨.accum .q,_,_,i,part,.inr ⟨.inr (.inr rfl),_,he⟩⟩
  case stat =>
    obtain ⟨p,line⟩ := reached trivial
    obtain ⟨_,rfl⟩ := form
    have a := h.stat_access (.inr rfl) (logsAt p line).1
    obtain ⟨rfl,part,_,rfl⟩ := a.store (w:=4) (n:=1) hr atJ
    exact .inr ⟨.log₂,_,_,i,part,.inr ⟨.inr (.inl rfl),_,he⟩⟩

theorem global_event (D : Setup S) (ok : H.Sound) (k : (H.X.ctaOf e).1 = 0)
    (ni : ¬H.X.IsInit e) (hi : H.X.In e l) (sp : H.X.space l = .global) :
    ∃ t : S.Thread, Active D t ∧ HeapEvent D H e t (fun x => x.input = true)
      (fun x => x = .dot ∨ x = .log₂ ∨ x = .accum .q) := by
  obtain ⟨t,who,launch⟩ := H.issuer ni
  have h : Active D t := ⟨launch.symm.trans k⟩
  exact ⟨t,h,(h.events ok who hi).resolve_left fun aux => aux.not_global sp⟩

end Lachesis.Backward.Pre
#print axioms Lachesis.Backward.Pre.global_event

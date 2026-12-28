import Kernels.FA4Backward.Control
import Kernels.FA4Backward.Depart

/-! # An execution prefix covered by the script

A call uses a complete producer. The same lemma applies when only its
exit is known through a dependency, including in a restricted graph. -/

namespace Lachesis.Backward
open Front Exec Setup Warp Script Lachesis.Flow

variable {S : Launches} {H : History S} {t : S.Thread} {m i j n : Nat} {r : Record}
  {A : Type} {z : State} {p : Script A} {f : List A} {rs : List Record}

namespace Script

def Finished (p : Script A) (t : S.Thread) (rs : List Record) (f : List A) :=
  ∃ bs pos, p.finish bs ∧ p.Positions t 0 rs f bs.reverse pos

structure Traced (p : Script A) (t : S.Thread) (rs : List Record) (f : List A)
    (n : Nat) (z : State) : Prop where
  bound : rs.length < n
  path : ∃ k g bs, p.Reads t 0 f [] rs k g bs ∧ p.End t z k g bs []

theorem Traced.finished (h : p.Traced t rs f n z)
    (hx : ∀ r y, ¬Valid (S.prog.env t) z r y) : p.Finished t rs f := by
  obtain ⟨k,g,bs,path,tail⟩ := h.path
  cases tail with
  | more hv => obtain ⟨_,_,v⟩ := hv; exact (hx _ _ v).elim
  | exited _ hf =>
    obtain ⟨acts,log,pos,rfl,rfl,_,entries⟩ := path.positions
    exact ⟨_,pos,hf,by simpa using entries⟩

theorem Traced.clean (h : p.Traced t rs f n z) : ∀ r ∈ rs, r.fails = false := by
  obtain ⟨_,_,_,path,_⟩ := h.path
  exact path.passes

theorem Traced.record (h : p.Traced t rs f n z) (hr : r ∈ rs) :
    (Quiet t r ∧ Fields.Heard t r) ∨ ∃ a ∈ f, ∃ m, p.shape a m r ∧ p.reply a m r := by
  obtain ⟨_,_,_,path,_⟩ := h.path
  obtain ⟨acts,log,pos,rfl,_,_,entries⟩ := path.positions
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
  rcases entries.cover _ _ hi with q | ⟨j,hj,rfl⟩
  · exact .inl q
  obtain ⟨s,_,hs,h⟩ := entries.seen j _ (List.getElem?_eq_getElem hj)
  obtain rfl := Option.some.inj (hs.symm.trans hi)
  exact .inr ⟨_,List.mem_append_left _ (List.getElem_mem hj),_,h⟩

theorem trace (D : Setup S)
    (sim : Sim (S.prog.env t) (fun _ _ => True) (p.plan t) n (S.prog.env t).start (f,[]))
    (run : Issues (S.prog.env t) (S.prog.env t).start (H.runs t) z)
    (ok : ∀ i, H.Covered t i)
    (accept : ∀ ⦃a m r⦄ ⦃i : Nat⦄, (H.runs t)[i]? = some r → p.shape a m r → p.reply a m r) :
    p.Traced t (H.runs t) f n z := by
  obtain ⟨pre,post,k,g,cs,h,len,path,tail⟩ := follow sim run
  have pos : (H.runs t)[pre.length]? = post[0]? := by
    rw [h,List.getElem?_append_right le_rfl,Nat.sub_self]
  have empty : post = [] := by
    cases tail with
    | more | exited => rfl
    | field _ hn => exact (hn (Fields.heard H D pos (fun h => ok _ h))).elim
    | wrong hs hn => exact (hn (accept pos hs)).elim
  rw [empty,List.append_nil] at h
  rw [empty] at tail
  rw [h]
  exact ⟨len,_,_,_,path,tail⟩

end Script

namespace Slots
variable {program : S.Thread → Script A} {shape : S.Thread → Nat → Record → Prop} {κ : Nat}
  (D : Setup S) (u : Uniform program shape H κ) (ht : t.1.val = κ)
  (sim : Sim (S.prog.env t) (fun _ _ => True) ((program t).plan t) n (S.prog.env t).start (f,[]))
include D u ht sim

theorem Uniform.trace (run : Issues (S.prog.env t) (S.prog.env t).start (H.runs t) z)
    (ok : ∀ i, H.Covered t i) :
    (program t).Traced t (H.runs t) f n z :=
  Script.trace D sim run ok fun _ _ _ _ hr h => u.reply D ht hr (ok _) h

theorem Uniform.prefix (all : S.prog.Executes H.runs H.X) :
    ∃ z, (program t).Traced t (H.runs t) f n z := by
  obtain ⟨z,run⟩ := H.issued.1 t
  exact ⟨z,u.trace D ht sim run fun _ _ _ _ h => all.own_event h⟩

theorem Uniform.exit {e : H.E} {rr k} (he : H.X.ev e = .own t rr k .exit) :
    (program t).Finished t (H.runs t) f := by
  obtain ⟨z,run⟩ := H.issued.1 t
  obtain ⟨_,_,_,_,_,done⟩ := H.exit_pos D he
  exact (u.trace D ht sim run (H.covered_exit D he)).finished (done run).no_valid

theorem Uniform.complete (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs) :
    (program t).Finished t (H.runs t) f := by
  obtain ⟨z,run,done⟩ := hc.run (hc.not_cancels (History.no_cancel D)) t
  exact (u.trace D ht sim run.issues (fun _ _ _ _ h => all.own_event h)).finished done.no_valid

end Slots
end Lachesis.Backward
#print axioms Lachesis.Backward.Slots.Uniform.complete
#print axioms Lachesis.Backward.Slots.Uniform.exit

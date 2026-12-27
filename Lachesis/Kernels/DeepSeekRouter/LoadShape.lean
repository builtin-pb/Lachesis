import Kernels.DeepSeekRouter.Origin
import Kernels.DeepSeekRouter.Producer.Permit

/-! # A different choice of data cannot change a load's address

At a prefix boundary there are two records starting from the same
machine state. One is on the path and one in the execution. -/

namespace Lachesis.Router
open Front Warp

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread} {allow : Record → Prop}
  {s z w : Flow.State} {r : Record} {fp : List Location} {v : Val}

private theorem one_record {e : Env Reg Location} {sem : Strength Rd} {sp : Win}
    {k : Nat} {ds : List Reg} {a : Src Reg} {p q : Pick} {u y : Told}
    (h : Instr.step e s u p (.ld sem sp k ds a) = some (Producer.read fp v,z))
    (h' : Instr.step e s y q (.ld sem sp k ds a) = some (r,w)) :
    ∃ x, r = Producer.read fp x := by
  simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h h'
  obtain ⟨l,hl,ls,hs,hr,_⟩ := h
  obtain ⟨l',hl',ls',hs',rfl,_⟩ := h'
  obtain rfl := Option.some.inj (hl.symm.trans hl')
  obtain rfl := Option.some.inj (hs.symm.trans hs')
  simp only [Producer.read,StepOut.mk.injEq,List.cons.injEq,and_true] at hr
  cases le : ls.zipIdx with
  | nil => simp [le] at hr
  | cons x xs =>
    simp only [le,List.map_cons,List.cons.injEq,Ev.acc.injEq,Access.mk.injEq,Op.read.injEq,
      List.map_eq_nil_iff,true_and] at hr
    obtain ⟨⟨rfl,rfl,_⟩,rfl⟩ := hr
    exact ⟨_,rfl⟩

set_option maxHeartbeats 1200000 in
theorem read_shape (H : History g S A B)
    (h : Valid (S.prog.env t) s (Producer.read fp v) z)
    (h' : Valid (S.prog.env t) s r w) :
    ∃ x, r = Producer.read fp x := by
  obtain ⟨b,i,hl,st⟩ := stepFacts h
  rw [Valid,hl] at h h'
  rcases post_of_step h with ⟨hg,u,p,h⟩|⟨_,abs,_⟩
  case inr => cases abs
  obtain ⟨y,q,h'⟩ := h'
  simp only [step,hg,Option.bind_eq_bind,Option.bind_some,↓reduceIte] at h'
  have no : ¬i.mask.isSome := by
    intro yes
    obtain ⟨_,_,hm⟩ := st.fires hg yes
    obtain ⟨_,hs,hx⟩ := hm.mem
    cases List.mem_singleton.mp hs
    cases List.mem_singleton.mp hx
  rcases Meet.line H hl with hi|hi|hi
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi
    exact (no rfl).elim
  all_goals cases i <;> cases hi <;> try exact (no rfl).elim
  case ld.refl => exact one_record h h'
  case st.refl =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,_,_,eq,_⟩ := h
    simp only [Producer.read,StepOut.mk.injEq,List.cons.injEq,and_true] at eq
    have el := List.mem_singleton_self (Ev.acc (L:=Location) ⟨fp,.read .weak .ret v⟩)
    rw [← eq] at el
    obtain ⟨_,_,ff⟩ := List.mem_map.mp el
    cases ff
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    simp [Producer.read] at h

theorem History.Prefix.read_at {H : History g S A B} (P : H.Prefix t allow)
    (hr : (H.runs t)[P.cut]? = some (Producer.read fp v)) :
    ∃ x, P.recd P.cut = Producer.read fp x := by
  rcases P.boundary _ hr with eq|⟨z,h⟩
  · exact ⟨v,eq⟩
  exact read_shape H h (P.toTrack.valid (i := P.cut) ⟨_,_,h⟩)

end Lachesis.Router

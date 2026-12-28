import Kernels.FA4SplitContext.PrepareReach

/-! # The ordered records of a lane

Each visible record, up to and including a first unresolved reply,
has a unique position in the list of actions. In particular, an
earlier listed action has already issued and obtained its reply. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m n i j : Nat} {x y : Entry (Option Nat × Loc)} {z : State}
  {r : StepOut (Option Nat × Loc)} {es : List (Entry (Option Nat × Loc))}

set_option maxHeartbeats 1200000 in
private theorem pc_list (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) :
    (openTrace t c p).map Entry.pc = (trace t c p).map Entry.pc ∧
    ((trace t c p).map Entry.pc).Pairwise (· < ·) := by
  simp only [openTrace,trace,afterParams,throughIndex,params,zeros,fromQ,fromK,fetch,
      freeQ,freeK,request,loose,modified,effects,rounds,results,ending,increments,publication]
  split_ifs <;> simp only [List.map_append,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,par,pair,twins,read,exchange,offered,barrier,write,total,unknown,sending,
      anyTotal,anyStore,handed,last] <;> decide

theorem pc_order (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) :
    (trace t c p).Pairwise (fun x y => x.pc < y.pc) :=
  List.pairwise_map.mp (pc_list c p t).2

theorem open_order (c : FA4SplitContext.Call) (p : Launched) (t : S.Thread) :
    (openTrace t c p).Pairwise (fun x y => x.pc < y.pc) :=
  List.pairwise_map.mp (by rw [(pc_list c p t).1]; exact (pc_list c p t).2)

theorem pc_lt (order : es.Pairwise (fun x y => x.pc < y.pc))
    (hx : es[i]? = some x) (hy : es[j]? = some y) : i < j ↔ x.pc < y.pc := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hy
  constructor
  · intro h
    exact order.rel_get_of_lt (a:=⟨i,hi⟩) (b:=⟨j,hj⟩) h
  intro h
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact lt
  · exact (lt_irrefl _ h).elim
  · exact (h.not_ge (order.rel_get_of_lt (a:=⟨j,hj⟩) (b:=⟨i,hi⟩) gt).le).elim

variable {P : Segment (S.prog.env t) (S.prog.env t).start es (H.runs t) z n}

def Marks (P : Segment (S.prog.env t) (S.prog.env t).start es (H.runs t) z n)
    (i : Nat) (x : Entry (Option Nat × Loc)) : Prop :=
  ∃ j, es[j]? = some x ∧
    (j < P.done.length ∧ i = P.along.pos j ∨ j = P.done.length ∧ i = P.pre.length)

private theorem position_lt (h : j < P.done.length) : P.along.pos j < P.pre.length := by
  obtain ⟨_,_,small,_⟩ := action P (List.getElem?_eq_getElem h)
  exact small

theorem Marks.pc (h : Marks P i x) (g : Marks P j y)
    (order : es.Pairwise (fun x y => x.pc < y.pc)) : i < j ↔ x.pc < y.pc := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  rw [← pc_lt order ha hb]
  rcases h with ⟨lt,rfl⟩|⟨rfl,rfl⟩ <;> rcases g with ⟨lt',rfl⟩|⟨rfl,rfl⟩
  · exact P.along.strict.lt_iff_lt
  · exact iff_of_true (position_lt lt) lt
  · exact iff_of_false (position_lt lt').not_gt lt'.not_gt
  · simp

theorem Marks.prior (h : Marks P i x) (order : es.Pairwise (fun x y => x.pc < y.pc))
    (hy : y ∈ es) (lt : y.pc < x.pc) :
    ∃ j < i, Marks P j y ∧ ∃ r m, (H.runs t)[j]? = some r ∧ y.shape m r ∧ y.reply r := by
  obtain ⟨u,hu⟩ := List.mem_iff_getElem?.mp hy
  have small : u < P.done.length := by
    obtain ⟨v,hv,pre⟩ := h
    have uv := (pc_lt order hu hv).mpr lt
    omega
  have done : P.done[u]? = some y := by
    rw [P.script_eq,List.getElem?_append_left small] at hu
    exact hu
  obtain ⟨r,hr,_,shape,ok⟩ := action P done
  have g : Marks P (P.along.pos u) y := ⟨u,hu,.inl ⟨small,rfl⟩⟩
  exact ⟨_,(g.pc h order).mpr lt,g,r,_,hr,shape,ok⟩

theorem mark (P : Segment (S.prog.env t) (S.prog.env t).start es (H.runs t) z n)
    (at_ : (H.runs t)[i]? = some r) (effect : r ≠ ⟨[],[]⟩) (le : i ≤ P.pre.length) :
    ∃ x m, Marks P i x ∧ x ∈ es ∧ x.shape m r := by
  rcases le.eq_or_lt with rfl|lt
  · have ne : P.post ≠ [] := by
      intro eq
      simp only [P.steps_eq,eq,List.append_nil,List.getElem?_eq_none (Nat.le_refl _)] at at_
      contradiction
    obtain ⟨x,w,hx,hw,shape,_⟩ := P.cut ne
    cases Option.some.inj (hw.symm.trans at_)
    exact ⟨_,_,⟨_,hx,.inr ⟨rfl,rfl⟩⟩,List.mem_of_getElem? hx,shape⟩
  have pre : P.pre[i]? = some r := by
    rw [P.steps_eq,List.getElem?_append_left lt] at at_
    exact at_
  obtain ⟨j,x,hx,rfl⟩ := P.along.cover pre effect
  obtain ⟨w,hw,_,shape,_⟩ := action P hx
  cases Option.some.inj (hw.symm.trans at_)
  have small := (List.getElem?_eq_some_iff.mp hx).1
  have hx' : es[j]? = some x := by
    rw [P.script_eq,List.getElem?_append_left small]
    exact hx
  exact ⟨_,_,⟨j,hx',.inl ⟨small,rfl⟩⟩,List.mem_of_getElem? hx',shape⟩

theorem open_mark (F : Frame H) (ht : t.1.val = 0) (P : OpenPath H t z)
    {e : H.E} {k y} (ev : H.X.ev e = .own t (t,i) k y) (at_ : (H.runs t)[i]? = some r) :
    ∃ x m, Marks P i x ∧ x ∈ openTrace t c p ∧ x.shape m r := by
  refine mark P at_ ?_ ?_
  · obtain ⟨_,_,eq,ha⟩ := H.own ev
    cases eq
    rintro rfl
    simp [ownAt,at_] at ha
  by_contra! lt
  obtain ⟨w,hw,shape,no,vis⟩ := open_later F ht P ev lt
  exact no (reply F ht (address_selector F) hw (reported_bar shape) vis)

end Lachesis.FA4SplitContext.Prepare

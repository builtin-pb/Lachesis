import Kernels.FA4SplitContext.PreparePath
import Kernels.FA4SplitContext.PrepareArguments
import Kernels.FA4SplitContext.PrepareLaunch

/-! # Every parameter reply used to reach a later event is the host argument

The graph of a stall can omit events of an issued record. If a later
event of this thread is present, every event of this record is present
too, so both bytes of a paired field may be justified separately. -/

namespace Lachesis.FA4SplitContext
open Front Flow

namespace History
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} (H : History c S p f a)

def Visible (t : S.Thread) (i : Nat) (r : StepOut (Option Nat × Loc)) : Prop :=
  ∀ ⦃k j : Nat⦄ ⦃x : Ev (Option Nat × Loc)⦄, (r.own[k]?).bind (·[j]?) = some x → ∃ e, H.X.ev e = .own t (t,i) k x

theorem visible_before {t : S.Thread} {i n k y r} {e : H.E}
    (ev : H.X.ev e = .own t (t,n) k y) (lt : i < n) (at_ : (H.runs t)[i]? = some r) :
    H.Visible t i r := by
  intro q j z hz
  exact H.earlier ev (j:=j) (.inl lt) (by rw [ownAt,at_,Option.bind_some]; exact hz)

theorem Present.visible {t : S.Thread} (h : H.Present t) {i r}
    (at_ : (H.runs t)[i]? = some r) : H.Visible t i r := by
  intro k j x hx
  exact h (j:=j) (by rw [ownAt,at_,Option.bind_some]; exact hx)

/-- A matching record at this point leaves no choice about the reply. -/
def Forced (t : S.Thread) (x : Prepare.Entry (Option Nat × Loc)) : Prop :=
  ∀ ⦃i m r⦄, (H.runs t)[i]? = some r → x.shape m r → H.Visible t i r → x.reply r

end History
namespace Prepare
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a}

theorem forcePar (H : History c S p f a) (ht : t.1.val = 0)
    (pc j o n : Nat) (decl : scheduler.program.params[j]? = some (argVar scheduler.program j)) :
    H.Forced t (par t p pc j o n) := by
  rintro i m r _ ⟨v,rfl⟩ seen
  obtain ⟨e,ev⟩ := seen (k:=0) (j:=0) rfl
  have arg : S.launches[t.1].d.params[j]? = some (argVar scheduler.program j) := by
    rwa [first H ht,kernel H]
  have value := H.param_load arg ev
  rw [first H ht] at value
  rw [value]
  rfl

theorem forcePair (H : History c S p f a) (ht : t.1.val = 0)
    (pc j : Nat) (decl : scheduler.program.params[j]? = some (argVar scheduler.program j)) :
    H.Forced t (pair t p pc j) := by
  rintro i m r _ ⟨v,w,rfl⟩ seen
  obtain ⟨e,ev⟩ := seen (k:=0) (j:=0) rfl
  obtain ⟨d,ed⟩ := seen (k:=0) (j:=1) rfl
  have arg : S.launches[t.1].d.params[j]? = some (argVar scheduler.program j) := by
    rwa [first H ht,kernel H]
  have left := H.param_load arg ev
  have right := H.param_load arg ed
  rw [first H ht] at left right
  rw [left,right]
  rfl

set_option maxHeartbeats 800000 in
theorem forced_parameters (H : History c S p f a) (ht : t.1.val = 0)
    (x : Entry (Option Nat × Loc)) (hx : x ∈ params t p) : H.Forced t x := by
  simp only [params,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact forcePar H ht _ _ _ _ rfl | exact forcePair H ht _ _ rfl

abbrev Path (H : History c S p f a) (t : S.Thread) (z : State) :=
  Segment (S.prog.env t) (S.prog.env t).start (trace t c p) (H.runs t) z 118

theorem path (H : History c S p f a) (ht : t.1.val = 0) : ∃ z, Nonempty (Path H t z) := by
  obtain ⟨z,hi⟩ := H.issued.1 t
  exact ⟨z,segment (sim H ht) hi⟩

theorem Segment.cut {es : List (Entry (Option Nat × Loc))} {s z n}
    (P : Segment (S.prog.env t) s es (H.runs t) z n) (h : P.post ≠ []) :
    ∃ x r, es[P.done.length]? = some x ∧ (H.runs t)[P.pre.length]? = some r ∧
      x.shape (s.meets + meetings P.done) r ∧ ¬x.reply r := by
  rcases P.last with ⟨eq,_⟩ | ⟨_,x,xs,r,rs,qt,qr,shape,bad⟩
  · contradiction
  exact ⟨x,r,by simp [P.script_eq,qt],by simp [P.steps_eq,qr],shape,bad⟩

theorem past_parameters {z : State} (P : Path H t z) (ht : t.1.val = 0)
    {n k x} {e : H.E} (ev : H.X.ev e = .own t (t,n) k x) (later : P.pre.length < n) :
    13 ≤ P.done.length := by
  have h : P.post ≠ [] := by
    obtain ⟨i,j,eq,at_⟩ := H.own ev
    cases eq
    obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp at_
    have lt := (List.getElem?_eq_some_iff.mp hr).1
    rw [P.steps_eq,List.length_append] at lt
    intro bad
    rw [bad,List.length_nil] at lt
    omega
  obtain ⟨x,r,hx,hr,shape,bad⟩ := P.cut h
  by_contra! early
  have len : P.done.length < (params t p).length := early
  change (params t p ++ afterParams (S.prog.env t) c (tid t) (cells c p (tid t)) scratch)[P.done.length]? = some x at hx
  rw [List.getElem?_append_left len] at hx
  exact bad (forced_parameters H ht x (List.mem_of_getElem? hx) hr shape
    (H.visible_before ev later hr))

end Prepare
end Lachesis.FA4SplitContext

import Kernels.FA4SplitContext.CombinePoint

/-! # Indexing a transcript independently of its proposed replies

When each script action emits a record, deleting silent steps indexes
the issued observations by script position. This holds up to and
including the first disagreement. Thus a proposed data table read from
these positions cannot disagree there with a defined data value. -/

namespace Lachesis.FA4SplitContext
open Front Flow Prepare
open Dispatch (Record Location)

namespace Prepare
variable {L : Type}

def Entry.Active (x : Entry L) : Prop := ∀ ⦃m r⦄, x.shape m r → r ≠ ⟨[],[]⟩

private def signal (r : StepOut L) := !(r.own.isEmpty && r.unit.isEmpty)

private theorem signaled {r : StepOut L} (h : r ≠ ⟨[],[]⟩) : signal r = true := by
  obtain ⟨_|o,_|u⟩ := r <;> first | rfl | contradiction

def recordAt (rs : List (StepOut L)) (j : Nat) : StepOut L :=
  ((rs.filter signal)[j]?).getD ⟨[],[]⟩

private theorem signal_count {rs : List (StepOut L)} {i j : Nat} {pos : Nat → Nat}
    (mono : StrictMono pos)
    (forward : ∀ u < j, pos u < i ∧ ∃ r, rs[pos u]? = some r ∧ r ≠ ⟨[],[]⟩)
    (back : ∀ k < i, ∀ r, rs[k]? = some r → r ≠ ⟨[],[]⟩ → ∃ u < j, pos u = k) :
    ((rs.take i).filter signal).length = j := by
  induction i generalizing j with
  | zero =>
    have z : j=0 := by
      by_contra neq
      have := (forward 0 (by omega)).1
      omega
    simp [z]
  | succ i ih =>
    rw [List.take_add_one,List.filter_append,List.length_append]
    by_cases yes : ∃ r, rs[i]? = some r ∧ r ≠ ⟨[],[]⟩
    · obtain ⟨r,hr,seen⟩ := yes
      obtain ⟨v,hv,at_⟩ := back i (by omega) r hr seen
      have eq : j = v+1 := by
        by_contra bad
        have := (forward (v+1) (by omega)).1
        have := mono (show v<v+1 by omega)
        omega
      have prior := ih (j:=v) (fun u hu =>
        ⟨(mono hu).trans_eq at_,(forward u (by omega)).2⟩) (by
          intro k hk r e h
          obtain ⟨u,_,hu⟩ := back k (by omega) r e h
          exact ⟨u,mono.lt_iff_lt.mp (by omega),hu⟩)
      simp [hr,signaled seen,prior,eq]
    have prior := ih (j:=j) (by
      intro u hu
      obtain ⟨lt,r,hr,h⟩ := forward u hu
      have ne : pos u ≠ i := fun e => yes ⟨r,e ▸ hr,h⟩
      exact ⟨by omega,r,hr,h⟩) (fun k hk => back k (by omega))
    rw [prior]
    cases h : rs[i]? with
    | none => simp
    | some r =>
      have eq : r = ⟨[],[]⟩ := by by_contra ne; exact yes ⟨r,h,ne⟩
      simp [eq,signal]

theorem recordAt_eq {rs : List (StepOut L)} {i j : Nat} {pos : Nat → Nat}
    {r : StepOut L} (hr : rs[i]? = some r) (yes : r ≠ ⟨[],[]⟩) (mono : StrictMono pos)
    (forward : ∀ u < j, pos u < i ∧ ∃ r, rs[pos u]? = some r ∧ r ≠ ⟨[],[]⟩)
    (back : ∀ k < i, ∀ r, rs[k]? = some r → r ≠ ⟨[],[]⟩ → ∃ u < j, pos u = k) :
    recordAt rs j = r := by
  have size := signal_count mono forward back
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hr
  unfold recordAt
  rw [← List.take_append_drop i rs,List.drop_eq_getElem_cons lt,eq,List.filter_append,
      List.getElem?_append_right size.le,size,Nat.sub_self,List.filter_cons_of_pos (signaled yes)]
  rfl

end Prepare

namespace Combine
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {es : List (Entry Location)} {n i j m : Nat}
  {z : State} {x : Entry Location} {r : Record} {P : Path H t es z n}

theorem Point.record (point : Point P i j) (active : ∀ x ∈ es, x.Active)
    (hx : es[j]? = some x) (hr : (H.runs t)[i]? = some r) (shape : x.shape m r) :
    recordAt (H.runs t) j = r := by
  refine recordAt_eq hr (active x (List.mem_of_getElem? hx) shape) P.along.strict ?_ ?_
  · intro u hu
    have lt := (List.getElem?_eq_some_iff.mp hx).1
    have key := List.getElem?_eq_getElem (hu.trans lt)
    obtain ⟨le,_,eq,valid,_⟩ := point.prior hu key
    exact ⟨le,_,eq,active _ (List.mem_of_getElem? key) valid⟩
  intro k hk y eq ne
  have lt := hk.trans_le point.upper
  have used : P.pre[k]? = some y := by rwa [P.steps_eq,List.getElem?_append_left lt] at eq
  obtain ⟨u,_,h,at_⟩ := P.along.cover used ne
  have pos : Point P k u := .inl ⟨(List.getElem?_eq_some_iff.mp h).1,at_.symm⟩
  exact ⟨u,(pos.order point).mp hk,at_⟩

end Combine
end Lachesis.FA4SplitContext

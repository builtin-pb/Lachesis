import Kernels.AllReduce.Track
import Kernels.AllReduce.Field
import Kernels.AllReduce.OrderExit

/-! # How far to follow a thread

Follow the issued records until a parameter has a wrong value or a warp meeting fails. The first case lies outside the completed part. The second is settled by comparing sites in the warp, separately from following the text. Neither case constrains any value read from a turn or a slot. -/

namespace Lachesis.AllReduce
open Front Exec Flow

abbrev Record := StepOut (Option Nat × Loc)

variable {S : Launches} {C : Calls}

def argumentRead (κ : Fin S.launches.length) (o n : Nat) (v : Val) : Record :=
  ⟨[[.acc ⟨paramBytes (S := S) κ o n, .read .weak .ret v⟩]], []⟩

def Supplied (κ : Fin S.launches.length) (r : Record) : Prop :=
  ∀ o n v, 0 < n → r = argumentRead (S := S) κ o n v →
    v = .num ((S.launches[κ].ℓ.arg 0).field o n)

theorem supplied {κ : Fin S.launches.length} {o n : Nat} :
    Supplied (S := S) κ (argumentRead (S := S) κ o n (.num ((S.launches[κ].ℓ.arg 0).field o n))) := by
  intro a b v hb h
  simp only [argumentRead, StepOut.mk.injEq, List.cons.injEq, Ev.acc.injEq, Access.mk.injEq,
    Op.read.injEq, true_and, and_true] at h
  obtain ⟨p,rfl⟩ := h
  have len : n = b := by simpa [paramBytes] using congrArg List.length p
  subst b
  obtain _|n := n
  · omega
  have h := congrArg (fun xs => xs[0]?) p
  simp [paramBytes] at h
  rw [h]

def refused (l : Option Nat × Loc) (x : Offer) (ins : Offers) : Record :=
  ⟨[[.meet l x ins],[.fail]],[]⟩

def Follows (κ : Fin S.launches.length) (r : Record) : Prop :=
  Supplied (S := S) κ r ∧ ∀ l x ins, r ≠ refused l x ins

namespace History
variable (H : History S C) (t : S.Thread)

/-- Keep the state at the cut, including the number of offers made so far. -/
structure Prefix extends Track (S.prog.env t) (Follows (S := S) t.1) where
  cut : Nat
  le : cut ≤ (H.runs t).length
  start : state 0 = (S.prog.env t).start
  agree : ∀ i, i < cut → (H.runs t)[i]? = some (recd i)
  running : ∀ i, i < cut → ¬Exited (S.prog.env t) (state i)
  suffix : ∃ z, Issues (S.prog.env t) (state cut) ((H.runs t).drop cut) z
  boundary : ∀ r, (H.runs t)[cut]? = some r →
    recd cut = r ∨ ∃ z, Valid (S.prog.env t) (state cut) r z
  short : ∀ r, (H.runs t)[cut]? = some r → ¬Follows (S := S) t.1 r

private theorem split_good (P : Record → Prop) (rs : List Record) :
    ∃ i ≤ rs.length, (∀ r ∈ rs.take i, P r) ∧ ∀ r, rs[i]? = some r → ¬P r := by
  induction rs with
  | nil => exact ⟨0,le_rfl,by simp,by simp⟩
  | cons r rs ih =>
    by_cases h : P r
    · obtain ⟨i,hi,hs,hc⟩ := ih
      exact ⟨i+1, Nat.succ_le_succ hi, by simpa [h] using hs, hc⟩
    · exact ⟨0,Nat.zero_le _,by simp,by simpa using h⟩

theorem prefix_at {z : State} (hi : Issues (S.prog.env t) (S.prog.env t).start (H.runs t) z) :
    ∃ P : H.Prefix t, Issues (S.prog.env t) (P.state P.cut) ((H.runs t).drop P.cut) z := by
  obtain ⟨i,le,hg,hc⟩ := split_good (Follows (S := S) t.1) (H.runs t)
  have split : ∃ s, Issues (S.prog.env t) (S.prog.env t).start ((H.runs t).take i) s ∧
      Issues (S.prog.env t) s ((H.runs t).drop i) z := by
    obtain lt|eq := le.lt_or_eq
    · have hr := List.getElem?_eq_getElem lt
      obtain ⟨a,b,pre,step,rest⟩ := issues_at hi hr
      exact ⟨a,pre,by rw [List.drop_eq_getElem_cons lt]; exact ⟨b,step,rest⟩⟩
    · rw [eq, List.take_length, List.drop_length]
      exact ⟨z,hi,rfl⟩
  obtain ⟨s,pre,post⟩ := split
  have step : ∀ r, (H.runs t)[i]? = some r → ∃ w, Next (S.prog.env t) s r w := by
    intro r hr
    have lt := (List.getElem?_eq_some_iff.mp hr).1
    rw [List.drop_eq_getElem_cons lt, (List.getElem?_eq_some_iff.mp hr).2] at post
    obtain ⟨w,hn,_⟩ := post
    exact ⟨w,hn⟩
  obtain ⟨T,start,last,right,get⟩ := Track.extend pre hg _ step
  rw [List.length_take, Nat.min_eq_left le] at last right
  subst s
  refine ⟨⟨T,i,le,start,?_,?_,⟨z,post⟩,right,hc⟩,post⟩
  · intro j hj
    have h := List.getElem?_eq_getElem (hj.trans_le le)
    rw [(get (by rw [List.getElem?_take_of_lt hj]; exact h)).1]
    exact h
  intro j hj
  have h := List.getElem?_eq_getElem (hj.trans_le le)
  have hn := (get (by rw [List.getElem?_take_of_lt hj]; exact h)).2
  intro he
  rcases hn with hv|hf
  · unfold Valid at hv
    rw [show (S.prog.env t).code[_]? = none from he] at hv
    exact hv
  · exact hf.noStep.1 he

theorem of_issued : Nonempty (H.Prefix t) := by
  obtain ⟨z,hz⟩ := H.issued.1 t
  obtain ⟨P,_⟩ := H.prefix_at t hz
  exact ⟨P⟩

namespace Prefix
variable {H : History S C} {t : S.Thread} (P : H.Prefix t)
include P

/-- A refused meeting at the cut has no event in this history. -/
def Aligned : Prop := ∀ l x ins, (H.runs t)[P.cut]? = some (refused l x ins) →
    ¬∃ e, H.X.ev e = .own t (t,P.cut) 0 (.meet l x ins)

omit P in
theorem supplied_at {i : Nat} {r} (hr : (H.runs t)[i]? = some r)
    (h : H.Present t) : Supplied (S := S) t.1 r := by
  rintro o n v _ rfl
  have hx : ownAt H.runs t i 0 0 = some (.acc
      ⟨paramBytes (S := S) t.1 o n, .read .weak .ret v⟩) := by rw [ownAt,hr]; rfl
  obtain ⟨e,he⟩ := h hx
  exact H.param_load he

theorem first_refusal (h : H.Present t) (lt : P.cut < (H.runs t).length) :
    ∃ l x ins, (H.runs t)[P.cut]? = some (refused l x ins) := by
  have hr := List.getElem?_eq_getElem lt
  have bad := (not_and.mp (P.short _ hr)) (supplied_at hr h)
  push Not at bad
  obtain ⟨l,x,ins,eq⟩ := bad
  exact ⟨l,x,ins,hr.trans (congrArg some eq)⟩

variable (ha : P.Aligned)
include ha

theorem whole (h : H.Present t) : P.cut = (H.runs t).length := by
  apply le_antisymm P.le
  by_contra! lt
  obtain ⟨l,x,ins,eq⟩ := P.first_refusal h lt
  exact ha l x ins eq (h (i := P.cut) (k := 0) (j := 0) (by rw [ownAt,eq]; rfl))

theorem seen {e : H.E} {i k x} (he : H.X.ev e = .own t (t,i) k x) : i < P.cut := by
  obtain ⟨i',j,key,hm⟩ := H.own he
  obtain rfl : i = i' := (Prod.mk.inj key).2
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hm
  by_contra! le
  have lt := le.trans_lt (List.getElem?_eq_some_iff.mp hr).1
  have first {v} (hv : ownAt H.runs t P.cut 0 0 = some v)
      (single : ∀ j : Nat, (H.runs t)[P.cut]?.bind (fun a => a.own[0]?.bind (·[j]?)) = some x → x = v) :
      ∃ a, H.X.ev a = .own t (t,P.cut) 0 v := by
    by_cases hb : P.cut < i ∨ P.cut = i ∧ 0 < k
    · exact H.earlier he hb hv
    obtain rfl : i = P.cut := by omega
    obtain rfl : k = 0 := by omega
    obtain rfl := single j hm
    exact ⟨e,he⟩
  have here := List.getElem?_eq_getElem lt
  have bad := P.short _ here
  by_cases supplied : Supplied (S := S) t.1 (H.runs t)[P.cut]
  · have refused' := (not_and.mp bad) supplied
    push Not at refused'
    obtain ⟨l,u,ins,eq⟩ := refused'
    have hv := here.trans (congrArg some eq)
    apply ha l u ins hv
    apply first (by rw [ownAt,hv]; rfl)
    rintro (_|j) <;> simp [hv,refused]; exact Eq.symm
  · unfold Supplied at supplied
    push Not at supplied
    obtain ⟨o,n,v,_,eq,ne⟩ := supplied
    have hv := here.trans (congrArg some eq)
    have hx : ownAt H.runs t P.cut 0 0 = some (.acc
        ⟨paramBytes (S := S) t.1 o n,.read .weak .ret v⟩) := by rw [ownAt,hv]; rfl
    obtain ⟨a,h⟩ := first hx (by rintro (_|j) <;> simp [hv,argumentRead]; exact Eq.symm)
    exact ne (H.param_load h)

theorem own {e : H.E} {i k x} (he : H.X.ev e = .own t (t,i) k x) :
    ∃ j : Nat, ((P.recd i).own[k]?).bind (·[j]?) = some x := by
  obtain ⟨m,j,eq,hm⟩ := H.own he
  obtain rfl : i = m := (Prod.mk.inj eq).2
  exact ⟨j, by simpa [ownAt, P.agree _ (P.seen ha he)] using hm⟩

end Prefix
end History
end Lachesis.AllReduce
#print axioms Lachesis.AllReduce.History.Prefix.seen

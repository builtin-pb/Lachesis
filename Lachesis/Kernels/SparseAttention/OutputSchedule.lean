import Kernels.SparseAttention.CancelRoute
import Kernels.SparseAttention.Visit

/-! # The row identifiers in a scheduler stream

A successful request transfers a distinct row. No active CTA can be
the target of such a transfer. These are consequences of Scheduled,
including when the last reply in the script is a synthetic failure. -/

namespace Lachesis.SparseAttention.Output
open Front

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec}
  {t u : Thread k} {xs : List Nat} {r p I : Nat} {c : Fin k.nctas}

def gains (k : KLaunch) (xs : List Nat) :=
  xs.filterMap fun raw => (clcAnswer k.clusters raw).bind id

def route (k : KLaunch) (runs : Thread k → List Rec) (c : Fin k.nctas) :=
  c.val :: gains k (tasks k runs c)

theorem gained : r ∈ gains k xs ↔ ∃ raw ∈ xs, clcAnswer k.clusters raw = some (some r) := by
  rw [gains,List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨y,hy,eq⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨x,hx,hy.trans (congrArg some eq)⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hx,by rw [h]; rfl⟩

theorem gains_sub (k : KLaunch) (xs : List Nat) : List.Sublist (gains k (replies k xs)) (gains k xs) := by
  induction xs with
  | nil => simp [gains,replies,clcAnswer,clcSuccess]
  | cons x xs ih =>
    rw [replies]
    unfold gains at *
    cases h : (clcAnswer k.clusters x).bind id with
    | none => simp only [List.filterMap_cons,h,Option.isSome_none,Bool.false_eq_true,↓reduceIte]; exact List.nil_sublist _
    | some j => simp only [List.filterMap_cons,h,Option.isSome_some,↓reduceIte]; exact ih.cons_cons j

variable (H : Setup k d)
include H

theorem route_lt (rmem : r ∈ route k runs c) : r < rows k := by
  rcases List.mem_cons.mp rmem with rfl | h
  · exact H.cta (H.scheduler c)
  obtain ⟨_,_,he⟩ := gained.mp h
  exact (H.answer_yes he).2.2.2.2

theorem gained_at (h : r ∈ gains k (tasks k runs c)) :
    ∃ i, (k.prog d).Cancels runs (H.scheduler c) i r := by
  obtain ⟨raw,hx,he⟩ := gained.mp ((gains_sub _ _).subset h)
  obtain ⟨i,hi⟩ := H.answer_request hx
  exact ⟨i,raw,0,hi,he⟩

theorem unique (sch : (k.prog d).Scheduled runs) (tr : runs t ≠ []) (ur : runs u ≠ [])
    (rt : r ∈ route k runs t.1) (ru : r ∈ route k runs u.1) : t.1 = u.1 := by
  rcases List.mem_cons.mp rt with rfl | gt
  · rcases List.mem_cons.mp ru with e | gu
    · exact Fin.ext e
    obtain ⟨_,a⟩ := gained_at H gu
    exact (tr ((sch.2.2 _ _ _ a).2 t (H.clu _))).elim
  obtain ⟨_,a⟩ := gained_at H gt
  rcases List.mem_cons.mp ru with rfl | gu
  · exact (ur ((sch.2.2 _ _ _ a).2 u (H.clu _))).elim
  obtain ⟨_,b⟩ := gained_at H gu
  have eq := congrArg Prod.fst (((sch.2.2 _ _ _ a).1 _ _ b).1.symm)
  exact eq

theorem simple (sch : (k.prog d).Scheduled runs) (tr : runs t ≠ []) :
    (route k runs t.1).Nodup := by
  refine List.Nodup.cons ?_ (List.Nodup.sublist (gains_sub k (answers k runs t.1)) ?_)
  · intro gt
    obtain ⟨_,a⟩ := gained_at H gt
    exact tr ((sch.2.2 _ _ _ a).2 t (H.clu _))
  rw [gains,H.answers_eq,List.Nodup,List.pairwise_filterMap,List.pairwise_filterMap,
    List.pairwise_iff_getElem]
  intro i j hi hj lt x hx y hy a ha b hb same
  subst b
  obtain ⟨vx,hvx,eqx⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨vy,hvy,eqy⟩ := Option.bind_eq_some_iff.mp hb
  have ci : (k.prog d).Cancels runs (H.scheduler t.1) i a :=
    ⟨x,0,own_request (List.getElem?_eq_getElem hi) hx,hvx.trans (congrArg some eqx)⟩
  have cj : (k.prog d).Cancels runs (H.scheduler t.1) j a :=
    ⟨y,0,own_request (List.getElem?_eq_getElem hj) hy,hvy.trans (congrArg some eqy)⟩
  exact lt.ne (((sch.2.2 _ _ _ ci).1 _ _ cj).2.symm)

end Lachesis.SparseAttention.Output

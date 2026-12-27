import Kernels.SparseAttention.BankTimes
import Kernels.SparseAttention.HangOrder
import Kernels.SparseAttention.BankStamp

/-! # Ordering the operations on a lane by their rank on the CTA -/

namespace Lachesis.SparseAttention.Bank
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j m n : Nat} {a b : MbOp} {x : Point} {ps : List Point}

private def stamped (ps : List Point) := ps.filterMap fun x =>
  (x.kind.op.filter kept).map fun op => (x.rank,op)

private theorem stamp_mem : (n,a) ∈ stamped ps ↔
    (⟨n,.tick a⟩ : Point) ∈ ps ∧ kept a = true := by
  constructor
  · intro h
    obtain ⟨⟨q,e⟩,mem,h⟩ := List.mem_filterMap.mp h
    cases e <;> simp [Kind.op,Option.filter] at h
    obtain ⟨hk,rfl,rfl⟩ := h
    exact ⟨mem,hk⟩
  · rintro ⟨h,hk⟩
    exact List.mem_filterMap.mpr ⟨_,h,by simp [Kind.op,hk]⟩

private theorem erasing (ps : List Point) :
    (stamped ps).map Prod.snd = (ops ps).filter kept := by
  induction ps with
  | nil => rfl
  | cons x ps ih =>
    unfold stamped ops at *
    simp only [Kind.op] at ih
    rcases x with ⟨r,k⟩
    cases k with
    | tick op => cases he : kept op <;> simp [Kind.op,he,ih]
    | _ => simp [Kind.op,ih]

private theorem stamp_sorted (ps : List Point) (h : ps.Pairwise (fun x y => x.rank < y.rank)) :
    (stamped ps).Pairwise (fun x y => x.1 < y.1) := by
  induction h with
  | nil => exact .nil
  | @cons x xs head tail ih =>
    have head' (p : MbOp) : ∀ y ∈ stamped xs, (x.rank,p).1 < y.1 := by
      rintro ⟨m,op⟩ hm
      exact head _ (stamp_mem.mp hm).1
    unfold stamped
    rw [List.filterMap_cons]
    cases x.kind.op.filter kept with
    | none => exact ih
    | some a => exact .cons (head' a) ih

def Rank (H : History k d) (t : Thread k) (i n : Nat) (a : MbOp) :=
  (stamped (itinerary H t))[place H t i]? = some (n,a)

private theorem erase (H : History k d) (t : Thread k) :
    (stamped (itinerary H t)).map Prod.snd = line H t := by
  rw [erasing,project,line]

theorem Clock.ranked (C : Clock H) (h : H.AtTick t i a) (ha : Cell a.offset) :
    ∃ n, Rank H t i n a := by
  have e := C.at_line h ha
  rw [← erase,List.getElem?_map] at e
  obtain ⟨⟨n,b⟩,eq,rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨_,eq⟩

theorem Rank.when_ (r : Rank H t i n a) :
    ∃ z ∈ work k H.runs t.1, Pulse t z ⟨n,.tick a⟩ :=
  pulse (stamp_mem.mp (List.mem_of_getElem? r)).1

theorem Rank.index (r : Rank H t i n a) (s : Rank H t j n a) :
    place H t i = place H t j := by
  have ord := List.pairwise_iff_getElem.mp (stamp_sorted _ (ordered H t))
  obtain ⟨l,el⟩ := List.getElem?_eq_some_iff.mp r
  obtain ⟨u,eu⟩ := List.getElem?_eq_some_iff.mp s
  rcases lt_trichotomy (place H t i) (place H t j) with lt|e|lt
  · have := ord _ _ l u lt
    simp [el,eu] at this
  · exact e
  · have := ord _ _ u l lt
    simp [el,eu] at this

theorem Clock.behind (C : Clock H) (h : H.AtTick t i a) (r : Rank H t i n a)
    {z : Job} (hz : z ∈ work k H.runs t.1) (w : Pulse t z ⟨m,.tick b⟩)
    (hb : Cell b.offset) (lt : m < n) : ∃ j < i, H.AtTick t j b := by
  have mem : (m,b) ∈ stamped (itinerary H t) :=
    stamp_mem.mpr ⟨w.mem hz,decide_eq_true hb.2⟩
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  have jl : j < place H t i := by
    obtain ⟨l,el⟩ := List.getElem?_eq_some_iff.mp r
    obtain ⟨u,eu⟩ := List.getElem?_eq_some_iff.mp hj
    rcases lt_trichotomy j (place H t i) with ll|e|ll
    · exact ll
    · subst j
      have := Option.some.inj (hj.symm.trans r)
      exact (lt.ne (congrArg Prod.fst this)).elim
    · have := List.pairwise_iff_getElem.mp (stamp_sorted _ (ordered H t)) _ _ l u ll
      simp only [el,eu] at this
      omega
  obtain ⟨_,_,_,_,_,path,_⟩ := h
  refine C.earlier path jl ?_
  rw [← erase,List.getElem?_map,hj]
  rfl

end Lachesis.SparseAttention.Bank

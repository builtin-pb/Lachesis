import Kernels.FA4Backward.Main.ForwardClose

/-! # Reading the inner CTA sequence on the warp projection

For every consumer instruction whose argument lies between 1 and 4,
check that the action really is the counted sync with this ID.
In particular the tensor operands in these roles cannot look like a
barrier. All lanes can then use the same warp projection for indexing
barrier visits, even if their intervening stores and signals differ. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Script Named

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {S : Launches} {t u : S.Thread} {D : Setup S} {a : Act} {p : Point}
  {i m j pc x y n : Nat} {b : BarId} {l r : List Act} {xs ys : List Nat}

def digit : Point → Option Nat
  | .check _ x => if 1 ≤ x ∧ x ≤ 4 then some x else none
  | _ => none

def mark (a : Act) := (point a).bind digit

structure Marks (t : S.Thread) (l : List Act) (xs : List Nat) : Prop where
  ids : l.filterMap mark = xs
  valid : ∀ a ∈ l, ∀ x, mark a = some x →
    ∃ b pc, Named.Seat t b ∧ b.val = x ∧ a = .barrier t pc b (Named.size b) true

namespace Marks

theorem nil : Marks t [] [] := ⟨rfl,by simp⟩

theorem cat (hl : Marks t l xs) (hr : Marks t r ys) : Marks t (l++r) (xs++ys) := by
  refine ⟨by rw [List.filterMap_append,hl.ids,hr.ids],?_⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (hl.valid a) (hr.valid a)

theorem push (skip : mark a = none) (hl : Marks t l xs) : Marks t (a::l) xs := by
  refine ⟨by simp [skip,hl.ids],?_⟩
  intro y hy z hz
  rcases List.mem_cons.mp hy with rfl|h
  · rw [skip] at hz; cases hz
  exact hl.valid y h z hz

theorem sync (st : Seat t b) (small : 1 ≤ b.val ∧ b.val ≤ 4)
    (hl : Marks t l xs) :
    Marks t (.barrier t pc b (Named.size b) true :: l) (b.val::xs) := by
  have e : mark (.barrier t pc b (Named.size b) true) = some b.val :=
    ite_eq_left small
  refine ⟨by simp [e,hl.ids],?_⟩
  intro y hy z hz
  rcases List.mem_cons.mp hy with rfl|h
  · exact ⟨_,_,st,Option.some.inj (e.symm.trans hz),rfl⟩
  exact hl.valid y h z hz

theorem quiet (f : ∀ a ∈ l, mark a = Option.none) : Marks t l [] := by
  refine ⟨List.filterMap_eq_nil_iff.mpr f,?_⟩
  intro a ha x hx
  rw [f a ha] at hx; cases hx

theorem skip {p : Prop} [Decidable p] (h : Marks t l []) :
    Marks t (gate p l) [] := by
  unfold gate
  split
  · exact h
  exact nil

theorem pick (h : Marks t l []) : Marks t (picked D t pc l) [] :=
  push rfl (skip h)

theorem loop {f : Nat → List Act} (h : ∀ i, Marks t (f i) (List.replicate n x))
    (js : List Nat) : Marks t (js.flatMap f) (List.replicate (n*js.length) x) := by
  induction js with
  | nil => simp only [List.length_nil,Nat.mul_zero]; exact nil
  | cons j js ih =>
    rw [List.flatMap_cons,List.length_cons,Nat.mul_succ,Nat.add_comm,List.replicate_add]
    exact cat (h j) ih

open private Named.Common Named.program from Kernels.FA4Backward.Main.NamedPending in
theorem common (D : Setup S) (t : S.Thread) :
    Marks t (prologue D t ++ [firstAction t]) [] := by
  apply quiet
  intro a ha
  cases Named.program D t a ha <;> rfl

theorem full (h : Marks t (role D t) xs) : Marks t (actions D t) xs := by
  rw [actions,← List.singleton_append,← List.append_assoc]
  exact cat (common D t) h

theorem raw (eq : 4 < y) : digit (.check pc y) = Option.none :=
  ite_eq_right fun e => Nat.not_le_of_lt eq e.2

theorem col (eq : y%16 = 0) : digit (.check pc y) = Option.none :=
  ite_eq_right (by omega)

private theorem select (ha : l[i]? = some a) (hm : mark a = some x) :
    (l.filterMap mark)[((l.take i).filterMap mark).length]? = some x := by
  induction l generalizing i with
  | nil => cases ha
  | cons c l ih =>
    cases i with
    | zero => cases ha; simp [hm]
    | succ i =>
      cases e : mark c <;> simp only [List.filterMap_cons,e,List.take_succ_cons,
        List.length_cons,List.getElem?_cons_succ] <;> exact ih ha

private theorem find (h : (l.filterMap mark)[m]? = some x) :
    ∃ i a, l[i]? = some a ∧ mark a = some x ∧ ((l.take i).filterMap mark).length = m := by
  induction l generalizing m with
  | nil => cases h
  | cons a l ih =>
    cases ha : mark a with
    | none =>
      simp only [List.filterMap_cons,ha] at h
      obtain ⟨i,b,hb,hx,eq⟩ := ih h
      exact ⟨i+1,b,hb,hx,by simp [ha,eq]⟩
    | some z =>
      cases m with
      | zero =>
        simp only [List.filterMap_cons,ha,List.getElem?_cons_zero,Option.some.injEq] at h
        subst z
        exact ⟨0,a,rfl,ha,rfl⟩
      | succ m =>
        simp only [List.filterMap_cons,ha,List.getElem?_cons_succ] at h
        obtain ⟨i,b,hb,hx,eq⟩ := ih h
        exact ⟨i+1,b,hb,hx,by simp [ha,eq]⟩

end Marks

def marks (D : Setup S) (t : S.Thread) (i : Nat) :=
  ((actions D t).take i).filterMap mark

theorem marks_eq (same : SameWarp t u) (eq : slot D t i = slot D u j) :
    marks D t i = marks D u j := by
  have main (v : S.Thread) (k : Nat) :
      marks D v k = ((((actions D v).filterMap point).take (slot D v k)).filterMap digit) := by
    have cut : ((actions D v).filterMap point).take (slot D v k) =
        ((actions D v).take k).filterMap point := by
      unfold slot
      conv => lhs; arg 2; rw [← List.take_append_drop k (actions D v),List.filterMap_append]
      exact List.take_left
    rw [cut,List.filterMap_filterMap]
    rfl
  have all : (actions D t).filterMap point = (actions D u).filterMap point :=
    Main.agree D same
  rw [main,main,eq,all]

namespace Marks

theorem by_id (h : Marks t (actions D t) xs) (ha : (actions D t)[i]? = some a)
    (hm : mark a = some b.val) : Seat t b ∧ Tag D t b i true := by
  obtain ⟨c,pc,st,eq,rfl⟩ := h.valid a (List.mem_of_getElem? ha) _ hm
  obtain rfl := Fin.ext eq
  exact ⟨st,nofun,pc,ha⟩

theorem present (h : Marks t (actions D t) xs) (tag : Tag D t b i true)
    (small : 1 ≤ b.val ∧ b.val ≤ 4) : xs[(marks D t i).length]? = some b.val := by
  obtain ⟨pc,ha⟩ := tag.2
  rw [← h.ids]
  exact select ha (show mark (.barrier t pc b (Named.size b) true) = some b.val from
    ite_eq_left small)

theorem locate (h : Marks t (actions D t) xs) (hit : xs[m]? = some b.val) :
    ∃ i, Tag D t b i true ∧ (marks D t i).length = m := by
  rw [← h.ids] at hit
  obtain ⟨i,a,ha,hm,eq⟩ := find hit
  exact ⟨i,(h.by_id ha hm).2,eq⟩

theorem lt (tag : Tag D t b i true) (small : 1 ≤ b.val ∧ b.val ≤ 4) (lt : i < j) :
    (marks D t i).length < (marks D t j).length := by
  obtain ⟨pc,ha⟩ := tag.2
  have atI : ((actions D t).take j)[i]? = some (.barrier t pc b (Named.size b) true) := by
    rw [List.getElem?_take_of_lt lt,ha]
  have ht := select atI (show mark (.barrier t pc b (Named.size b) true) = some b.val from
    ite_eq_left small)
  rw [List.take_take,Nat.min_eq_left lt.le] at ht
  exact (List.getElem?_eq_some_iff.mp ht).1

theorem take (h : Marks t (actions D t) xs) (i : Nat) :
    xs.take (marks D t i).length = marks D t i := by
  have eq : xs = marks D t i ++ ((actions D t).drop i).filterMap mark := by
    rw [← h.ids,marks,← List.filterMap_append,List.take_append_drop]
  rw [eq,List.take_left]

theorem count (h : Marks t (actions D t) xs) (small : 1 ≤ b.val ∧ b.val ≤ 4)
    (hi : i ≤ (actions D t).length) :
    phase D t b i = (marks D t i).count b.val := by
  classical
  induction i with
  | zero => simp [phase,marks]
  | succ i ih =>
    have ok : i < (actions D t).length := hi
    have iff : (∃ w, Tag D t b i w) ↔ mark (actions D t)[i] = some b.val := by
      constructor
      · rintro ⟨w,_,pc,hp⟩
        rw [List.getElem?_eq_getElem ok] at hp
        rw [Option.some.inj hp]
        exact ite_eq_left small
      exact fun hm => ⟨_,(h.by_id (List.getElem?_eq_getElem ok) hm).2⟩
    rw [phase,ih ok.le,ite_congr (propext iff) (fun _ => rfl) (fun _ => rfl)]
    unfold marks
    rw [List.take_succ_eq_append_getElem ok,List.filterMap_append,List.count_append]
    cases e : mark (actions D t)[i] with
    | none => simp [e]
    | some v =>
      simp only [e,List.filterMap_cons,List.filterMap_nil,Option.some.injEq]
      rw [List.count_cons]
      simp only [beq_iff_eq,List.count_nil,Nat.zero_add] <;>
      first | rfl | exact congrArg (_ + ·) (ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl))

end Marks
end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.Marks.count

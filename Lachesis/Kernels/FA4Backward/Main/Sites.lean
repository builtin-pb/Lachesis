import Kernels.FA4Backward.Main.BasicAvoid
import Kernels.FA4Backward.Main.ReductionCensus

/-! # Ordinals of all possible reduction instructions

Index by the unrolled site and, for dQ, the loop counter. The
positions need only be assigned to instructions that survive the
guards. No record comparison is used to count them. -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup Script

variable {S : Launches} {D : Setup S} {t : S.Thread}

inductive Other (D : Setup S) (t : S.Thread) : Act → Prop where
  | basic {a} : Basic D t a → Other D t a
  | gate {pc w} : Other D t (.barrier t pc 5 416 w)
  | take : Other D t (.alloc t)
  | load : Other D t .handle
  | stop : Other D t (.relinquish t)
  | give : Other D t (.dealloc t)
variable {g f : List Act} {pc : Nat} {a : Act}

inductive Site
  | query (i s : Nat)
  | key (x : Grad) (s : Nat)

inductive Sends (D : Setup S) (t : S.Thread) : Site → Act → Prop where
  | query {i s} (hw : warp t = 0) (el : lane t = leader D t) (hi : i < work D t)
      (hs : s < 8) : Sends D t (.query i s) (Reduce.copy D t i s)
  | key {x s} (hw : 4 ≤ warp t ∧ warp t < 12) (sel : warp t%4 = 0)
      (el : lane t = leader D t) (hx : x ≠ .q) (hs : s < 2) :
      Sends D t (.key x s) (Final.reduce D t x s)

def Index (D : Setup S) (t : S.Thread) (g : List Act) (P : Site → Prop) : Prop :=
  ∃ pos : Site → Nat, ∀ (i : Nat) a, g[i]? = some a →
    Other D t a ∨ ∃ z, P z ∧ i = pos z ∧ Sends D t z a

namespace Index

variable {P Q R : Site → Prop} {z : Site}

theorem plain (h : ∀ a ∈ g, Other D t a) : Index D t g P :=
  ⟨fun _ => 0,fun _ a ha => .inl (h a (List.mem_of_getElem? ha))⟩

theorem basic (h : ∀ a ∈ g, Basic D t a) : Index D t g P :=
  plain fun a ha => .basic (h a ha)

theorem one (h : Sends D t z a) : Index D t [a] (· = z) := by
  refine ⟨fun _ => 0,?_⟩
  rintro (_|i) b hb
  · cases hb; exact .inr ⟨_,rfl,rfl,h⟩
  cases hb

theorem merge (u : Index D t g P) (v : Index D t f Q)
    (left : ∀ z, P z → R z) (right : ∀ z, Q z → R z)
    (disj : ∀ z, P z → Q z → False) :
    Index D t (g++f) R := by
  classical
  obtain ⟨p,hp⟩ := u
  obtain ⟨q,hq⟩ := v
  refine ⟨fun z => if P z then p z else g.length+q z,?_⟩
  intro i a ha
  by_cases lt : i < g.length
  · rw [List.getElem?_append_left lt] at ha
    rcases hp _ _ ha with h|⟨z,ok,h,tag⟩
    · exact .inl h
    exact .inr ⟨z,left z ok,by simpa only [ite_eq_left ok] using h,tag⟩
  rw [List.getElem?_append_right (by omega)] at ha
  rcases hq _ _ ha with h|⟨z,ok,h,tag⟩
  · exact .inl h
  refine .inr ⟨z,right z ok,?_,tag⟩
  simp only [ite_eq_right (fun bad => disj z bad ok)]
  omega

theorem prepend (v : Index D t f P) (h : ∀ a ∈ g, Other D t a) : Index D t (g++f) P :=
  merge (plain h (P:=fun _ => False)) v (fun _ b => b.elim) (fun _ b => b) (fun _ b => b.elim)

theorem append (u : Index D t g P) (h : ∀ a ∈ f, Other D t a) : Index D t (g++f) P :=
  merge u (plain h (P:=fun _ => False)) (fun _ b => b) (fun _ b => b.elim) (fun _ _ b => b.elim)

theorem cons (v : Index D t f P) (h : Other D t a) : Index D t (a::f) P :=
  v.prepend (g:=[a]) (by simpa using h)

theorem left (v : Index D t f P) (h : ∀ a ∈ g, Basic D t a) : Index D t (g++f) P :=
  v.prepend fun a ha => .basic (h a ha)

theorem right (u : Index D t g P) (h : ∀ a ∈ f, Basic D t a) : Index D t (g++f) P :=
  u.append fun a ha => .basic (h a ha)

theorem gated {p : Prop} [Decidable p] (h : p → Index D t g P) : Index D t (gate p g) P := by
  unfold gate
  split
  · exact h (by assumption)
  exact plain (by simp)

theorem pick (h : lane t = leader D t → Index D t g P) : Index D t (picked D t pc g) P :=
  (gated h).cons (.basic .elect)

theorem weaken (h : Index D t g P) (incl : ∀ z, P z → Q z) : Index D t g Q := by
  obtain ⟨pos,hp⟩ := h
  refine ⟨pos,?_⟩
  intro j a ha
  rcases hp _ _ ha with h|⟨z,hz,e,x⟩
  · exact .inl h
  exact .inr ⟨z,incl z hz,e,x⟩

theorem series {n : Nat} {xs : Nat → List Act} {R : Nat → Site → Prop}
    (h : ∀ i < n, Index D t (xs i) (R i))
    (uniq : ∀ i j z, R i z → R j z → i = j) :
    Index D t ((List.range' 0 n).flatMap xs) (fun z => ∃ i < n, R i z) := by
  induction n with
  | zero => exact plain (by simp)
  | succ n ih =>
    rw [List.range'_concat,List.flatMap_append,List.flatMap_singleton,zero_add,one_mul]
    refine merge (ih fun i hi => h i (by omega)) (h n (by omega)) ?_ ?_ ?_
    · rintro z ⟨i,hi,b⟩
      exact ⟨i,by omega,b⟩
    · exact fun _ b => ⟨_,Nat.lt_succ_self n,b⟩
    · rintro z ⟨i,hi,b⟩ c
      exact (ne_of_lt hi) (uniq i n z b c)

end Index
end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.Index.series

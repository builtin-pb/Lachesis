import Kernels.SpeculativeTree.Scalar

/-! # Walking with the actual input words

As in Router the continuation after the cut has chosen replies. Here
each global read in the walk can ask for its original host word. -/

namespace Lachesis.SpeculativeTree
open Front

variable {S : Launches} {ds : List KDecoded} {n : Nat} {calls : Nat → Batch}

def InputView (a : Tensor) : Prop := a ∈ [.coins,.child,.sibling,.candidate,.target]

def Initial (x : Batch) (t : S.Thread) (r : Record) : Prop :=
  ∀ a i z y, InputView a → i < x.length a → z < 256^a.width →
    S.launches[t.1].ℓ.Holds (x.addr a i) a.width z → r = wordRead (S:=S) x t a i y → y = .num z

open private digits from Kernels.SpeculativeTree.BufferWord in
private theorem holds_unique {k : KLaunch} {d : KDecoded} (ha : k.Admits d)
    {p w v z : Nat} (hp : 0 < w) (hv : v < 256^w) (hz : z < 256^w)
    (h : k.Holds p w v) (h' : k.Holds p w z) : v = z := by
  obtain ⟨A,mA,lA,uA,rA⟩ := h
  obtain ⟨B,mB,lB,uB,rB⟩ := h'
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mA
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mB
  obtain rfl : A = B := by
    by_cases e : i = j
    · subst j; exact Option.some.inj (hi.symm.trans hj)
    · rcases ha.apart _ _ _ _ hi hj e with g|g <;> omega
  rw [← Nat.mod_eq_of_lt hv,← Nat.mod_eq_of_lt hz,← digits,← digits]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro j hj
  have lt := List.mem_range.mp hj
  rw [Option.some.inj ((rA j lt).symm.trans (rB j lt))]

namespace History
variable (H : History S ds n calls) {t : S.Thread} {a b : Tensor} {i j v : Nat}
include H

theorem initial_arg (p : Var) (o m z : Nat) :
    Initial (S:=S) (calls (t.1.val/3)) t (argumentRead (S:=S) t.1 p o m (.num z)) := by
  intro a i z y _ hi _ _ h
  exact (H.not_param (t:=t) hi y h.symm).elim

theorem read_inj {y z : Val} (hi : i < ((calls (t.1.val/3))).length a) (hj : j < ((calls (t.1.val/3))).length b)
    (h : wordRead (S:=S) (calls (t.1.val/3)) t a i y = wordRead (S:=S) (calls (t.1.val/3)) t b j z) :
    a = b ∧ i = j ∧ y = z := by
  simp only [wordRead,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,Access.mk.injEq,
    Op.read.injEq,and_true,true_and] at h
  have pa : 0 < a.width := by cases a <;> decide
  have pb : 0 < b.width := by cases b <;> decide
  have ha : a.width*i < ((calls (t.1.val/3))).bytes a := Nat.mul_lt_mul_of_pos_left hi pa
  have hb : b.width*j < ((calls (t.1.val/3))).bytes b := Nat.mul_lt_mul_of_pos_left hj pb
  have same := congrArg (fun xs => xs[0]?) h.1
  simp only [arrayBytes,List.getElem?_map,List.getElem?_range pa,List.getElem?_range pb,
    Option.map_some,Nat.add_zero,Option.some.injEq] at same
  obtain ⟨rfl,eq,_⟩ := (H.byte_eq_iff (κ:=t.1) (ν:=t.1) ha hb).mp (congrArg _ same)
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left pa eq,h.2⟩

theorem initial (ha : InputView a) (hi : i < ((calls (t.1.val/3))).length a) (hv : v < 256^a.width)
    (holds : S.launches[t.1].ℓ.Holds (((calls (t.1.val/3))).addr a i) a.width v) :
    ∀ y, Initial (S:=S) (calls (t.1.val/3)) t (wordRead (S:=S) (calls (t.1.val/3)) t a i y) ↔ y = .num v := by
  intro y
  constructor
  · exact fun h => h _ _ _ _ ha hi hv holds rfl
  · rintro rfl b j z y _ hj hz h' e
    obtain ⟨rfl,rfl,rfl⟩ := H.read_inj (t:=t) hi hj e
    exact congrArg Val.num (holds_unique (H.admits t.1) (by cases a <;> decide) hv hz holds h')

end History
end Lachesis.SpeculativeTree

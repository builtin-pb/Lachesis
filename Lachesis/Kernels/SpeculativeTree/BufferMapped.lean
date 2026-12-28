import Kernels.SpeculativeTree.Buffer

/-! # When two global accesses can overlap

Slots zero through two have fixed tensor identities across calls.
An allocation outside those slots has only one call, but the contract
allows it to contain several disjoint views. -/

namespace Lachesis.SpeculativeTree.History
open Front Exec

variable {S : Launches} {ds : List KDecoded} {n : Nat} {calls : Nat → Batch}
  (H : History S ds n calls)
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host
local notation "slots" => [Tensor.metadata, Tensor.sums, Tensor.valid]
include H

theorem array_heap (κ : Fin S.launches.length) (a : Tensor) :
    ∃ i A, S.launches[κ].ℓ.allocs[i]? = some A ∧ A.base ≤ (calls (κ.val/3)).ptr a ∧
      (calls (κ.val/3)).ptr a + (calls (κ.val/3)).bytes a ≤ A.base + A.size ∧
      ∀ o < (calls (κ.val/3)).bytes a, arrayLoc S.launches[κ].ℓ (calls (κ.val/3)) a o =
        .heap i ((calls (κ.val/3)).ptr a + o - A.base) := by
  obtain ⟨A,hA,lo,hi⟩ := ((H.inputs κ).buffers a).2.2
  obtain ⟨i,hi'⟩ := List.mem_iff_getElem?.mp hA
  refine ⟨i,A,hi',lo,hi,fun o ho => ?_⟩
  have loc := allocLoc_eq _ hi' (show A.base ≤ (calls (κ.val/3)).ptr a + o by omega)
    (show (calls (κ.val/3)).ptr a + o + 1 ≤ A.base + A.size by omega) (Nat.mod_one _) Nat.one_pos
    (fun j B hj => (H.admits κ).apart j i B A hj hi')
  exact Option.some.inj ((H.array_loc κ a o ho).symm.trans loc)

variable {κ ν : Fin S.launches.length} {a b : Tensor} {i j o p m r : Nat} {A B : Alloc}

private theorem cache_slot (hi : S.launches[κ].ℓ.allocs[i]? = some A)
    (lo : A.base ≤ (calls (κ.val/3)).ptr a)
    (up : (calls (κ.val/3)).ptr a + (calls (κ.val/3)).bytes a ≤ A.base+A.size)
    (pos : 0 < (calls (κ.val/3)).bytes a) (h : i < 3 ∨ a ∈ slots) :
    slots[i]? = some a ∧ A.base = (calls (κ.val/3)).ptr a := by
  have slot (j : Nat) := congrArg (·[j]?) (H.inputs κ).cache
  simp only [Batch.scratch,List.getElem?_map,List.getElem?_take] at slot
  rcases h with small | mem
  · have h := slot i
    rw [ite_eq_left small,hi,Option.map_some] at h
    obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp h.symm
    obtain ⟨base,size⟩ := Prod.mk.inj eq
    obtain rfl : x = a := by
      by_contra ne
      rcases (H.inputs κ).separate x a ne with l|r <;> omega
    exact ⟨hx,base.symm⟩
  · obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
    have small : j < 3 := (List.getElem?_eq_some_iff.mp hj).1
    have h := slot j
    rw [ite_eq_left small,hj,Option.map_some] at h
    obtain ⟨B,hB,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨base,size⟩ := Prod.mk.inj eq
    obtain rfl : j = i := by
      by_contra ne
      rcases (H.admits κ).apart j i B A hB hi ne with g|g <;> omega
    obtain rfl := Option.some.inj (hB.symm.trans hi)
    exact ⟨hj,base⟩

private theorem same_slot (hi : S.launches[κ].ℓ.allocs[i]? = some A)
    (hj : S.launches[ν].ℓ.allocs[j]? = some B)
    (la : A.base ≤ (calls (κ.val/3)).ptr a)
    (ua : (calls (κ.val/3)).ptr a + (calls (κ.val/3)).bytes a ≤ A.base+A.size)
    (lb : B.base ≤ (calls (ν.val/3)).ptr a)
    (ub : (calls (ν.val/3)).ptr a + (calls (ν.val/3)).bytes a ≤ B.base+B.size)
    (pa : 0 < (calls (κ.val/3)).bytes a) (pb : 0 < (calls (ν.val/3)).bytes a)
    (h : κ.val/3 = ν.val/3 ∨ a ∈ slots) :
    i = j ∧ (i < 3 ∨ κ.val/3 = ν.val/3) ∧ A.base = B.base ∧
      (calls (κ.val/3)).ptr a = (calls (ν.val/3)).ptr a := by
  rcases h with same | mem
  · rw [H.same_allocs same] at hi
    rw [same] at la ua pa ⊢
    obtain rfl : i = j := by
      by_contra ne
      rcases (H.admits ν).apart i j A B hi hj ne with g|g <;> omega
    obtain rfl := Option.some.inj (hi.symm.trans hj)
    exact ⟨rfl,.inr rfl,rfl,rfl⟩
  · obtain ⟨hx,bx⟩ := H.cache_slot hi la ua pa (.inr mem)
    obtain ⟨hy,by'⟩ := H.cache_slot hj lb ub pb (.inr mem)
    obtain ⟨fi,ei⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨fj,ej⟩ := List.getElem?_eq_some_iff.mp hy
    have nd : (slots).Nodup := by decide
    have ix := (List.Nodup.getElem_inj_iff nd).mp (ei.trans ej.symm)
    have same : (calls (κ.val/3)).ptr a = (calls (ν.val/3)).ptr a := by
      have eq := (H.stream.2 _ (H.stream.index κ.isLt)).1.trans
        (H.stream.2 _ (H.stream.index ν.isLt)).1.symm
      have at_i := congrArg (·[i]?) eq
      simp only [Batch.scratch,List.getElem?_map,hx,Option.map_some,Option.some.injEq] at at_i
      exact (Prod.mk.inj at_i).1
    exact ⟨ix,.inl fi,bx.trans (same.trans by'.symm),same⟩

theorem byte_eq_iff (ho : o < (calls (κ.val/3)).bytes a) (hp : p < (calls (ν.val/3)).bytes b) :
    (I).byte (some κ.val,arrayLoc S.launches[κ].ℓ (calls (κ.val/3)) a o) =
    (I).byte (some ν.val,arrayLoc S.launches[ν].ℓ (calls (ν.val/3)) b p) ↔
    a = b ∧ o = p ∧ (κ.val/3 = ν.val/3 ∨ a ∈ slots) := by
  obtain ⟨i,A,hi,la,ua,ea⟩ := H.array_heap κ a
  obtain ⟨j,B,hj,lb,ub,eb⟩ := H.array_heap ν b
  have ma : (S.launches[κ.val]'κ.isLt).memory = memory (κ.val/3) := (H.stream.at_index κ.isLt).2.2.2.2.2.1
  have mb : (S.launches[ν.val]'ν.isLt).memory = memory (ν.val/3) := (H.stream.at_index ν.isLt).2.2.2.2.2.1
  rw [ea _ ho,eb _ hp,Launches.byte_heap (List.getElem?_eq_getElem κ.isLt),
    Launches.byte_heap (List.getElem?_eq_getElem ν.isLt),ma,mb]
  constructor
  · intro h
    obtain ⟨hm,off⟩ := Loc.heap.inj (Prod.mk.inj h).2
    obtain ⟨rfl,small|same⟩ := memory_eq hm
    · obtain ⟨hx,bx⟩ := H.cache_slot hi la ua (Nat.zero_lt_of_lt ho) (.inl small)
      obtain ⟨hy,by'⟩ := H.cache_slot hj lb ub (Nat.zero_lt_of_lt hp) (.inl small)
      exact ⟨Option.some.inj (hx.symm.trans hy),by omega,.inr (List.mem_of_getElem? hx)⟩
    · rw [H.same_allocs same] at hi
      obtain rfl := Option.some.inj (hi.symm.trans hj)
      rw [same] at la ua off ho
      obtain rfl : a = b := by
        by_contra ne
        rcases (H.inputs ν).separate a b ne with g|g <;> omega
      exact ⟨rfl,by omega,.inl same⟩
  · rintro ⟨rfl,rfl,h⟩
    obtain ⟨rfl,hh,base,ptr⟩ := H.same_slot hi hj la ua lb ub
      (Nat.zero_lt_of_lt ho) (Nat.zero_lt_of_lt hp) h
    rw [base,ptr]
    rcases hh with h|h
    · rw [memory_cache h,memory_cache h]
    · rw [h]

variable {t u : S.Thread}

private theorem heap_address (hi : S.launches[t.1].ℓ.allocs[i]? = some A)
    (hm : 0 < m) {y : Nat}
    (loc : arrayLoc S.launches[t.1].ℓ (calls (t.1.val/3)) a o = .heap i y) :
    S.host.address (arrayBytes (S:=S) S.launches[t.1].ℓ (calls (t.1.val/3)) t a o m) = some A.base := by
  have head : (arrayBytes (S:=S) S.launches[t.1].ℓ (calls (t.1.val/3)) t a o m)[0]? =
      some (some t.1.val,.heap i y) := by
    rw [arrayBytes,List.getElem?_map,List.getElem?_range hm,Option.map_some,Nat.add_zero,loc]
  generalize arrayBytes (S:=S) S.launches[t.1].ℓ (calls (t.1.val/3)) t a o m = ls at head ⊢
  cases ls with
  | nil => contradiction
  | cons l ls =>
    obtain rfl := Option.some.inj head
    have ordinary := (H.stream.at_index t.1.isLt).2.2.1
    rw [Launches.address_heap (List.getElem?_eq_getElem t.1.isLt) ordinary]
    change ((S.launches[t.1].ℓ.allocs[i]?).elim 0 (·.base) |> some) = _
    rw [hi]
    rfl

theorem address_eq (ho : o < (calls (t.1.val/3)).bytes a) (hp : p < (calls (u.1.val/3)).bytes a)
    (hm : 0 < m) (hr : 0 < r) (h : t.1.val/3 = u.1.val/3 ∨ a ∈ slots) :
    S.host.address (arrayBytes (S:=S) S.launches[t.1].ℓ (calls (t.1.val/3)) t a o m) =
    S.host.address (arrayBytes (S:=S) S.launches[u.1].ℓ (calls (u.1.val/3)) u a p r) := by
  obtain ⟨i,A,hi,la,ua,ea⟩ := H.array_heap t.1 a
  obtain ⟨j,B,hj,lb,ub,eb⟩ := H.array_heap u.1 a
  obtain ⟨_,_,base,_⟩ := H.same_slot hi hj la ua lb ub
    (Nat.zero_lt_of_lt ho) (Nat.zero_lt_of_lt hp) h
  rw [H.heap_address (t:=t) hi hm (ea o ho), H.heap_address (t:=u) hj hr (eb p hp), base]

variable {e f : H.E}

theorem array_fp {q k op} (he : o+m ≤ (calls (t.1.val/3)).bytes a)
    (ev : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a o m,op⟩)) :
    ∃ ls, bytesAt S.launches[t.1].ℓ ((calls (t.1.val/3)).ptr a+o) m = some ls ∧
      H.X.fp e = ls.map (fun l => S.host.mapped.getD (fun x => (x,0)) (some t.1.val,l) |>.1) := by
  refine ⟨_,H.bytesAt_eq (κ:=t.1) he,?_⟩
  rw [fp_own ev]
  simp only [Ev.fp,arrayBytes,List.map_map]
  rfl

theorem overlap {q k op q' k' op'} (ho : o+m ≤ (calls (t.1.val/3)).bytes a)
    (hp : p+r ≤ (calls (u.1.val/3)).bytes b)
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a o m,op⟩))
    (hf : H.X.ev f = .own u q' k' (.acc ⟨arrayBytes (S:=S) S.launches[u.1].ℓ
      (calls (u.1.val/3)) u b p r,op'⟩))
    (h : H.X.Overlap e f) :
    a = b ∧ o < p+r ∧ p < o+m ∧ (t.1.val/3 = u.1.val/3 ∨ a ∈ slots) ∧
      H.X.address e = H.X.address f := by
  obtain ⟨l,le,lf⟩ := h
  simp only [In,fp_own he,fp_own hf,Ev.fp,arrayBytes,List.map_map,List.mem_map,List.mem_range,
    Function.comp_apply] at le lf
  obtain ⟨i,hi,ei⟩ := le
  obtain ⟨j,hj,ej⟩ := lf
  obtain ⟨rfl,off,lifetime⟩ := (H.byte_eq_iff (κ:=t.1) (ν:=u.1) (a:=a) (b:=b) (o:=o+i) (p:=p+j)
    (by omega) (by omega)).mp (ei.trans ej.symm)
  refine ⟨rfl,by omega,by omega,lifetime,?_⟩
  rw [address_own he,address_own hf]
  exact H.address_eq (t:=t) (u:=u) (a:=a) (o:=o) (p:=p) (m:=m) (r:=r)
    (by omega) (by omega) (by omega) (by omega) lifetime

/-- Express overlap in words, including a four-word vector against a scalar. -/
theorem overlap_indices {q k op q' k' op'} (ho : o+m ≤ (calls (t.1.val/3)).length a)
    (hp : p+r ≤ (calls (u.1.val/3)).length b)
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a (a.width*o) (a.width*m),op⟩))
    (hf : H.X.ev f = .own u q' k' (.acc ⟨arrayBytes (S:=S) S.launches[u.1].ℓ
      (calls (u.1.val/3)) u b (b.width*p) (b.width*r),op'⟩))
    (h : H.X.Overlap e f) :
    a = b ∧ o < p+r ∧ p < o+m ∧ (t.1.val/3 = u.1.val/3 ∨ a ∈ slots) ∧
      H.X.address e = H.X.address f := by
  have lo := Nat.mul_le_mul_left a.width ho
  have hi := Nat.mul_le_mul_left b.width hp
  rw [Nat.mul_add] at lo hi
  obtain ⟨rfl,fst,snd,last⟩ := H.overlap lo hi he hf h
  rw [← Nat.mul_add] at fst snd
  exact ⟨rfl,lt_of_not_ge (fun h => fst.not_ge (Nat.mul_le_mul_left _ h)),
    lt_of_not_ge (fun h => snd.not_ge (Nat.mul_le_mul_left _ h)),last⟩

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.byte_eq_iff
#print axioms Lachesis.SpeculativeTree.History.overlap
#print axioms Lachesis.SpeculativeTree.History.overlap_indices

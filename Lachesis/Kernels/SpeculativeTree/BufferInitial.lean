import Kernels.SpeculativeTree.BufferMapped
import Kernels.SpeculativeTree.BufferWord
import Proofs.Kit.Param

/-! # Sources for a global read

Handle a read of the initial word and a read of one preceding store
separately. Both work byte by byte, so an overlapping writer can have
a different width. -/

namespace Lachesis.SpeculativeTree.History
open Front Exec

variable {S : Launches} {ds : List KDecoded} {n : Nat} {calls : Nat → Batch}
  (H : History S ds n calls)
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host
include H

omit H in
private theorem word_bound {x : Batch} {a : Tensor} {i : Nat} (hi : i < x.length a) :
    a.width*i + a.width ≤ x.bytes a := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hi

theorem input_word (κ : Fin S.launches.length) (a : Tensor) (i : Nat)
    (ha : a ∈ [Tensor.target,.coins,.finalCoin]) (hi : i < (calls (κ.val/3)).length a) :
    S.launches[κ].ℓ.Holds ((calls (κ.val/3)).addr a i) a.width
      (S.launches[κ].ℓ.word ((calls (κ.val/3)).addr a i)) ∧
    S.launches[κ].ℓ.word ((calls (κ.val/3)).addr a i) < 256^a.width := by
  have width : a.width = 4 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl <;> rfl
  rw [width]
  apply written_word (H.admits κ) ((H.inputs κ).written a ha) (Nat.le_add_right ..)
  rw [Nat.add_assoc,← width]
  exact Nat.add_le_add_left (word_bound hi) _

variable {κ : Fin S.launches.length} {t u : S.Thread} {a : Tensor}
  {e w : H.E} {i z o m : Nat} {v : Val}

theorem array_space {q k op}
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a o m,op⟩))
    (hb : o+m ≤ (calls (t.1.val/3)).bytes a) :
    ∀ l ∈ H.X.fp e, H.X.space l = .global := by
  rw [fp_own he]
  simp only [Ev.fp,arrayBytes,List.map_map,List.mem_map,List.mem_range,Function.comp_apply]
  rintro l ⟨j,hj,rfl⟩
  obtain ⟨_,_,_,_,_,heap⟩ := allocLoc_byte (H.array_loc t.1 a (o+j) (by omega))
  rw [heap,Launches.byte_heap (List.getElem?_eq_getElem t.1.isLt),H.graph.space]
  rfl

private theorem initial_byte {p j : Nat} {l : Loc}
    (hv : S.launches[κ].ℓ.Holds p m z) (hj : j < m)
    (hl : S.launches[κ].ℓ.allocLoc 1 (p+j) = some l) :
    S.prog.init ((I).byte (some κ.val,l)) = .num (z / 256^j % 256) := by
  have local_val := KLaunch.Holds.init (H.admits κ) hv hj hl
  obtain ⟨idx,A,hA,_,_,rfl⟩ := allocLoc_byte hl
  have mem := (H.accepts.2.1 _ (List.getElem_mem κ.isLt)).2.2.2.1 idx A hA
  rw [Launches.byte_heap (List.getElem?_eq_getElem κ.isLt)]
  simp only [KLaunch.init,Loc.init,hA,Option.bind_some,mem] at local_val
  exact local_val

theorem load_init {q k s}
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a (a.width*i) a.width,.read s .ret v⟩))
    (hb : i < (calls (t.1.val/3)).length a)
    (hv : S.launches[t.1].ℓ.Holds ((calls (t.1.val/3)).addr a i) a.width z)
    (hz : z < 256^a.width)
    (hi : ∀ w l, H.X.rf w l e → H.X.IsInit w) : v = .num z := by
  have hr : H.X.Reads e := by simp [Reads,acc?,he,Op.reads]
  have len : (H.X.fp e).length = a.width := by rw [fp_own he]; simp [Ev.fp,arrayBytes]
  have bits : ∀ l ∈ H.X.fp e, (H.X.space l).bits = 8 := by
    intro l hl
    rw [H.array_space he (word_bound hb) _ hl]; rfl
  obtain ⟨y,hy,eq⟩ := rv_of_inits H.ok hr rfl z hi (by
    intro j l x w hj hw
    have lt := (List.getElem?_eq_some_iff.mp hj).1
    rw [len] at lt
    rw [fp_own he] at hj
    simp only [Ev.fp,arrayBytes,List.map_map,List.getElem?_map,List.getElem?_range lt,
      Option.map_some,Option.some.injEq,Function.comp_apply] at hj
    subst l
    rw [H.graph.initial_value hw]
    apply H.initial_byte (κ:=t.1) hv lt
    rw [Batch.addr,Nat.add_assoc]
    exact H.array_loc t.1 a _ (by have := word_bound hb; omega)) bits
  have small := H.ok.rv_num_lt hr hy
  rw [width_sum bits,len,pow_mul] at small
  change y < 256^a.width at small
  rw [len,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt hz] at eq
  rw [eq] at hy
  simpa [rv,acc?,he,Op.rv?] using hy

theorem read_from_init
    (after : ∀ y, H.X.Writes y → ¬H.X.IsInit y → H.X.Overlap e y → H.X.Cause e y) :
    ∀ y l, H.X.rf y l e → H.X.IsInit y := by
  intro y l rf
  obtain ⟨write,_,hy,he⟩ := H.ok.wf.rf_wf _ _ _ rf
  by_contra ni
  exact H.ok.not_cause_rf rf (after y write ni ⟨l,he,hy⟩)

theorem read_from_noninit (write : H.X.Writes w) (ni : ¬H.X.IsInit w)
    (ne : w ≠ e) (cause : H.X.Cause w e)
    (covers : ∀ l, H.X.In e l → H.X.In w l)
    (others : ∀ y, H.X.Writes y → ¬H.X.IsInit y → y ≠ w → H.X.Overlap e y →
      H.X.Cause y w ∨ H.X.Cause e y) :
    ∀ y l, H.X.rf y l e → y = w := by
  intro y l rf
  obtain ⟨wr,_,hy,he⟩ := H.ok.wf.rf_wf _ _ _ rf
  have hw := covers l he
  have not_init : ¬H.X.IsInit y := fun h => H.ok.no_read_init rf h write hw ni ne cause
  by_contra diff
  rcases others y wr not_init diff ⟨l,he,hy⟩ with before|after
  · exact H.ok.no_read_overwritten rf write hw (Ne.symm diff) ne cause
      (H.ok.co_of_cause wr write ⟨l,hy,hw⟩ diff before)
  · exact H.ok.not_cause_rf rf after

/-- The source need not have been the only writer. In particular, a cache
word can have a preceding version from every earlier call. The chunk
launch uses only the low four bytes of an eight-byte metadata word. -/
theorem load_store {q k s q' k' s'}
    (he : H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ
      (calls (t.1.val/3)) t a (a.width*i) m,.read s .ret v⟩))
    (hw : H.X.ev w = .own u q' k' (.acc ⟨arrayBytes (S:=S) S.launches[u.1].ℓ
      (calls (u.1.val/3)) u a (a.width*i) a.width,.write s' z⟩))
    (hb : i < (calls (t.1.val/3)).length a) (hb' : i < (calls (u.1.val/3)).length a)
    (hm : m ≤ a.width) (hz : z < 256^m)
    (life : t.1.val/3 = u.1.val/3 ∨ a ∈ [Tensor.metadata,.sums,.valid])
    (cause : H.X.Cause w e)
    (others : ∀ y, H.X.Writes y → ¬H.X.IsInit y → y ≠ w → H.X.Overlap e y →
      H.X.Cause y w ∨ H.X.Cause e y) : v = .num z := by
  have hr : H.X.Reads e := by simp [Reads,acc?,he,Op.reads]
  have wr : H.X.Writes w := by rw [Writes,acc?,hw]; rfl
  have ne : w ≠ e := by intro h; subst w; rw [he] at hw; simp at hw
  have len : (H.X.fp e).length = m := by rw [fp_own he]; simp [Ev.fp,arrayBytes]
  have fits : a.width*i + m ≤ (calls (t.1.val/3)).bytes a :=
    (Nat.add_le_add_left hm _).trans (word_bound hb)
  have same (j : Nat) (hj : j < (H.X.fp e).length) :
      (H.X.fp e)[j]? = (H.X.fp w)[j]? := by
    rw [len] at hj
    rw [fp_own he,fp_own hw]
    simp only [Ev.fp,arrayBytes,List.map_map,List.getElem?_map,List.getElem?_range hj,
      List.getElem?_range (hj.trans_le hm),Option.map_some,Option.some.injEq,Function.comp_apply]
    exact (H.byte_eq_iff (κ:=t.1) (ν:=u.1) (a:=a) (b:=a)
      (o:=a.width*i+j) (p:=a.width*i+j)
      (by omega) (by have := word_bound hb'; omega)).mpr ⟨rfl,rfl,life⟩
  have covers (l) (hl : H.X.In e l) : H.X.In w l := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hl
    exact List.mem_of_getElem? ((same j (List.getElem?_eq_some_iff.mp hj).1).symm.trans hj)
  have source := H.read_from_noninit wr (not_init_own hw) ne cause covers others
  have val : H.X.wv w = .num z := by simp [wv,acc?,hw]
  have bits8 : ∀ l ∈ H.X.fp e, (H.X.space l).bits = 8 := by
    intro l hl
    rw [H.array_space he fits l hl]; rfl
  have eq : H.X.rv e = v := by simp [rv,acc?,he,Op.rv?]
  rw [← eq]
  rcases H.ok.wf.rv_wf _ hr with ⟨_,y,l,rf,h⟩ | ⟨⟨n,h,lt⟩,part⟩
  · rw [source _ _ rf] at h
    exact h.trans val
  rw [width_sum bits8] at lt
  rw [h]
  refine congrArg Val.num (num_eq_of_parts (k:=8) lt (by rw [len,pow_mul]; exact hz) ?_)
  intro j hj
  have hl := List.getElem_mem hj
  obtain ⟨y,rf⟩ := H.ok.wf.rf_total _ _ hr hl
  obtain rfl := source _ _ rf
  have at_e := List.getElem?_eq_getElem hj
  have bits := bits8 _ hl
  have byte := (part _ _ rf).2 j j (Lachesis.bits z (8*j) 8) at_e
    ((same _ hj).symm.trans at_e) (by rw [val,bits,Val.part])
  rw [h,bits,Val.part,Option.some.injEq] at byte
  exact byte

end Lachesis.SpeculativeTree.History
#print axioms Lachesis.SpeculativeTree.History.load_init
#print axioms Lachesis.SpeculativeTree.History.load_store
#print axioms Lachesis.SpeculativeTree.History.input_word

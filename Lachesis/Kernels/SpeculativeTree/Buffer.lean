import Kernels.SpeculativeTree.History
import Proofs.Kit.Launches
import Proofs.Kit.Value.Final

/-! # The view of memory in each of the three launches

A view may be only part of an allocation. Its byte offset is measured
from the tensor pointer. The host memory map, by contrast, counts bytes
from the allocation base. -/

namespace Lachesis.SpeculativeTree
open Front Exec

def arrayLoc (k : KLaunch) (x : Batch) (a : Tensor) (o : Nat) : Loc :=
  (k.allocLoc 1 (x.ptr a + o)).getD (.heap 0 0)

variable {S : Launches} {ds : List KDecoded} {n : Nat} {calls : Nat → Batch}

def arrayBytes (k : KLaunch) (x : Batch) (t : S.Thread) (a : Tensor) (off m : Nat) :
    List (Option Nat × Loc) :=
  (List.range m).map fun j => (some t.1.val, arrayLoc k x a (off+j))

private theorem transfer {x : Batch} {k l : KLaunch} (h : l.allocs = k.allocs)
    (hi : x.Inputs k) : x.Inputs l := by
  have hh : l.Holds = k.Holds := by funext p w v; simp only [KLaunch.Holds,h]
  have hl (b p : Nat) (is : List Nat) : x.Links l b p is ↔ x.Links k b p is := by
    induction is generalizing p with
    | nil => simp only [Batch.Links,hh]
    | cons i is ih => simp only [Batch.Links,hh,ih]
  exact ⟨hi.batch, hi.width, hi.depth, hi.thresholds,
    by simpa only [KLaunch.Buffer,h] using hi.buffers, hi.vectors, hi.separate,
    by rw [h,hi.cache], by simpa only [KLaunch.Written,h] using hi.written,
    by simpa only [KLaunch.word,h] using hi.target, by rw [hh]; exact hi.zero,
    by rw [hh]; exact hi.predict, by rw [hh]; exact hi.path, hi.trees,
    by rw [hh]; exact hi.indices, fun b hb p hp => (hl ..).mpr (hi.children _ hb _ hp),
    by rw [hh]; exact hi.labels, by simpa only [KLaunch.word,h] using hi.coins,
    by simpa only [KLaunch.word,h] using hi.finalCoin⟩

private theorem member {κ : Fin S.launches.length} {j : Nat} (h : κ.val/3 = j)
    {a b c : Launched} (ha : S.launches[3*j]? = some a) (hb : S.launches[3*j+1]? = some b)
    (hc : S.launches[3*j+2]? = some c) : S.launches[κ] ∈ [a,b,c] := by
  rcases show κ.val = 3*j ∨ κ.val = 3*j+1 ∨ κ.val = 3*j+2 by omega with r | r | r
  · rw [← r,List.getElem?_eq_getElem κ.isLt,Option.some.injEq] at ha
    simp [ha]
  · rw [← r,List.getElem?_eq_getElem κ.isLt,Option.some.injEq] at hb
    simp [hb]
  · rw [← r,List.getElem?_eq_getElem κ.isLt,Option.some.injEq] at hc
    simp [hc]

namespace History
variable (H : History S ds n calls)
include H

theorem same_allocs {κ ν : Fin S.launches.length} (h : κ.val/3 = ν.val/3) :
    S.launches[κ].ℓ.allocs = S.launches[ν].ℓ.allocs := by
  obtain ⟨_, a, b, c, ha, hb, hc, _, hcall⟩ := H.stream.2 _ (H.stream.index ν.isLt)
  exact (hcall.ordinary _ (member h ha hb hc)).2.2.trans
    (hcall.ordinary _ (member (κ:=ν) rfl ha hb hc)).2.2.symm

theorem inputs (κ : Fin S.launches.length) : (calls (κ.val/3)).Inputs S.launches[κ].ℓ := by
  obtain ⟨_, a, b, c, ha, hb, hc, _, hcall⟩ := H.stream.2 _ (H.stream.index κ.isLt)
  exact transfer (hcall.ordinary _ (member (κ:=κ) rfl ha hb hc)).2.2 hcall.inputs

theorem array_loc (κ : Fin S.launches.length) (a : Tensor) (o : Nat)
    (ho : o < (calls (κ.val/3)).bytes a) :
    S.launches[κ].ℓ.allocLoc 1 ((calls (κ.val/3)).ptr a + o) =
      some (arrayLoc S.launches[κ].ℓ (calls (κ.val/3)) a o) := by
  obtain ⟨A,hA,lo,hi⟩ := ((H.inputs κ).buffers a).2.2
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hA
  have eq := allocLoc_eq _ hj (show A.base ≤ (calls (κ.val/3)).ptr a + o by omega)
    (show (calls (κ.val/3)).ptr a + o + 1 ≤ A.base + A.size by omega) (Nat.mod_one _) Nat.one_pos
    (fun i B hi => (H.admits κ).apart i j B A hi hj)
  rw [arrayLoc,eq,Option.getD_some]

variable (t : S.Thread)
omit H in
theorem locate (w al p) : (S.prog.env t).locate w al p =
    (S.launches[t.1].ℓ.locate S.launches[t.1].d t.2.1 t.2.2 w al p).map (fun l => (some t.1.val, l)) := by
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem global_none (κ : Fin S.launches.length) (c u k p : Nat) :
    (S.launches[κ].d.vars S.launches[κ].ℓ.dyn).locate c u .global k p = none := by
  rw [KDecoded.vars_locate _ _ (by decide)]
  cases h : S.launches[κ].d.V.locate c u .global k p with
  | none => rfl
  | some l =>
    unfold Vars.locate at h
    obtain ⟨v,hv,_⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨hm,hs⟩ := List.mem_filter.mp hv
    exact ((H.accepts.2.1 _ (List.getElem_mem κ.isLt)).2.2.1 v hm (by simpa using hs)).elim

private theorem at_heap {w : Win} (hw : w = .generic ∨ w = .sp .global)
    (a : Tensor) {o k : Nat} (hk : 0 < k) (hal : ((calls (t.1.val/3)).ptr a+o) % k = 0)
    (he : o+k ≤ (calls (t.1.val/3)).bytes a) :
    (S.prog.env t).locate w k ((calls (t.1.val/3)).ptr a+o) =
      some (some t.1.val,arrayLoc S.launches[t.1].ℓ (calls (t.1.val/3)) a o) := by
  obtain ⟨A,hA,lo,hi⟩ := ((H.inputs t.1).buffers a).2.2
  have ha := H.admits t.1
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hA
  have loc := allocLoc_eq _ hj (show A.base ≤ (calls (t.1.val/3)).ptr a+o by omega)
    (show (calls (t.1.val/3)).ptr a+o+k ≤ A.base + A.size by omega) hal hk
    (fun i B hi => ha.apart i j B A hi hj)
  have one := allocLoc_eq _ hj (show A.base ≤ (calls (t.1.val/3)).ptr a+o by omega)
    (show (calls (t.1.val/3)).ptr a+o+1 ≤ A.base + A.size by omega) (Nat.mod_one _) Nat.one_pos
    (fun i B hi => ha.apart i j B A hi hj)
  rw [arrayLoc, one, Option.getD_some, locate]
  have hn := H.global_none t.1 t.2.1 t.2.2 k ((calls (t.1.val/3)).ptr a + o)
  rcases hw with rfl|rfl
  · have win (s : Space) (b0 y : Nat)
        (h : genericWindow (PTX.vol S.launches[t.1].ℓ.cluster) s = some (b0,y)) :
        ¬(b0 ≤ (calls (t.1.val/3)).ptr a+o ∧ (calls (t.1.val/3)).ptr a+o-b0 < y) := by
      have := ha.windows A hA s b0 y h
      omega
    have hs := win .shared sharedGeneric (PTX.vol S.launches[t.1].ℓ.cluster * PTX.ctaSharedWindow) rfl
    have hl := win .local localGeneric slotSpace rfl
    simp only [KLaunch.locate, Vars.locateIn_generic, KLaunch.clusters, hs, hl, ↓reduceIte, hn, loc]
    rfl
  · simp only [KLaunch.locate, Vars.locateIn, hn, loc]; rfl

theorem bytes (a : Tensor) (t : S.Thread) {sp : Win} (hw : sp = .generic ∨ sp = .sp .global)
    {off m : Nat} (hm : 0 < m) (hal : ((calls (t.1.val/3)).ptr a + off) % m = 0)
    (he : off+m ≤ (calls (t.1.val/3)).bytes a) :
    (S.prog.env t).bytes sp m m ((calls (t.1.val/3)).ptr a + off) =
      some (arrayBytes (S := S) S.launches[t.1].ℓ (calls (t.1.val/3)) t a off m) ∧
    (calls (t.1.val/3)).ptr a + off < 2^64 := by
  constructor
  · simp only [Env.bytes, H.at_heap t hw a hm hal he, Option.isSome_some, guard,
      ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    apply mapM_some
    intro i hi
    rw [Nat.add_assoc]
    exact H.at_heap t hw a Nat.one_pos (Nat.mod_one _) (by have := List.mem_range.mp hi; omega)
  · obtain ⟨A,hA,_,hi⟩ := ((H.inputs t.1).buffers a).2.2
    have := (H.admits t.1).below A hA
    omega

theorem bytesAt_eq {κ : Fin S.launches.length} {a : Tensor} {o m : Nat}
    (he : o+m ≤ (calls (κ.val/3)).bytes a) :
    bytesAt S.launches[κ].ℓ ((calls (κ.val/3)).ptr a+o) m =
      some ((List.range m).map fun j => arrayLoc S.launches[κ].ℓ (calls (κ.val/3)) a (o+j)) := by
  apply mapM_some
  intro j hj
  rw [Nat.add_assoc]
  exact H.array_loc _ _ _ (by have := List.mem_range.mp hj; omega)

end History
end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.History.bytes

import Kernels.FA4SplitContext.History
import Proofs.Kit.Value.Observe
import Proofs.Kit.Launches

/-! # Addressing the call's arrays

All three kernels see the same heap allocations. Within an array, byte offsets
need not be allocation offsets, since several arrays can share a workspace. -/

namespace Lachesis.FA4SplitContext
open Front Exec

def arrayLoc (c : Call) (k : KLaunch) (x : Buffer) (o : Nat) : Loc :=
  (k.allocLoc 1 (c.base x + o)).getD (.heap 0 0)

def arrayBytes (c : Call) (k : KLaunch) (x : Buffer) (off n : Nat) : List Loc :=
  (List.range n).map fun j => arrayLoc c k x (off+j)

variable {c : Call} {S : Launches} {p f a : Launched}

namespace History
variable (H : History c S p f a)

include H

theorem member (κ : Fin S.launches.length) : S.launches[κ] ∈ [p,f,a] := by
  rw [← H.launches]
  exact List.getElem_mem κ.isLt

theorem same_allocs (κ : Fin S.launches.length) : S.launches[κ].ℓ.allocs = p.ℓ.allocs := by
  have hl := H.member κ
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with h|h|h
  · rw [h]
  · rw [h,H.contract.same.1]
  · rw [h,H.contract.same.2]

theorem first_admits : p.ℓ.Admits p.d :=
  (H.accepts.2.1 _ (by rw [H.launches]; simp)).2.1

theorem array_loc (x : Buffer) (o : Nat) (ho : o < c.bytes x) :
    p.ℓ.allocLoc 1 (c.base x + o) = some (arrayLoc c p.ℓ x o) := by
  obtain ⟨A,hA,lo,hi⟩ := (H.contract.arrays x).2
  obtain ⟨j,hj,hA⟩ := List.getElem_of_mem hA
  have hj' := (List.getElem?_eq_getElem hj).trans (congrArg some hA)
  have eq := allocLoc_eq _ hj' (show A.base ≤ c.base x + o by omega)
    (show c.base x + o + 1 ≤ A.base + A.size by omega) (Nat.mod_one _) Nat.one_pos
    (fun i B hi => H.first_admits.apart i j B A hi hj')
  simp [arrayLoc,eq]

theorem bytes (x : Buffer) {off n : Nat} (he : off+n ≤ c.bytes x) :
    bytesAt p.ℓ (c.base x + off) n = some (arrayBytes c p.ℓ x off n) := by
  unfold bytesAt arrayBytes
  apply mapM_some
  intro j hj
  rw [Nat.add_assoc]
  exact H.array_loc x _ (by have := List.mem_range.mp hj; omega)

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

private theorem at_heap {w : Win} (hw : w = .sp .global ∨ w = .generic)
    (x : Buffer) {o k : Nat} (hk : 0 < k) (hal : (c.base x+o) % k = 0)
    (he : o+k ≤ c.bytes x) :
    (S.prog.env t).locate w k (c.base x+o) = some (some t.1.val,arrayLoc c p.ℓ x o) := by
  obtain ⟨A,hA,lo,hi⟩ := (H.contract.arrays x).2
  have ha := H.admits t.1
  rw [← H.same_allocs t.1] at hA
  obtain ⟨j,hj,hA⟩ := List.getElem_of_mem hA
  have hA := (List.getElem?_eq_getElem hj).trans (congrArg some hA)
  have loc := allocLoc_eq _ hA (show A.base ≤ c.base x+o by omega)
    (show c.base x+o+k ≤ A.base + A.size by omega) hal hk
    (fun i B hi => ha.apart i j B A hi hA)
  have one := allocLoc_eq _ hA (show A.base ≤ c.base x+o by omega)
    (show c.base x+o+1 ≤ A.base + A.size by omega) (Nat.mod_one _) Nat.one_pos
    (fun i B hi => ha.apart i j B A hi hA)
  have same : S.launches[t.1].ℓ.allocLoc = p.ℓ.allocLoc := by
    funext al n
    simp only [KLaunch.allocLoc,H.same_allocs]
  rw [same] at one
  unfold arrayLoc
  rw [one, Option.getD_some]
  rw [locate]
  have hn := H.global_none t.1 t.2.1 t.2.2 k (c.base x + o)
  rcases hw with rfl|rfl
  · simp only [KLaunch.locate, Vars.locateIn, hn, loc]; rfl
  · have win (s : Space) (b0 y : Nat)
        (h : genericWindow (PTX.vol S.launches[t.1].ℓ.cluster) s = some (b0,y)) :
        ¬(b0 ≤ c.base x+o ∧ c.base x+o-b0 < y) := by
      have := ha.windows A (List.mem_of_getElem? hA) s b0 y h
      omega
    have hs := win .shared sharedGeneric (PTX.vol S.launches[t.1].ℓ.cluster * PTX.ctaSharedWindow) rfl
    have hl := win .local localGeneric slotSpace rfl
    simp only [KLaunch.locate, Vars.locateIn_generic, KLaunch.clusters, hs, hl, ↓reduceIte, hn, loc]
    rfl

theorem array_bytes (x : Buffer) (t : S.Thread) {sp : Win} (hsp : sp = .generic ∨ sp = .sp .global)
    {off n : Nat} (hn : 0 < n) (hal : (c.base x + off) % n = 0) (he : off+n ≤ c.bytes x) :
    (S.prog.env t).bytes sp n n (c.base x + off) = some ((arrayBytes c p.ℓ x off n).map (some t.1.val, ·)) ∧
    c.base x + off < 2^64 := by
  constructor
  · simp only [Env.bytes, H.at_heap t hsp.symm x hn hal he, Option.isSome_some, guard,
      ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
    rw [arrayBytes,List.map_map]
    apply mapM_some
    intro i hi
    rw [Nat.add_assoc]
    exact H.at_heap t hsp.symm x Nat.one_pos (Nat.mod_one _) (by have := List.mem_range.mp hi; omega)
  · obtain ⟨A,hA,_,hi⟩ := (H.contract.arrays x).2
    have := H.first_admits.below A hA
    omega

end History
end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.History.array_bytes

import Kernels.FA4SplitContext.CScanValue
import Kernels.FA4SplitContext.Publish

/-! # Splitting a sixteen-byte read into its four published words

The sources of a vector need not be one event. Each published word
has a collection of four last writes, possibly repeated. The read
takes precisely these four bytes at its corresponding displacement.
-/

namespace Lachesis.FA4SplitContext
open Front Exec

variable {S : Launches}

section
variable {E I} {X : Exec (ids I (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E}
    {k : KLaunch} {who addr v r ls} (once : Once k X who addr 4 v) (ok : X.Admitted)
    (bytes : bytesAt k addr 4 = some ls)
    (seen : ∀ l ∈ ls.map (none,·), ∃ w, X.rf w l r ∧ ¬X.IsInit w)

include once ok bytes seen in
theorem Once.number {l w} (mem : l ∈ ls.map (none,·)) (rf : X.rf w l r) :
    (X.wv w).obj = false := by
  have src := once.sources ok bytes seen
  obtain ⟨zs,eq,last,_⟩ := once
  have same : zs = ls := Option.some.inj (eq.symm.trans bytes)
  subst zs
  have final := (last v).mpr rfl
  unfold Ends at final
  rw [← src] at final
  rcases final with ⟨bad,_⟩|⟨_,parts⟩
  · cases bad
  exact (parts w l ⟨mem,rf⟩).1

private theorem part_field (u off i : Nat) (hi : i < 4) :
    (Val.num (u.field off 4)).part 8 i = (Val.num u).part 8 (off+i) := by
  rw [part_eight,part_eight,History.field_byte hi]

include once ok bytes seen in
theorem Once.slice {u off : Nat} (rd : X.Reads r) (num : X.rv r = .num u)
    (size : ∀ l ∈ ls.map (none,·), (X.space l).bits = 8)
    (inside : ∀ i l, (ls.map (none,·))[i]? = some l → (X.fp r)[off+i]? = some l) :
    u.field off 4 = v := by
  have src := once.sources ok bytes seen
  obtain ⟨zs,eq,last,_⟩ := once
  have same : zs = ls := Option.some.inj (eq.symm.trans bytes)
  subst zs
  have len : ls.length = 4 := (mapM_getElem? bytes).1.trans List.length_range
  have val := ok.wf.rv_wf r rd
  rw [num] at val
  rcases val with ⟨bad,_⟩ | ⟨_,parts⟩
  · cases bad
  apply (last _).mp
  unfold Ends
  rw [← src]
  refine .inr ⟨⟨u.field off 4,rfl,?_⟩,?_⟩
  · rw [width_sum size,List.length_map,len]
    exact Nat.mod_lt _ (by decide : 0 < 256^4)
  rintro z l ⟨mem,rf⟩
  refine ⟨(parts z l rf).1,?_⟩
  intro i j x hi hj hv
  have lim := (List.getElem?_eq_some_iff.mp hi).1
  rw [List.length_map,len] at lim
  have got := (parts z l rf).2 (off+i) j x (inside i l hi) hj hv
  rw [size l mem,part_field _ _ _ lim]
  rwa [size l mem] at got

end

namespace History
open Combine

variable {c : Call} {p f a : Launched} (H : History c S p f a)
  {t : S.Thread} {y i : H.E} {q : S.Thread × Nat} {k : Nat} {v : Val}
  {off n : Nat} {x : Buffer} {w : Nat → Nat}

include H in
set_option maxHeartbeats 1300000 in
theorem combine_value
    (size : n = 4 ∨ n = 16) (bound : off+n ≤ c.bytes x)
    (issue : H.X.ev i = .own t q k (.issue .cpAsync))
    (rd : H.X.ev y = .unit i ⟨source c p.ℓ x off n,.read .weak (.feed .src) v⟩)
    (ht : t.1.val = 2)
    (published : ∀ j < n/4, ∃ b, Once f.ℓ H.X (1,b) (c.base x+off+4*j) 4 (w j))
    (store : ∀ l, H.X.In y l → ∀ z, H.X.Writes z → ¬H.X.IsInit z → H.X.In z l → H.X.IsThread z) :
    ∃ u, v = .num u ∧ ∀ j < n/4, u.field (4*j) 4 = w j := by
  have fp : H.X.fp y = (arrayBytes c p.ℓ x off n).map (none,·) := by
    rw [fp_unit rd]
    exact H.heap_names (i:=2) (by simp [H.launches]) (fun _ => bytesAt.heap (H.bytes x bound))
  have reads : H.X.Reads y := by simp [Reads,acc?,rd,Op.reads]
  have rv : H.X.rv y = v := by simp [rv,acc?,rd,Op.rv?]
  let ls (j : Nat) := arrayBytes c p.ℓ x (off+4*j) 4
  have bs (j : Nat) (hj : j < n/4) :
      bytesAt f.ℓ (c.base x+off+4*j) 4 = some (ls j) := by
    rw [Nat.add_assoc]
    simpa only [ls,bytesAt,KLaunch.allocLoc,H.contract.same.1] using
      H.bytes x (off:=off+4*j) (n:=4) (by omega)
  have inside (j : Nat) (hj : j < n/4) (s : Nat) (l : Option Nat × Loc)
      (hs : ((ls j).map (none,·))[s]? = some l) :
      (H.X.fp y)[4*j+s]? = some l := by
    have lim := (List.getElem?_eq_some_iff.mp hs).1
    simp only [ls,arrayBytes,List.length_map,List.length_range] at lim
    rw [fp]
    simp only [ls,arrayBytes,List.getElem?_map,List.getElem?_range lim,
      List.getElem?_range (show 4*j+s < n by omega),Option.map_some,Nat.add_assoc] at hs ⊢
    exact hs
  have seen (j : Nat) (hj : j < n/4) :
      ∀ l ∈ (ls j).map (none,·), ∃ w, H.X.rf w l y ∧ ¬H.X.IsInit w := by
    intro l hl
    obtain ⟨s,hs⟩ := List.mem_iff_getElem?.mp hl
    have atY : H.X.In y l := List.mem_of_getElem? (inside j hj s l hs)
    obtain ⟨_,_,z,rf,hz,_⟩ := H.partial_byte size bound issue rd ht atY
      (fun a ha => by obtain ⟨b,hb⟩ := published a ha; exact ⟨b,_,hb⟩) (store l atY)
    exact ⟨z,rf,hz⟩
  rcases H.ok.wf.rv_wf y reads with ⟨obj,z,l,rf,eq⟩ | ⟨⟨u,num,_⟩,_⟩
  · have mem := (H.ok.wf.rf_wf _ _ _ rf).2.2.2
    rw [In,fp] at mem
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg
    have small := List.mem_range.mp hs
    have hj : s/4 < n/4 := by omega
    obtain ⟨b,once⟩ := published _ hj
    have inWord : ((none : Option Nat),arrayLoc c p.ℓ x (off+s)) ∈ (ls (s/4)).map (none,·) := by
      refine List.mem_map.mpr ⟨_,?_,rfl⟩
      refine List.mem_map.mpr ⟨s%4,List.mem_range.mpr (by omega),?_⟩
      rw [show off+4*(s/4)+s%4 = off+s by omega]
    rw [eq,once.number H.ok (bs _ hj) (seen _ hj) inWord rf] at obj
    cases obj
  refine ⟨u,rv.symm.trans num,?_⟩
  intro j hj
  obtain ⟨b,once⟩ := published j hj
  refine once.slice H.ok (bs _ hj) (seen _ hj) reads num ?_ (inside j hj)
  intro l hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  rw [H.graph.space]
  rfl

end History
end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.History.combine_value

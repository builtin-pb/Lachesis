import Kernels.FA4SplitContext.CombineUnique

/-! # Publication of a component inside a result word -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i k b n j off d v : Nat}
  {e w : H.E} {l : Location} {x : Buffer}

theorem target_owned (access : Accesses c f.ℓ H.X c.count) (A : Active c t b)
    (T : Target c t b x off j) {q} (hq : q < 4)
    (at_ : AtByte f.ℓ (c.base x+(off+q)) l) (wr : H.X.Writes w) (ni : ¬H.X.IsInit w)
    (hit : H.X.In w l) : (H.X.ctaOf w).1 = 2 := by
  have sp : H.X.space l = .global := by
    obtain ⟨_,_,rfl⟩ := at_
    rw [H.graph.space]
    rfl
  obtain ⟨y,r,hr,loc,where_⟩ := access.confined w l wr ni hit sp
  have bound := target_size H A T
  obtain ⟨rfl,_⟩ := AtByte.same H.contract (by omega) hr at_ loc
  cases T <;> exact where_

theorem published (F : Frame H) (G : Supply H) (U : H.Units) (all : ∀ t, H.Present t)
    (access : Accesses c f.ℓ H.X c.count) (A : Active c t b) (T : Target c t b x off j)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨source c p.ℓ x off 4,.write .weak v⟩))
    (sz : d+n ≤ 4) :
    Once f.ℓ H.X (2,t.2.1.val) (c.base x+(off+d)) n (v.field d n) := by
  have size := target_size H A T
  have fp : H.X.fp e = (arrayBytes c p.ℓ x off 4).map (none,·) := by
    exact H.array_fp (t:=t) (q:=(t,i)) (k:=0) (op:=.write .weak v) size (by rw [A.third]; exact ev)
  have wr : H.X.Writes e := by rw [Writes,acc?,ev]; rfl
  have distinct : (H.X.fp e).Nodup := by
    rw [fp]
    exact (bytesAt.distinct (H.bytes x size)).map (fun _ _ h => (Prod.mk.inj h).2)
  have bs : bytesAt f.ℓ (c.base x+(off+d)) n = some (arrayBytes c p.ℓ x (off+d) n) := by
    simpa only [bytesAt,KLaunch.allocLoc,H.contract.same.1] using
      H.bytes x (off:=off+d) (n:=n) (by omega)
  have slice : ∀ j l, (arrayBytes c p.ℓ x (off+d) n)[j]? = some l →
      (H.X.fp e)[d+j]? = some (none,l) := by
    intro j l hj
    have lim := (List.getElem?_eq_some_iff.mp hj).1
    simp only [arrayBytes,List.length_map,List.length_range] at lim
    simp only [fp,arrayBytes,List.getElem?_map,List.getElem?_range lim,
      List.getElem?_range (by omega : d+j < 4),Option.map_some,Nat.add_assoc] at hj ⊢
    rw [Option.some.inj hj]
  have sole : ∀ l ∈ arrayBytes c p.ℓ x (off+d) n, ∀ w, H.X.Writes w → ¬H.X.IsInit w →
      H.X.In w (none,l) → w = e := by
    intro l hl w ww ni hit
    obtain ⟨s,hs⟩ := List.mem_iff_getElem?.mp hl
    have atE : H.X.In e (none,l) := List.mem_of_getElem? (slice s l hs)
    obtain ⟨q,hq,loc⟩ := (H.combine_bytes size).2 e (fp_own ev) atE
    rw [Nat.add_assoc] at loc
    have cta := target_owned access A T hq loc ww ni hit
    obtain ⟨u,who,launch⟩ := H.by_thread ni
    exact unique F G U all (launch.symm.trans cta) A.third who (by simp [thOf,ev]) ww wr
      hit atE (by rw [H.graph.space]; rfl)
  have once := (H.publish ev bs distinct slice sole).1
  rw [A.third] at once
  exact once

end Lachesis.FA4SplitContext.Combine

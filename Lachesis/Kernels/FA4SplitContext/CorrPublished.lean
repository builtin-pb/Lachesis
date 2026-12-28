import Kernels.FA4SplitContext.CorrUnique

/-! # Publication of one FP32 in a scalar or paired store -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {w : H.E} {x : Buffer} {t : S.Thread}
  {q off n pc k d v : Nat} {B : Block c} {A : Nat → Nat → Factors}
  {F : Nat → Final} {z : Nat → Packed} {entry : Entry Location} {fp : List Location}

theorem Replayed.word (R : Replayed H) (G : Frame H) (ht : t.1.val=1)
    (T : B.Target t.2.2.val x off n pc k)
    (ev : H.X.ev w = .own t (t,q) 0
      (.acc ⟨(arrayBytes c p.ℓ x off n).map (some 1,·),.write .weak v⟩))
    (sz : d+4 ≤ n) : Once f.ℓ H.X (1,t.2.1.val) (c.base x+(off+d)) 4 (v.field d 4) := by
  have size := T.room H.contract
  have dest : x ∈ [Buffer.part,.logs] := by cases T <;> simp
  have fp : H.X.fp w = (arrayBytes c p.ℓ x off n).map (none,·) :=
    H.array_fp (t:=t) (q:=(t,q)) (k:=0) (op:=.write .weak v) size (by rw [ht]; exact ev)
  have wr : H.X.Writes w := by rw [Writes,acc?,ev]; rfl
  have distinct : (H.X.fp w).Nodup := by
    rw [fp]
    exact (bytesAt.distinct (H.bytes x size)).map (fun _ _ h => (Prod.mk.inj h).2)
  have bs : bytesAt f.ℓ (c.base x+(off+d)) 4 = some (arrayBytes c p.ℓ x (off+d) 4) := by
    simpa only [bytesAt,KLaunch.allocLoc,H.contract.same.1] using
      H.bytes x (off:=off+d) (n:=4) (by omega)
  have slice : ∀ j l, (arrayBytes c p.ℓ x (off+d) 4)[j]? = some l →
      (H.X.fp w)[d+j]? = some (none,l) := by
    intro j l hj
    have lim := (List.getElem?_eq_some_iff.mp hj).1
    simp only [arrayBytes,List.length_map,List.length_range] at lim
    simp only [fp,arrayBytes,List.getElem?_map,List.getElem?_range lim,
      List.getElem?_range (by omega : d+j < n),Option.map_some,Nat.add_assoc] at hj ⊢
    rw [Option.some.inj hj]
  have sole : ∀ l ∈ arrayBytes c p.ℓ x (off+d) 4, ∀ e, H.X.Writes e → ¬H.X.IsInit e →
      H.X.In e (none,l) → e = w := by
    intro l hl e ww ni hit
    obtain ⟨i,hi,loc⟩ := W15.belongs H (x:=x) (i:=off+d) (j:=4) (by omega) hl
    obtain ⟨s,hs⟩ := List.mem_iff_getElem?.mp hl
    exact R.unique G dest hi loc ww ni hit wr (not_init_own ev) (List.mem_of_getElem? (slice s l hs))
  have once := (H.publish ev bs distinct slice sole).1
  rw [ht] at once
  exact once

theorem Block.Site.realized (site : B.Site p.ℓ t F z entry)
    (P : Along 0 (B.trace p f t A F z) (H.runs t)) :
    ∃ (i : Nat) (m : Nat) (r : Dispatch.Record), (H.runs t)[i]? = some r ∧ entry.shape m r ∧ entry.reply r := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (site.mem (f:=f))
  have mem : B.ending p f t F z ⊆ B.trace p f t A F z := by
    rw [Block.separate]
    exact List.subset_append_right _ _
  obtain ⟨d,hd⟩ := List.mem_iff_getElem?.mp (mem (List.mem_of_getElem? hj))
  obtain ⟨r,hr,shape,reply⟩ := P.visit hd
  exact ⟨P.pos d,_,r,hr,shape,reply⟩

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Replayed.word

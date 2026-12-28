import Kernels.FA4SplitContext.MapProtectDomains
import Kernels.FA4SplitContext.MapChain

/-! # A write to any byte of a V descriptor belongs to the loader of its own CTA -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {w : H.E} {x i n : Nat} {l : Location}

theorem slot_byte (H : History c S p f a) (hx : x < c.slots) (fit : i+n ≤ 128)
    (mem : l ∈ slot c p.ℓ x i n) :
    ∃ d < n, ∃ y, l = (none,y) ∧ AtByte f.ℓ (c.base .maps + (128*x+i+d)) l := by
  obtain ⟨d,hd⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp hd).1
  simp only [slot,arrayBytes,List.length_map,List.length_range] at lt
  cases Option.some.inj ((slot_get lt).symm.trans hd)
  refine ⟨d,lt,_,rfl,_,?_,rfl⟩
  simpa only [KLaunch.allocLoc,H.contract.same.1] using H.array_loc .maps (128*x+i+d)
    (by change _ < 128*c.slots; omega)

set_option maxHeartbeats 900000 in
theorem slot_writer (F : Frame H) (R : ∀ t : S.Thread, t.1.val = 1 → Corr.Receipt H t)
    (hx : x < c.slots) (fit : i+n ≤ 128) (mem : l ∈ slot c p.ℓ x i n)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w l) :
    ∃ (t : S.Thread) (j k : Nat) (d : Access Location Empty .thread),
      t.1.val = 1 ∧ t.2.1.val = x ∧ t.2.2.val/32 = 14 ∧
      H.X.ev w = .own t (t,j) k (.acc d) ∧ MapProtect.Raw (workspace c p.ℓ x) d := by
  obtain ⟨d,hd,y,rfl,atD⟩ := slot_byte H hx fit mem
  have small : 128*x+i+d < c.bytes .maps := by change _ < 128*c.slots; omega
  have sp : H.X.space (none,y) = .global := by rw [H.graph.space]; rfl
  obtain ⟨t,who,cta⟩ := H.by_thread ni
  have launch : t.1.val = 0 ∨ t.1.val = 1 ∨ t.1.val = 2 := by
    have := t.1.isLt
    have len : S.launches.length = 3 := by rw [H.launches]; rfl
    omega
  rcases launch with ht|ht|ht
  · obtain ⟨b,pos,j,hj,atJ⟩ := Prepare.heap F ht who hit sp
    rw [← (atD.same H.contract small hj atJ).1] at pos
    simp at pos
  · rcases forwardWrite F (R t ht) ht who wr hit with ⟨_,j,v,ev⟩|⟨_,j,k,b,ev,raw,warp⟩|⟨b,pos,j,hj,atJ⟩
    · have fp : H.X.fp w = (arrayBytes c p.ℓ .counter 0 4).map (none,·) := by
        rw [fp_own ev]
        exact H.heap_names (i:=1) (by simp [H.launches])
          (fun _ => bytesAt.heap (H.bytes .counter (off:=0) (n:=4) (le_refl 4)))
      rw [In,fp] at hit
      obtain ⟨_,hj,atJ⟩ := W15.belongs H (x:=.counter) (i:=0) (j:=4) (le_refl 4) (by simpa using hit)
      cases (atD.same H.contract small hj atJ).1
    · rw [In,fp_own ev] at hit
      obtain ⟨q,hq,atQ⟩ : ∃ q < 128, AtByte f.ℓ (c.base .maps+128*t.2.1.val+q) (none,y) := by
        rcases raw with ⟨m,hm,_,_,rfl⟩|⟨_,_,_,rfl⟩
        · exact MapProtect.atByte H ht (off:=8*m) (len:=8) (by omega) hit
        exact MapProtect.atByte H ht (off:=0) (len:=128) (by decide) hit
      have eq := atD.address atQ
      have same : t.2.1.val=x := by omega
      exact ⟨t,j,k,b,ht,same,warp,ev,same ▸ raw⟩
    rw [← (atD.same H.contract small hj atJ).1] at pos
    simp at pos
  obtain ⟨_,_,b,pos,j,hj,atJ⟩ := H.combine_confined ht who wr hit sp
  rw [← (atD.same H.contract small hj atJ).1] at pos
  simp at pos

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.slot_writer

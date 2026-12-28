import Kernels.FA4SplitContext.CombineHistory
import Kernels.FA4SplitContext.CombineSlots
import Kernels.FA4SplitContext.TileStream
import Kernels.FA4SplitContext.PrepareMemory

/-! # The launch-local names of the reads refer to the published heap bytes

The unit reads sixteen consecutive bytes per vector. A log or the
count uses four. Derive the byte index in the tensor and match its
four-byte publication, preserving exactly the remaining literals of
Accesses.counts and Accesses.handoff.
-/

namespace Lachesis.FA4SplitContext
open Front Exec

def Combine.source (c : Call) (k : KLaunch) (x : Buffer) (off n : Nat) :=
  (arrayBytes c k x off n).map (some 2, ·)

namespace History
open Combine

variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)
  {t : S.Thread} {y i : H.E} {q : S.Thread × Nat} {k : Nat} {v : Val}
  {l : Option Nat × Loc} {off n : Nat} {x : Buffer}

theorem combine_bytes
    (bound : off+n ≤ c.bytes x) :
    (∀ b ∈ source c p.ℓ x off n, H.X.space b = .global) ∧
    ∀ r, H.X.fp r =
      (source c p.ℓ x off n).map (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).byte →
      H.X.In r l → ∃ j < n, AtByte f.ℓ (c.base x+off+j) l := by
  have heap : ∀ g ∈ arrayBytes c p.ℓ x off n, ∃ m o, g = .heap m o := by
    intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    obtain ⟨m,_,_,_,eq⟩ := KLaunch.allocLoc_heap (H.array_loc x (off+j)
      (by have := List.mem_range.mp hj; omega))
    exact ⟨m,_,eq⟩
  constructor
  · intro b hb
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hb
    obtain ⟨m,o,rfl⟩ := heap g hg
    obtain ⟨_,_,_,_,_,_,_,sp,_⟩ := H.graph
    simp only [sp,Launches.prog,Option.bind_some,H.launches]
    rfl
  intro r fp atR
  rw [Exec.In,fp,source,H.heap_names (i:=2) (by simp [H.launches]) heap] at atR
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp atR
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
  have hj' := List.mem_range.mp hj
  refine ⟨j,hj',_,?_,rfl⟩
  rw [Nat.add_assoc]
  simpa only [KLaunch.allocLoc,H.contract.same.1] using H.array_loc x (off+j) (by omega)

theorem count_byte {b d : Nat}
    (hb : b < c.batch)
    (rd : H.X.ev y = .own t q k (.acc ⟨source c p.ℓ .counts (4*b) 4,.read .weak .ret v⟩))
    (ht : t.1.val = 2) (atY : H.X.In y l)
    (once : Once f.ℓ H.X (0,0) (c.base .counts+4*b) 4 d)
    (store : ∀ z, H.X.Writes z → ¬H.X.IsInit z → H.X.In z l → H.X.IsThread z) :
    (H.X.ctaOf y).1 ∈ [1,2] ∧ ∃ z, H.X.rf z l y ∧ ¬H.X.IsInit z ∧ H.X.ctaOf z = (0,0) := by
  have bound : 4*b+4 ≤ c.bytes .counts := by change 4*b+4 ≤ 4*c.batch; omega
  obtain ⟨j,hj,at_⟩ := (H.combine_bytes bound).2 _ (fp_own rd) atY
  exact H.combine_count rd ht atY once hj at_ store

theorem partial_byte
    (size : n = 4 ∨ n = 16) (bound : off+n ≤ c.bytes x)
    (issue : H.X.ev i = .own t q k (.issue .cpAsync))
    (rd : H.X.ev y = .unit i ⟨source c p.ℓ x off n,.read .weak (.feed .src) v⟩)
    (ht : t.1.val = 2) (atY : H.X.In y l)
    (published : ∀ j < n/4, ∃ b w, Once f.ℓ H.X (1,b) (c.base x+off+4*j) 4 w)
    (store : ∀ z, H.X.Writes z → ¬H.X.IsInit z → H.X.In z l → H.X.IsThread z) :
    (∃ j < n, AtByte f.ℓ (c.base x+off+j) l) ∧ (H.X.ctaOf y).1 = 2 ∧
    ∃ z, H.X.rf z l y ∧ ¬H.X.IsInit z ∧ (H.X.ctaOf z).1 = 1 := by
  obtain ⟨global,part⟩ := H.combine_bytes (l:=l) bound
  obtain ⟨j,hj,at_⟩ := part _ (fp_unit rd) atY
  obtain ⟨b,w,once⟩ := published (j/4) (by omega)
  refine ⟨⟨j,hj,at_⟩,H.combine_handoff issue rd ht global atY once
    (j:=j%4) (by omega) ?_ store⟩
  rwa [show c.base x+off+4*(j/4)+j%4 = c.base x+off+j by omega]

end History
end Lachesis.FA4SplitContext

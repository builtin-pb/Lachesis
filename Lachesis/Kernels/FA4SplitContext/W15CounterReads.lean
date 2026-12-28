import Kernels.FA4SplitContext.W15Pair

/-! # Every W15 read at the prepared counter is an increment -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec
open Dispatch (Location)

variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {w : H.E} {l : Loc}

theorem on_counter (F : Frame H) (D : Domains H) (G : Setup H)
    (ht : t.1.val=1) (warp : t.2.2.val/32=15) (pres : H.Present t)
    (who : H.X.thOf w = some t) (hit : H.X.In w (none,l))
    (byte : l ∈ arrayBytes c p.ℓ .counter 0 4) : H.X.Writes w := by
  obtain ⟨_,_,_,ev,_,effect⟩ := observe F D G ht warp pres who
  have sp : H.X.space (none,l) = .global := by rw [H.graph.space]; rfl
  rcases effect.heap ht ev hit sp with ⟨x,b,_,which,fit,h⟩|⟨_,h⟩
  · obtain ⟨u,hu,loc⟩ := word_byte fit h hit
    rw [Nat.add_assoc] at loc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp byte
    have size : j < c.bytes .counter := List.mem_range.mp hj
    have at_ : AtByte f.ℓ (c.base .counter+j)
        (none,arrayLoc c p.ℓ .counter (0+j)) := by
      refine ⟨_,?_,rfl⟩
      simpa only [KLaunch.allocLoc,H.contract.same.1,Nat.zero_add] using
        H.array_loc .counter j size
    have eq := (at_.same H.contract size (show 4*b+u < c.bytes x by omega) loc).1
    rcases which with rfl|rfl <;> contradiction
  rw [Writes,acc?,h]
  rfl

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.on_counter

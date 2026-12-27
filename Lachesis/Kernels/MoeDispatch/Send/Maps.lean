import Kernels.MoeDispatch.Send.Allocate
import Kernels.MoeDispatch.Send.Shared

/-! # Write the two route maps

Rank and ticket occupy the same column of their respective row. A
second copy lands in dynamic shared memory. Both stores run even if
this lane didn't reserve a ticket. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow
open AllReduce (sharedVec)
noncomputable section

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j r n m z u q y : Nat}

def maps (t : S.Thread) (i c b r z u q y : Nat) : Actions :=
  let o := 32*z + 4*u
  [(i,field (S := S) t.1 14408 8 (b+At.ranks)),
   (i+6,writeVec (heapVec t.1.val r (At.ranks+o) 4 1) .weak 4 [q]),
   (i+7,field (S := S) t.1 14416 8 (b+At.indices c)),
   (i+10,writeVec (heapVec t.1.val r (At.indices c+o) 4 1) .weak 4 [y]),
   (i+14,writeVec (sharedVec t.1.val t.2.1.val scratchName (4*u) 4 1) .weak 4 [q]),
   (i+15,writeVec (sharedVec t.1.val t.2.1.val scratchName (4*u+32) 4 1) .weak 4 [y])]

theorem indices_aligned (c : Nat) : 128 ∣ At.indices c := by unfold At.indices At.align; omega

set_option maxRecDepth 11000
set_option maxHeartbeats 1600000

theorem write_maps (H : History S C) (hk : t.1.val/8%6 = 1) (hr : t.1.val%8 = r)
    (ha : Open (S := S) t.1 allow) (arg : Table C j r (S.launches[t.1].ℓ.arg 1))
    (hz : z < C.capacity) (hu : u < 8)
    (p : T.Walk i i 84 4 (reserved m n r u z q y) []) :
    T.Walk i (i+16) 100 4 (reserved m n r u z q y)
      (maps (S := S) t i C.capacity (C.buffer r r) r z u q y) := by
  have h := H.kernel_text t hk
  have hr' : r < 8 := by omega
  have g := H.buffers_at t.1 hr'
  rw [hr] at g
  let b := C.buffer r r
  let o := 32*z+4*u
  have hb : b + At.size C.capacity < 2^64 := g.bound
  have al : 128 ∣ b := H.contract.valid.buffer_aligned hr' r
  have hal := indices_aligned C.capacity
  have sz := H.contract.valid.room
  have rnk := At.ranks_le C.capacity
  have end_ := At.ranks_size C.capacity
  have off : o+4 ≤ 32*C.capacity := by unfold o; omega
  have ao : 4 ∣ o := by unfold o; omega
  have p := fetch (x := 61) (o := 14408) (k := 8) H hk ha p rfl rfl rfl (.inr rfl) rfl
    (by decide) arg.ranks
  have p := p.alu (ns := [b+At.ranks]) (w := b+At.ranks) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [z,3]) (w := 8*z) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P := 8) rfl]; omega)
  have p := p.alu (ns := [8*z,u]) (w := 8*z+u) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns := [8*z+u,4]) (w := o) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide)]; unfold o; omega)
  have p := p.alu (ns := [b+At.ranks,o]) (w := b+(At.ranks+o)) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.add_assoc,Nat.mod_eq_of_lt (by omega)])
  have p := p.put (xs := [q]) h rfl rfl
    (show some (ofInt 64 (↑(b+(At.ranks+o))+0)) = some (b+(At.ranks+o)) from
      congrArg some (ofInt_add (by omega) (by omega)))
    rfl (H.elems_heap t (.inl rfl) g (k := 4) (u := 1) (o := At.ranks+o) (by decide)
      (by change (b+(256+o)) % (4*1) = 0; omega) (by omega))
  have p := fetch (x := 67) (o := 14416) (k := 8) H hk ha p rfl rfl rfl (.inr rfl) rfl
    (by decide) arg.indices
  let idx := At.indices C.capacity
  have p := p.alu (ns := [b+idx]) (w := b+idx) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [b+idx,o]) (w := b+(idx+o)) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.add_assoc,Nat.mod_eq_of_lt (by unfold idx; omega)])
  have p := p.put (xs := [y]) h rfl rfl
    (show some (ofInt 64 (↑(b+(idx+o))+0)) = some (b+(idx+o)) from
      congrArg some (ofInt_add (by omega) (by unfold idx; omega)))
    rfl (H.elems_heap t (.inl rfl) g (k := 4) (u := 1) (o := idx+o) (by decide)
      (by change (b+(idx+o)) % (4*1) = 0; unfold idx; omega) (by unfold idx; omega))
  have p := p.alu (ns := [u,2]) (w := 4*u) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P := 4) rfl]; omega)
  have p := p.alu (ns := [1280]) (w := 1280) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [1280,4*u]) (w := 1280+4*u) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  have p := p.put (xs := [q]) h rfl rfl
    (show some (ofInt 32 (↑(1280+4*u)+0)) = some (1280+4*u) from
      congrArg some (ofInt_add (by omega) (by omega)))
    rfl (H.scratch_vec t hk (o := 4*u) (by omega) (by omega))
  have p := p.put (xs := [y]) h rfl rfl
    (show some (ofInt 32 (↑(1280+4*u)+32)) = some (1280+(4*u+32)) from
      congrArg some (ofInt_add (by omega) (by omega)))
    rfl (H.scratch_vec t hk (o := 4*u+32) (by omega) (by omega))
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end
end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.write_maps

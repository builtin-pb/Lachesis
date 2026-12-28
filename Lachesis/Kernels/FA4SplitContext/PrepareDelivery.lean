import Kernels.FA4SplitContext.PrepareGlobal
import Kernels.FA4SplitContext.Exit
import Kernels.FA4SplitContext.Publish

/-! # From visible stores to call addresses

Any visible scheduler writer of one byte fixes the lane, the full
footprint, the position in the thread's record list and the value.
The existence direction needs only that the particular lane exited. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j b : Nat} {w d : H.E} {x : Buffer} {l : Loc}
  {z : State}

theorem at_cell (F : Frame H) (ht : t.1.val = 0)
    (who : H.X.thOf w = some t) (wr : H.X.Writes w)
    (hit : H.X.In w (none,l)) (P : Path H t z) :
    ∃ y : Buffer, (y = .counter ∧ tid t = 0 ∨ (y=.blocks ∨ y=.counts) ∧ tid t < c.batch) ∧
      4*tid t+4 ≤ c.bytes y ∧ l ∈ arrayBytes c p.ℓ y (4*tid t) 4 ∧
      ∃ i, Marks P i (write (target y) (cells c p (tid t) y) (payload c (tid t) y)) ∧
        H.X.ev w = .own t (t,i) 0 (.acc ⟨cells c p (tid t) y,.write .weak (payload c (tid t) y % 2^32)⟩) ∧
        (H.runs t)[i]? = some ⟨[[.acc ⟨cells c p (tid t) y,.write .weak (payload c (tid t) y % 2^32)⟩]],[]⟩ := by
  obtain ⟨i,k,⟨fp,op⟩,ev,loc⟩ := writer F ht who wr
  rw [In,fp_own ev] at hit
  obtain ⟨y,_,eq,_⟩ := loc.external H hit
  have len : fp.length = 4 := by
    change fp = _ at eq
    rw [eq]; simp [cells,arrayBytes]
  have ne : fp ≠ scratch := by
    change (none,l) ∈ fp.map (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).byte at hit
    rintro rfl
    simp [scratch,Ids.byte,ids,Launches.host] at hit
  obtain ⟨x,cond,mark,rfl,rfl,rfl,hr⟩ := written F ht P ev wr len ne
  have size : 4*tid t + 4 ≤ c.bytes x := by
    rcases cond with ⟨rfl,h⟩|⟨rfl|rfl,h⟩
    · rw [h]; exact le_rfl
    · change 4*tid t + 4 ≤ 4*c.batch; omega
    · change 4*tid t + 4 ≤ 4*c.batch; omega
  refine ⟨x,cond,size,?_,i,mark,ev,hr⟩
  have off : (if x = Buffer.counter then 0 else 4*tid t) = 4*tid t := by
    rcases cond with ⟨rfl,h⟩|⟨rfl|rfl,h⟩ <;> simp [h]
  simp only [Ev.fp,cells,off] at hit
  rw [H.heap_names (i:=0) (by simp [H.launches]) (fun _ => bytesAt.heap (H.bytes x size))] at hit
  simpa using hit

theorem on_word (F : Frame H) (ht : t.1.val = 0)
    (who : H.X.thOf w = some t) (wr : H.X.Writes w)
    (hit : H.X.In w (none,l)) (P : Path H t z)
    (size : 4*b+4 ≤ c.bytes x) (hl : l ∈ arrayBytes c p.ℓ x (4*b) 4) :
    tid t = b ∧ ∃ i, Marks P i (write (target x) (cells c p (tid t) x) (payload c (tid t) x)) ∧
      H.X.ev w = .own t (t,i) 0 (.acc ⟨cells c p (tid t) x,.write .weak (payload c (tid t) x % 2^32)⟩) ∧
      (H.runs t)[i]? = some ⟨[[.acc ⟨cells c p (tid t) x,.write .weak (payload c (tid t) x % 2^32)⟩]],[]⟩ := by
  obtain ⟨y,_,sz,mem,h⟩ := at_cell F ht who wr hit P
  obtain ⟨rfl,l1,l2⟩ := H.overlap size sz hl mem
  exact ⟨by omega,h⟩

end Lachesis.FA4SplitContext.Prepare

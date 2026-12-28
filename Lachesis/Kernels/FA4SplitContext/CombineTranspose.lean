import Kernels.FA4SplitContext.CombineFeeds
import Kernels.FA4SplitContext.CombineBallot
import Kernels.FA4SplitContext.PrepareRead
import Kernels.FA4SplitContext.PrepareBarrier
import Proofs.Kit.Warp.Count

/-! # From the first wait to a warp of log words

Read the slot belonging to the producer at 8*lane + warp. The same
shared address is kept in r129 for weight publication.
-/

namespace Lachesis.FA4SplitContext
open Front Flow

def Combine.producer (z : Nat) := 8*(z%32)+z/32

namespace History
open Combine Prepare
variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)
  {t : S.Thread} {m n r h : Nat} {tail : List (Entry (Option Nat × Loc))}
  (ht : t.1.val = 2)

theorem combine_lane (t : S.Thread) : (S.prog.env t).lane.val = t.2.2.val%32 := by
  obtain ⟨κ,x,u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

include H ht

theorem combine_peers :
    (S.prog.env t).ctaSize = 256 ∧ (S.prog.env t).peers full = 32 := by
  have size : S.launches[t.1].ℓ.nthreads = 256 := by
    rw [H.third ht,KLaunch.nthreads,H.contract.combine.2.1]; rfl
  have hw := Warp.peers (d:=S.launches[t.1].d)
    (show S.launches[t.1].ℓ.nthreads % 32 = 0 by rw [size]) t.2
  obtain ⟨κ,x,u⟩ := t
  simp only [Launches.prog]
  split <;> refine ⟨?_,hw⟩ <;>
    change 32 * ((S.launches[κ].ℓ.nthreads + 31) / 32) = 256 <;> rw [size]

theorem log_word :
    (S.prog.env t).bytes (.sp .shared) 4 4 (1024+4*slot (producer t.2.2.val)) =
      some (localBytes t (4*slot (producer t.2.2.val)) 4) := by
  obtain ⟨size,dyn⟩ := H.combine_thread ht
  have lt := slot_lt (t:=producer t.2.2.val) (by unfold producer; omega)
  exact H.shared_bytes t (by decide) (by omega) (by decide) (by rw [dyn]; omega)

set_option maxHeartbeats 1200000 in
theorem pull_log {v : Nat} (fit : v < 2^32)
    (next : Walk (S.prog.env t) n 251 (m+1) (logs_loaded c t.2.2.val 1024 r h v) tail) :
    Walk (S.prog.env t) (n+8) 243 m (working c t.2.2.val 1024 r h)
      (barrier (S.prog.env t) 243 :: read 250 (localBytes t (4*slot (producer t.2.2.val)) 4) v :: tail) := by
  have code := H.combine_text ht
  let z := t.2.2.val
  let w := z/32
  let l := z%32
  let a := (AluOp.shl 32).apply [l,3]
  let b := (AluOp.or 32).apply [a,w]
  let j := (AluOp.shr 32 false).apply [a,5]
  have size : z < 256 := (H.combine_thread ht).1
  obtain ⟨lt,_,_,mask⟩ := Combine.transpose l (by unfold l; omega) w (by unfold w; omega)
  have lt' : slot (producer z) < 256 := slot_lt lt
  refine sync (pc:=243) code (H.combine_peers ht).2 rfl rfl ?_
  refine Go.alu (ns:=[l,3]) (w:=a) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (ns:=[a,w]) (w:=b) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (ns:=[a,5]) (w:=j) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (ns:=[j,b]) (w:=slot (producer z)) code rfl rfl rfl rfl rfl mask ?_
  refine Go.alu (ns:=[slot (producer z),2]) (w:=4*slot (producer z)) code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_shl (P:=4) (by decide),Nat.mod_eq_of_lt (by omega),Nat.mul_comm]
  refine Go.alu (ns:=[1024,4*slot (producer z)]) (w:=1024+4*slot (producer z))
    code rfl rfl rfl rfl rfl ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Prepare.get (pc:=250) code rfl rfl ?_ (H.log_word ht) fit (Go.sel ?_ next)
  · exact address (x:=1024+4*slot (producer z)) (y:=1024+4*slot (producer z)) rfl (Int.add_zero _) (by omega)
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end History
end Lachesis.FA4SplitContext

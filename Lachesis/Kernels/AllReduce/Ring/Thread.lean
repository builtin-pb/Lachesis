import Proofs.Exist.Launches
import Kernels.AllReduce.Ring.Layout

/-!
# Which thread owns a slot?

The push distributes 896 lanes over seven blocks per row. The norm
uses one block per row. Both address the same slot with the lane
number within that row.
-/

namespace Lachesis.AllReduce
open Front

theorem thread_ext {S : Launches} {t u : S.Thread} (launch : t.1.val = u.1.val)
    (block : t.2.1.val = u.2.1.val) (tid : t.2.2.val = u.2.2.val) : t = u := by
  obtain ⟨k,b,a⟩ := t
  obtain ⟨k',b',a'⟩ := u
  obtain rfl : k = k' := Fin.ext launch
  rw [show b = b' from Fin.ext block, show a = a' from Fin.ext tid]

theorem push_lane {n b a : Nat} (nb : b < n*7) (na : a < 128) :
    b%n < n ∧ 128*(b/n) + a < 896 := by
  have pos : 0 < n := by omega
  have : b/n < 7 := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm])
  exact ⟨Nat.mod_lt _ pos, by omega⟩

namespace Contract

variable {C : Calls} {S : Launches} {ds : List KDecoded} (hc : Contract C S ds)
    {j n q row lane : Nat}
include hc

theorem push_thread (r : C.rows[j]? = some n) (hq : q < 8) (hr : row < n) (hl : lane < 896) :
    ∃! t : S.Thread, t.1.val = push j q ∧ t.2.1.val % n = row ∧
      128*(t.2.1.val / n) + t.2.2.val = lane := by
  obtain ⟨g,hg,-,-,grid,block⟩ := hc.pushes j n r q hq
  obtain ⟨lt,idx⟩ := List.getElem?_eq_some_iff.mp hg
  let k : Fin S.launches.length := ⟨push j q,lt⟩
  have act : S.launches[k] = g := idx
  have nc : S.launches[k].ℓ.nctas = n*7 := by simp [act,KLaunch.nctas,grid]
  have nt : S.launches[k].ℓ.nthreads = 128 := by simp [act,KLaunch.nthreads,block]
  let b := row + lane/128*n
  have pos : 0 < n := by omega
  have hb : b < S.launches[k].ℓ.nctas := by
    have := Nat.mul_le_mul_right n (show lane/128 ≤ 6 by omega)
    rw [nc]
    unfold b
    omega
  have ht : lane%128 < S.launches[k].ℓ.nthreads := by rw [nt]; omega
  have rem : b%n = row := by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
  have div : b/n = lane/128 := by
    rw [Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hr, Nat.zero_add]
  refine ⟨⟨k,⟨b,hb⟩,⟨lane%128,ht⟩⟩, ⟨rfl,rem,?_⟩, ?_⟩
  · change 128*(b/n) + lane%128 = lane
    omega
  rintro t ⟨launch,hrow,hlane⟩
  have kt : t.1 = k := Fin.ext launch
  have tid := lt_of_lt_of_eq t.2.2.isLt ((congrArg (fun i : Fin S.launches.length => S.launches[i].ℓ.nthreads) kt).trans nt)
  apply thread_ext launch
  · change t.2.1.val = b
    exact Nat.ext_div_mod (n := n) (by omega) (hrow.trans rem.symm)
  · change t.2.2.val = lane%128
    omega

theorem norm_thread (r : C.rows[j]? = some n) (hq : q < 8) (hr : row < n) (hl : lane < 896) :
    ∃! t : S.Thread, t.1.val = norm j q ∧ t.2.1.val = row ∧ t.2.2.val = lane := by
  obtain ⟨g,hg,-,-,grid,block,-⟩ := hc.norms j n r q hq
  obtain ⟨lt,idx⟩ := List.getElem?_eq_some_iff.mp hg
  let k : Fin S.launches.length := ⟨norm j q,lt⟩
  have act : S.launches[k] = g := idx
  have hb : row < S.launches[k].ℓ.nctas := by simpa [act,KLaunch.nctas,grid] using hr
  have ht : lane < S.launches[k].ℓ.nthreads := by simpa [act,KLaunch.nthreads,block] using hl
  refine ⟨⟨k,⟨row,hb⟩,⟨lane,ht⟩⟩, ⟨rfl,rfl,rfl⟩, ?_⟩
  rintro t ⟨launch,hrow,hlane⟩
  exact thread_ext launch hrow hlane

end Contract
end Lachesis.AllReduce

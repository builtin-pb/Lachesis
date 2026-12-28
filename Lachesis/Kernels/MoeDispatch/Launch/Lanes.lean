import Kernels.MoeDispatch.Launch.Dims
import Kernels.AllReduce.Ring.Thread

/-! # Inverting the grid coordinates

Both flat grids enumerate a linear index. Stage enumerates rows by
block and columns by thread plus a multiple of the seven active warps.
-/

namespace Lachesis.Dispatch
open Front
export AllReduce (thread_ext)
variable {S : Launches} {C : Calls} {j s r x u v : Nat}

namespace Hosted
variable (h : Hosted C S)
include h

theorem lane (hj : j < C.count) (hs : s < 6) (hr : r < 8)
    (hx : x < (C.geometry j r s).1) (hu : u < (C.geometry j r s).2.1) :
    ∃ t : S.Thread, t.1.val = launch j s r ∧ t.2.1.val = x ∧ t.2.2.val = u := by
  let κ : Fin S.launches.length := ⟨launch j s r,by rw [h.length]; unfold launch; omega⟩
  have call : S.launches[κ] = C.run j r s (programs.getD s prepareText.program) := by
    have eq := h.at_launch hj hs hr
    exact Option.some.inj ((List.getElem?_eq_getElem κ.isLt).symm.trans eq)
  refine ⟨⟨κ,⟨x,?_⟩,⟨u,?_⟩⟩,rfl,rfl,rfl⟩ <;> rw [call] <;>
    simp only [KLaunch.nctas,KLaunch.nthreads,Calls.run,PTX.vol,Nat.mul_one]
  exacts [hx,hu]

theorem sanitize_lane (hj : j < C.count) (hr : r < 8) (hv : v < 8*C.slots j) :
    ∃ t : S.Thread, t.1.val = launch j 2 r ∧ 256*t.2.1.val+t.2.2.val = v := by
  obtain ⟨t,idx,b,u⟩ := h.lane hj (s := 2) (by decide) hr (x := v/256) (u := v%256)
    (by change v/256 < (8*C.slots j+255)/256; omega)
    (Nat.mod_lt _ (by decide))
  exact ⟨t,idx,by rw [b,u,Nat.div_add_mod]⟩

theorem expert_lane (hj : j < C.count) (hr : r < 8) (hv : v < 896*(8*C.slots j)) :
    ∃ t : S.Thread, t.1.val = launch j 3 r ∧ 256*t.2.1.val+t.2.2.val = v := by
  obtain ⟨t,idx,b,u⟩ := h.lane hj (s := 3) (by decide) hr (x := v/256) (u := v%256)
    (by change v/256 < 8*C.slots j*rowBytes/(256*16); unfold rowBytes; omega)
    (Nat.mod_lt _ (by decide))
  exact ⟨t,idx,by rw [b,u,Nat.div_add_mod]⟩

theorem stage_lane (hj : j < C.count) (hr : r < 8) (staged : C.direct j r = false)
    (hv : v < 896*(8*C.slots j)) :
    ∃ t : S.Thread, t.1.val = launch j 4 r ∧
    t.2.2.val < 224 ∧ ∃ a < 4,
      t.2.1.val*rowBytes+16*t.2.2.val+3584*a = 16*v := by
  obtain ⟨t,idx,b,u⟩ := h.lane hj (s := 4) (by decide) hr (x := v/896) (u := v%224)
    (by change v/896 < max (if C.direct j r then 0 else 8*C.slots j) 1
        rw [staged]; simp only [Bool.false_eq_true,ite_false]; omega)
    (by change v%224 < 256; omega)
  refine ⟨t,idx,by omega,v%896/224,by omega,?_⟩
  rw [b,u]; unfold rowBytes; omega

end Hosted

theorem flat_ext {t z : S.Thread} (launch : t.1.val = z.1.val)
    (hu : t.2.2.val < 256) (hv : z.2.2.val < 256)
    (idx : 256*t.2.1.val+t.2.2.val = 256*z.2.1.val+z.2.2.val) : t = z :=
  thread_ext launch (by omega) (by omega)

theorem stage_ext {t z : S.Thread} {a b : Nat} (launch : t.1.val = z.1.val)
    (hu : t.2.2.val < 224) (hv : z.2.2.val < 224)
    (ha : a < 4) (hb : b < 4)
    (idx : t.2.1.val*rowBytes+16*t.2.2.val+3584*a = z.2.1.val*rowBytes+16*z.2.2.val+3584*b) :
    t = z ∧ a = b := by
  unfold rowBytes at idx
  have eq : t.2.1.val = z.2.1.val := by omega
  rw [eq] at idx
  exact ⟨thread_ext launch eq (by omega),by omega⟩

end Lachesis.Dispatch

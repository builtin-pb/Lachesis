import Kernels.MoeDispatch.Send.Vector
import Kernels.MoeDispatch.Send.Arguments

/-! # Preload the row before meeting the destination publishers

The first seven warps load two vectors each. The remaining live
lanes each load one vector. Both loads use the same address register. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j r n z u m p : Nat}

def sourceEnd (i u : Nat) :=
  if 241 < u then i else if 223 < u then i+15 else i+16

def loaded (n r u z : Nat) (x : Inputs) : Regs :=
  laneRegs n r u z ++ if 241 < u then [] else x.regs u

noncomputable def preload (κ : Fin S.launches.length) (C : Calls) (i j r z u : Nat) (x : Inputs) :=
  let p := plane u
  if 241 < u then [] else
    [(i+2,field (S := S) κ (8*p) 8 (C.tensor j r p)),
     (i+5,field (S := S) κ (8224+4*p) 4 (width p)),
     (i+13,sourceRead κ.val p z (byteAt u 0) x.lo)] ++
     if 223 < u then [] else [(i+15,sourceRead κ.val p z (byteAt u 1) x.hi)]

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem source (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hz : z < C.rows j r)
    (ha : Open (S := S) t.1 allow) (arg : Table C j r (S.launches[t.1].ℓ.arg 1))
    (hu : u < 256) (w : T.Walk i i (if 241 < u then 353 else 337) m (laneRegs n r u z) []) :
    ∃ x : Inputs, T.Walk i (sourceEnd i u) 353 m (loaded n r u z x)
      (preload (S:=S) t.1 C i j r z u x) := by
  by_cases off : 241 < u
  · refine ⟨Inputs.empty,?_⟩
    simpa only [loaded,sourceEnd,preload,off,↓reduceIte,List.append_nil] using w
  rw [ite_eq_right off] at w
  let p := plane u
  have hp : p < 4 := plane_lt u
  have h := H.kernel_text t hk
  obtain ⟨large,small⟩ := sourceBound H hk hj hr hz hp
  have w := w.alu (ns := [p,8]) (w := 8*p) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide),Nat.mul_comm])
  have w := w.alu (ns := [524288,8*p]) (w := 524288+8*p) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  have w := fetch (x := 229) (o := 8*p) (k := 8) H hk ha w rfl rfl
    (show some (ofInt 64 (↑(524288+8*p)+0)) = some (524288+8*p) from
      congrArg some (ofInt_add (by omega) (by omega))) (.inr rfl)
    (by omega) (by omega) (arg.tensor p hp)
  let b := C.tensor j r p
  have w := w.alu (ns := [p,4]) (w := 4*p) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide),Nat.mul_comm])
  have w := w.alu (ns := [524288+8*p,4*p]) (w := 524288+4*p) h rfl rfl rfl rfl rfl
    (by rw [a_sub_nat (by omega) (by omega)]; omega)
  have w := fetch (x := 232) (o := 8224+4*p) (k := 4) H hk ha w rfl rfl
    (show some (ofInt 64 (↑(524288+4*p)+8224)) = some (524288+(8224+4*p)) from
      congrArg some (ofInt_add (by omega) (by omega))) (.inl rfl)
    (by omega) (by omega) (arg.stride p hp)
  have w := w.alu (ns := [u,223]) (w := ind (223 < u)) h rfl rfl rfl rfl rfl
    (by rw [a_gtu,Nat.mod_eq_of_lt (show u < 2^32 by omega)]; rfl)
  have w := w.alu (ns := [width p,z]) (w := z*width p) h rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.mul_comm,Nat.mod_eq_of_lt (by omega)])
  have w := w.alu (ns := [z*width p]) (w := z*width p) h rfl rfl rfl rfl rfl
    (show ofInt 64 (toInt 32 (z*width p)) = z*width p by rw [positive32 small,ofInt_nat (by omega)])
  have w := w.alu (ns := [b]) (w := b) h rfl rfl rfl rfl rfl rfl
  have w := w.alu (ns := [b,z*width p]) (w := rowBase C j r z p) h rfl rfl rfl rfl rfl
    (by rw [a_add]; exact Nat.mod_eq_of_lt (show rowBase C j r z p < _ by omega))
  let base := rowBase C j r z p
  let v := (u-firstLane p)*16
  have live : Owns p u 0 := ⟨rfl,off,.inl rfl⟩
  have fits : v + 16 ≤ width p := live.offset.1
  have w := w.alu (ns := [u-firstLane p,16]) (w := v) h rfl rfl rfl rfl rfl
    (wideSigned (by omega) (by decide))
  have w := w.alu (ns := [base,v]) (w := base+v) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  obtain ⟨f,c,w⟩ := w.read4 h rfl rfl
    (show some (ofInt 64 (↑(base+v)+0)) = some (b + (z*width p+byteAt u 0)) from
      congrArg some (ofInt_add (by unfold base rowBase b v p byteAt; omega)
        (by change b+(z*width p+v) < _; unfold rowBase at large; unfold b; omega)))
    (sourceElems H hk hj hr hz hp live)
  have w := w.branch (w := ind (223 < u)) h rfl rfl rfl
  by_cases single : 223 < u
  · rw [ite_eq_right (ind_ne.mpr single)] at w
    refine ⟨⟨⟨f,c⟩,⟨.all,.all⟩⟩,?_⟩
    simp only [loaded,Inputs.regs,sourceEnd,preload,off,single,↓reduceIte]
    exact w.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)
  rw [ite_eq_left (ind_zero single)] at w
  have live : Owns p u 1 := ⟨rfl,off,.inr ⟨rfl,single⟩⟩
  have more : byteAt u 1+16 ≤ width p := live.offset.1
  obtain ⟨g,d,w⟩ := w.read4 h rfl rfl
    (show some (ofInt 64 (↑(base+v)+3584)) = some (b + (z*width p+byteAt u 1)) from
      congrArg some (ofInt_add (by unfold base rowBase b v p byteAt; omega)
        (by unfold rowBase at large; unfold b; omega)))
    (sourceElems H hk hj hr hz hp live)
  refine ⟨⟨⟨f,c⟩,⟨g,d⟩⟩,?_⟩
  simp only [loaded,Inputs.regs,sourceEnd,preload,off,single,↓reduceIte]
  exact w.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.source

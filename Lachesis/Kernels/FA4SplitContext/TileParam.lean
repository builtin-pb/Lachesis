import Kernels.FA4SplitContext.TileLayout
import Kernels.FA4SplitContext.PrepareRead

/-! # Parameter bytes and aligned paired loads in the forward launch -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

def field {S : Launches} (t : S.Thread) (j off width : Nat) :=
  paramBytes (S := S) t.1 (argVar S.launches[t.1].d j) off width

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  (H : History c S p f a) (ht : t.1.val = 1)

include H ht in
theorem at_field {j off width : Nat} (hj : j < 26)
    (hn : 0 < width) (hal : (argVar forward.program j).align % width = 0)
    (ho : off % width = 0) (he : off+width ≤ (argVar forward.program j).size)
    (base : (argVar forward.program j).base = 2^18*(j+1)) :
    (S.prog.env t).bytes (.sp .param) width width (2^18*(j+1)+off) =
      some (field t j off width) := by
  have program : S.launches[t.1].d = forward.program := by rw [second H ht,kernel H]
  have len : j < forward.program.params.length := hj
  have arg : S.launches[t.1].d.params[j]? = some (argVar forward.program j) := by
    rw [program]
    simp only [argVar,List.getElem?_eq_getElem len,Option.getD_some]
  have data := H.param_bytes t (List.mem_of_getElem? arg) hn hal ho he
  rw [base] at data
  unfold field
  rw [program]
  exact data

variable {L : Type} {e : Env Reg L} {n m pc : Nat} {r : Regs} {tail : List (Entry L)}
  {body : Nat → Lachesis.Flow.Line} {N W : Nat} (text : OfText e body N W)

private theorem aligned {k addr : Nat} {ls : List L}
    (data : e.bytes (.sp .param) k k addr = some ls) :
    (e.locate (.sp .param) k addr).isSome ∧
      (List.range k).mapM (fun i => e.locate (.sp .param) 1 (addr+i)) = some ls := by
  unfold Env.bytes at data
  cases h : (e.locate (.sp .param) k addr).isSome
  · simp [h,guard] at data
  · simpa [h,guard] using data

theorem pair_bytes {addr : Nat} {la l0 l1 : List L}
    (a : e.bytes (.sp .param) 8 8 addr = some la)
    (s0 : e.bytes (.sp .param) 4 4 addr = some l0)
    (s1 : e.bytes (.sp .param) 4 4 (addr+4) = some l1) :
    e.elems (.sp .param) 4 2 addr = some [l0,l1] := by
  have al : (e.locate (.sp .param) (4*2) addr).isSome := (aligned a).1
  simp only [Env.elems,al,guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some,
    show List.range 2 = [0,1] from rfl,List.mapM_cons,List.mapM_nil,Nat.zero_mul,Nat.one_mul,
    Nat.add_zero,(aligned s0).2,(aligned s1).2]

end Lachesis.FA4SplitContext.Tile

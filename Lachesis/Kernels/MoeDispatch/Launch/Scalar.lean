import Kernels.MoeDispatch.Load

/-! # Scalar argument loads

A scalar parameter occupies the entire slot. The size check in launch
admission means the walk can use the host's number without a truncation.
-/

namespace Lachesis
open Front Lachesis.Flow Dispatch

variable {S : Launches} {C : Dispatch.Calls} {allow : Record → Prop} {t : S.Thread}

def Dispatch.scalar (κ : Fin S.launches.length) (idx n : Nat) : Record :=
  Dispatch.argumentRead (S := S) κ (S.launches[κ].d.params.getD idx default) 0 n
    (.num (S.launches[κ].ℓ.arg idx))

variable {T : Track (S.prog.env t) (Dispatch.Follows (S := S) t.1 allow)}
    {line : Nat → Flow.Line} {N i j pc m : Nat} {b : Regs} {rs : List (Nat × Record)}
    {a : Src Reg} {idx n x v : Nat} {d : KDecoded}

theorem AllReduce.Track.Walk.loadScalar (p : T.Walk i j pc m b rs) (H : Dispatch.History S C)
    (h : OfText (S.prog.env t) line N 0)
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.ld .weak (.sp .param) n [x] a))
    (hd : S.launches[t.1].d = d) (hn : n = 4 ∨ n = 8)
    (ha : opd 0 b a = some (d.params.getD idx default).base)
    (arg : d.params[idx]? = some (d.params.getD idx default))
    (hal : (d.params.getD idx default).align % n = 0)
    (size : (d.params.getD idx default).size = n)
    (hv : S.launches[t.1].ℓ.arg idx = v)
    (ok : allow (Dispatch.scalar (S := S) t.1 idx n)) :
    T.Walk i (j+1) (pc+1) m ((x,v)::b) (rs ++ [(j,Dispatch.scalar (S := S) t.1 idx n)]) := by
  have hs : S.launches[t.1].d.params[idx]? = some (d.params.getD idx default) := by rw [hd]; exact arg
  have hf := KLaunch.field_arg (H.admits t.1) hs
  rw [size] at hf
  simp only [Dispatch.scalar,hd,hv] at ok ⊢
  exact p.loadField (o := 0) H h hp hc ha hn hs hal (Nat.zero_mod n) (by omega) (hf.trans hv) ok

end Lachesis

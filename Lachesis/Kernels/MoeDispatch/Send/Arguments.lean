import Kernels.MoeDispatch.Send.Head
import Kernels.MoeDispatch.Send.Fields

/-! # Reading a pointer or stride in parameter one -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow
noncomputable section

noncomputable def pointers := kernelText.program.params.getD 1 default

def field {S : Launches} (κ : Fin S.launches.length) (o k v : Nat) : Record :=
  argumentRead (S := S) κ pointers o k (.num v)

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j pc m x o v k : Nat} {b : Regs} {rs : Actions} {a : Src Reg}

theorem fetch (H : History S C) (hk : t.1.val/8%6 = 1) (ha : Open (S := S) t.1 allow)
    (p : T.Walk i j pc m b rs)
    (hp : Nat.blt pc Site.kernelEnd = true)
    (hc : kernelText.line pc = (none,.ld .weak (.sp .param) k [x] a))
    (addr : opd 0 b a = some (524288+o)) (size : k = 4 ∨ k = 8)
    (al : o%k = 0) (end_ : o+k ≤ 17608)
    (value : (S.launches[t.1].ℓ.arg 1).field o k = v) :
    T.Walk i (j+1) (pc+1) m ((x,v)::b) (rs ++ [(j,field (S := S) t.1 o k v)]) := by
  have arg : S.launches[t.1].d.params[1]? = some pointers := by rw [H.contract.call,hk]; rfl
  exact p.loadField H (H.kernel_text t hk) hp hc addr size arg
    (by rcases size with rfl|rfl <;> rfl) al end_ value (ha.param _ _ _ _)

end
end Lachesis.Dispatch.Send

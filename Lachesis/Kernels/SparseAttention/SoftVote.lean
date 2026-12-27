import Kernels.SparseAttention.Meet
import Kernels.SparseAttention.Spec

/-! # Full-warp votes at the center update and the end of the row -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def Tree.vote (t : Thread k) (pc : Nat) (arg : Bool) (next : Bool → Tree) : Tree :=
  .ask (meeting t pc arg.toNat false (fun _ => true) (fun _ _ => []) (fun _ _ => true)
    (fun _ _ => True)) fun u _ => next (voteOf .any u.ins != 0)

theorem compareFlag (rel : Float.Rel) (x y : Nat) :
    AluOp.apply (.fsetp rel Float.f32 false 1) [x,y] = (cmp rel x y).toNat := by
  change (if cmp rel x y then 1 else 0) = _
  cases cmp rel x y <;> rfl

theorem Walk.vote (h : Setup k d) {pc n m x : Nat} {b : Regs}
    {a mask : Src Nat} {arg : Bool} {next : Bool → Tree}
    (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (none,.vote .any x a false mask))
    (ha : opd 0 b a = some arg.toNat) (hm : opd 0 b mask = some full)
    (cont : ∀ yes : Bool, Walk (env k d t) n (pc+1) (m+1) ((x,yes.toNat)::b) (next yes)) :
    Walk (env k d t) (n+1) pc m b (Tree.vote t pc arg next) := by
  refine Walk.meet h (after := fun s u _ => some (s.set x (voteOf .any u.ins)))
    hp hc rfl hm ?_ (fun _ _ _ => rfl) ?_
  · intro s hs u v
    simp only [Instr.step,hs.kn.opd (h.ofText t) ha,Option.bind_eq_bind,Option.bind_some]
    cases arg <;> rfl
  · intro s u v z hs hz _
    cases hz
    refine ⟨_,hs.set _ _,?_⟩
    have hv : voteOf .any u.ins = (voteOf .any u.ins != 0).toNat := by
      simp only [voteOf]
      split <;> rfl
    have go := cont (voteOf .any u.ins != 0)
    rw [← hv] at go
    exact go

end Lachesis.SparseAttention

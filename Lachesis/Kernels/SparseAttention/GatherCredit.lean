import Kernels.SparseAttention.BoxG
import Proofs.Kit.Flow.Arith

/-! # A skipped warp completes its own share on each of the two words

PC 2386 and PC 2391 are guarded, relaxed cluster transactions. Each
serves as a single 8192-byte contribution in the warp's first seat.
-/

namespace Lachesis.SparseAttention
open Front Flow

def Tree.complete (c w phase seat : Nat) (q : Tree) : Tree :=
  Tree.record (some (.arrive w phase seat)) (fun u =>
    ⟨[[.acc ⟨mb c w,.rmw (.strong (.relaxed,.relaxed) .cluster)
      (.mb 0 (-8192)) none (u.own 0)⟩]],[]⟩) q

theorem Walk.complete {k : KLaunch} {d : KDecoded} {t : Thread k} {b : Regs}
    {n m pc g w phase seat : Nat} {q : Tree} {a tx : Src Nat}
    (H : Setup k d) (hp : Nat.blt pc Site.length = true)
    (hc : line pc = (some (g,true),.mbTx false .cluster .cluster a tx))
    (hg : b.lookup g = some 1)
    (ha : opd 0 b a = some (adr w)) (ht : opd 0 b tx = some 8192)
    (hw : w+8 ≤ smBytes ∧ w%8 = 0)
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.complete t.1 w phase seat q) := by
  let f := fun u : Told =>
    (⟨[[.acc ⟨mb t.1 w,.rmw (.strong (.relaxed,.relaxed) .cluster)
      (.mb 0 (-8192)) none (u.own 0)⟩]],[]⟩ : Rec)
  let act : Action := { tick := some (.arrive w phase seat), effect := fun _ u _ r => r = f u }
  intro s hs
  have text := H.ofText t
  have hl := hs.fetch text hp hc
  have gate : Guard.eval (env k d t) s (some (g,true)) = some true := by rw [hs.guard hg]; rfl
  have step (u v) : Instr.step (env k d t) s u v (.mbTx false .cluster .cluster a tx) =
      some (f u,s.adv) := by
    simp only [Instr.step,hs.kn.opd text ha,hs.kn.opd text ht,H.word t (.inr rfl) hw,
      Option.bind_eq_bind,Option.bind_some]
    rfl
  have can : Can (env k d t) s (.mbTx false .cluster .cluster a tx) :=
    ⟨.all,.all,_,_,step _ _⟩
  refine .inr (.inr ⟨can.valid hl gate,?_⟩)
  intro r z hv _
  obtain ⟨u,v,hv⟩ := took hl gate hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step u v).symm.trans hv))
  let x : Tree.Item := ⟨s.meets,act,u,v,f u⟩
  exact .inl ⟨some x,q,⟨act,fun _ _ => q,rfl,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,trivial⟩,rfl,rfl⟩,
    cont _ hs.next⟩

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Walk.complete

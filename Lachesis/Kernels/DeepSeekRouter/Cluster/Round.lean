import Kernels.DeepSeekRouter.Cluster.Head
import Kernels.DeepSeekRouter.Cluster.Barrier

/-! # The publication of the histograms

Every participating lane reaches both a cluster release and a wait.
The CTA index and the histogram entry index are needed after the wait. -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)} {i : Nat}

structure Gates (t : S.Thread) (allow : Record → Prop) : Prop where
  gate : ∀ m pc, allow (Dispatch.barrier (S := S) t m pc (offers pc 0))
  release : ∀ m pc round, allow (arrive (S := S) t m pc round (offers pc 0))
  acquire : ∀ m pc round, allow (wait (S := S) t m pc round (offers pc 0))

def published (t : S.Thread) (i : Nat) (u v : Told) : Events :=
  [(i,arrive (S := S) t 2 778 0 u),(i+1,wait (S := S) t 3 779 0 v)]

set_option maxRecDepth 10000 in
theorem publish (H : History g S A B) (ht : t.1.val = 1) (ad : Gates (S := S) t allow)
    (d : Contribution) (p : Segment T i i 778 2 0 (d.retained t A.ℓ) []) :
    ∃ u v, Segment T i (i+5) 783 4 2 ((570,0)::(569,0)::d.retained t A.ℓ)
      (published t i u v) := by
  have h := text H ht
  obtain ⟨u,p⟩ := p.arriveAt h rfl rfl rfl (ad.release _ _ _)
  obtain ⟨v,p⟩ := p.waitAt h rfl rfl rfl (ad.acquire _ _ _)
  have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.next h rfl rfl rfl
  exact ⟨u,v,p⟩

theorem Segment.map {b : Regs} {rs : Events} {j pc m c W v x r out : Nat} {a : Src Reg}
    (p : Segment T i j pc m c b rs) (h : OfText (S.prog.env t) cluster.line 2228 W)
    (hp : Nat.blt pc 2228 = true)
    (hc : cluster.line pc = (none,.mapa x a (.imm r))) (ha : opd W b a = some v)
    (hm : (S.prog.env t).mapa v r = some out) :
    Segment T i (j+1) (pc+1) m c ((x,out)::b) rs := by
  have step (u f) :
      Instr.step (S.prog.env t) (T.state j) u f (.mapa x a (.imm r)) =
        some (⟨[],[]⟩,((T.state j).set x out).adv) := by
    rw [Instr.step,p.here.kn.opd h ha]
    simp only [TState.val,Option.bind_eq_bind,Option.bind_some,hm]
    rfl
  obtain ⟨u,f,hs⟩ := T.took (p.here.fetch h hp hc) ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u f)))
  refine ⟨⟨p.path.silent (p.toWalk.active h hp) hr,?_⟩,?_⟩
  · rw [hz]; exact (p.here.set _ _).next
  · rw [hz]; exact p.phase

end Lachesis.Router.Cluster

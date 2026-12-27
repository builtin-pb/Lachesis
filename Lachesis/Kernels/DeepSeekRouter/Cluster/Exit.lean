import Kernels.DeepSeekRouter.Cluster.Round

/-! # Completion after all arrays have been written -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j m c : Nat} {b : Regs} {rs : Events}

def done (t : S.Thread) (i m : Nat) (u : Told) (first : Bool) : Events :=
  [(i+3,Dispatch.barrier (S := S) t m 2213 u),
   (i+4,⟨[[.fence (.thread .sc .gpu)]],[]⟩),
   (i+5,⟨[[.launchDependents first]],[]⟩),
   (i+6,⟨[[.exit]],[]⟩)]

private theorem launch (p : Segment T i j 2215 m c b rs)
    (h : OfText (S.prog.env t) cluster.line 2228 (window t)) :
    ∃ first, Segment T i (j+1) 2216 m c b (rs ++ Dispatch.trigger j first) := by
  have can : Can (S.prog.env t) (T.state j) .launchDependents :=
    ⟨.all,.all,⟨[[.launchDependents (Pick.all.num 0 != 0)]],[]⟩,(T.state j).adv,rfl⟩
  obtain ⟨u,f,hs⟩ := T.took (p.here.fetch h rfl rfl) can
  have eq : some ((⟨[[.launchDependents (f.num 0 != 0)]],[]⟩ : Record), (T.state j).adv) = _ := hs
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨_,⟨p.path.act (p.toWalk.active h rfl) hr.symm,by rw [← hz]; exact p.here.next⟩,
    by rw [← hz]; exact p.phase⟩

private theorem terminate (p : Segment T i j 2216 m c b rs)
    (h : OfText (S.prog.env t) cluster.line 2228 (window t)) :
    T.Walk i (j+1) (S.prog.env t).code.length m [] (rs ++ [(j,⟨[[.exit]],[]⟩)]) := by
  have can : Can (S.prog.env t) (T.state j) .exit := ⟨.all,.all,_,_,rfl⟩
  obtain ⟨_,_,hs⟩ := T.took (p.here.fetch h rfl rfl) can
  have eq : some ((⟨[[.exit]],[]⟩ : Record),{T.state j with pc := (S.prog.env t).code.length}) = _ := hs
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj eq)
  refine ⟨p.path.act (p.toWalk.active h rfl) hr.symm,?_⟩
  rw [← hz]
  exact ⟨rfl,p.here.mt,by simp [Knows],trivial⟩

theorem exit (H : History g S A B) (ht : t.1.val = 1)
    (ad : Gates (S := S) t allow) (p : Segment T i i 2210 m 4 [(13,1)] []) :
    ∃ u first, T.Walk i (i+7) (S.prog.env t).code.length (m+1) [] (done t i m u first) := by
  have h := text H ht
  have p := p.alu (ns := [1,255]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [1,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.next h rfl rfl rfl
  obtain ⟨u,p⟩ := p.barSync h rfl rfl (ad.gate _ _)
  have p := p.one (out := ⟨[[.fence (.thread .sc .gpu)]],[]⟩) h rfl rfl (fun _ _ => rfl)
  obtain ⟨first,p⟩ := launch p h
  exact ⟨u,first,terminate p h⟩

end Lachesis.Router.Cluster

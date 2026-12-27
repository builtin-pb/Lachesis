import Kernels.DeepSeekRouter.Producer.Entry
import Proofs.Kit.StepFacts
import Proofs.Kit.Step

/-! # Scalar reads and writes in the producer -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {t : S.Thread} {T : LaneTrack (S := S) t}
    {i j pc m : Nat} {r : Regs} {rs : Acts}
    {x n v w : Nat} {a u : Src Reg} {sp : Win} {fp : List Location}

/-- A scalar load with the supplied value and the chosen register response.
If a permitted response exists the track uses a permitted one. -/
theorem W.load (p : W T g i j pc m r rs)
    (_hc : fp32.line pc = (none,.ld .weak sp n [x] a))
    (hs : Site pc fun f => (none,.ld .weak sp n [reg f x] (src f a)))
    (ha : opd 0 r a = some v) (mem : (S.prog.env t).bytes sp n n v = some fp) :
    ∃ y u, Loaded n y u ∧
      ((∃ z, Follows (S := S) t.1 (Allow (S := S) t) (read fp z)) →
        Allow (S := S) t (read fp y)) ∧
      W T g i (j+1) (pc+1) m ((x,u)::r) (rs ++ [(j,read fp y)]) := by
  let op : Instr Reg := .ld .weak sp n [reg g x] (src g a)
  have step (u : Told) (c : Pick) : Instr.step (S.prog.env t) (T.state j) u c op =
      some (read fp (u.own 0),
        ((T.state j).set (reg g x) ((u.own 0).loaded n (c.num 0))).adv) := by
    have hc := p.run.here.kn.opd p.text ((bank_opd g r a).trans ha)
    simp only [op,Instr.step,loadStep,hc, Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.length_nil,Nat.zero_add,Env.elems_one,mem,Option.map_some]
    rfl
  have here := p.run.here.fetch p.text (hs.bound g) (hs.real g)
  obtain ⟨u,c,hs'⟩ := T.took here ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs'.symm.trans (step u c)))
  refine ⟨u.own 0,_,Val.loads _ _ (c.num 0),?_,p.text,p.run.path.act (p.run.live p.text (hs.bound g)) hr,?_⟩
  · rintro ⟨z,hz⟩
    rw [← hr]
    exact (T.prefer j ⟨_,_,valid_of here (step {Told.all with own := fun _ => z} .all),hz⟩).2.2
  · rw [hs.next,hz]
    exact (p.run.here.set _ _).next

theorem W.store (p : W T g i j pc m r rs)
    (_hc : fp32.line pc = (none,.st .weak sp n a [u]))
    (hs : Site pc fun f => (none,.st .weak sp n (src f a) [src f u]))
    (ha : opd 0 r a = some v) (hu : opd 0 r u = some w)
    (mem : (S.prog.env t).bytes sp n n v = some fp) :
    W T g i (j+1) (pc+1) m r (rs ++ [(j,write fp (w % 2^(8*n)))]) := by
  have vals' : vals 0 (bank g r) [src g u] = some [w] := by
    simp only [vals,bank_opd,hu]
  have he : (S.prog.env t).elems sp n 1 v = some [fp] := by rw [Env.elems_one,mem]; rfl
  refine ⟨p.text,?_⟩
  rw [hs.next]
  exact p.run.put p.text (hs.bound g) (hs.real g) ((bank_opd ..).trans ha) vals' he

end Lachesis.Router.Producer

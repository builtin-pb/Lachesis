import Kernels.DeepSeekRouter.Cluster.Code
import Kernels.DeepSeekRouter.Cluster.Load

/-! # Following a lane with a nonzero shared window

Within a phase, register and branch steps preserve the cluster barrier
counter. At an ordinary load retain both the read event and the register
value, even if the reply were an object rather than a number. -/

namespace Lachesis.Router.Cluster.Segment
open Front Flow

variable {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
    {i j k pc m c pc' m' c' W N : Nat} {b b' : Regs} {rs us : Events}
    {line : Nat → Flow.Line} {a : Src Reg} {x y v w : Nat}
    {o : AluOp} {as : List (Src Reg)} {ns : List Nat}

theorem resume (p : Segment T i j pc m c b rs) : Segment T j j pc m c b [] :=
  ⟨p.toWalk.resume,p.phase⟩

theorem join (p : Segment T i j pc m c b rs) (q : Segment T j k pc' m' c' b' us) :
    Segment T i k pc' m' c' b' (rs ++ us) := ⟨p.toWalk.join q.toWalk,q.phase⟩

theorem keep (p : Segment T i j pc m c b rs) (b' : Regs) (hk : Keeps b b') :
    Segment T i j pc m c b' rs := ⟨p.toWalk.keep b' hk,p.phase⟩

private theorem of_here (path : T.Path i j rs)
    (here : At (fun s => s.clu = c) (T.state j) pc m b) :
    Segment T i j pc m c b rs :=
  ⟨⟨path,here.pc,here.mt,here.kn,trivial⟩,here.rest⟩

variable (p : Segment T i j pc m c b rs) (h : OfText e line N W) (hp : Nat.blt pc N = true)
include p

theorem current : At (fun s => s.clu = c) (T.state j) pc m b :=
  ⟨p.here.pc,p.here.mt,p.here.kn,p.phase⟩

include h hp

theorem alu (hc : line pc = (none,.alu o x as)) (hv : vals W b as = some ns)
    (hl : as.length = o.arity) (hu : o.unspec ns = none) (hw : o.apply ns = w) :
    Segment T i (j+1) (pc+1) m c ((x,w)::b) rs := by
  have he := (gives_apply hu).mpr hw.symm
  have ht := T.took (p.here.fetch h hp hc) (alu_can h p.here hv hl he)
  obtain ⟨eq,u,hg,hz⟩ := alu_did h p.current hv hl ht
  rw [(gives_apply hu).mp hg,hw] at hz
  exact of_here (p.path.silent (p.toWalk.active h hp) eq) hz

theorem skip {op : Instr Reg} {pol : Bool}
    (hc : line pc = (some (x,pol),op)) (hx : b.lookup x = some v)
    (hoff : ((v != 0) == pol) = false) : Segment T i (j+1) (pc+1) m c b rs := by
  have l := p.here.fetch h hp hc
  obtain ⟨can,after⟩ := Flow.skip l (by simp only [Guard.eval,TState.val,p.here.kn hx,Option.map_some,hoff])
  obtain ⟨hr,hz⟩ := after _ _ (T.valid ⟨_,_,can⟩)
  refine of_here (p.path.silent (p.toWalk.active h hp) hr) ?_
  rw [hz]
  exact p.current.next

theorem enabled {z : Nat} {pol : Bool}
    (hc : line pc = (some (z,pol),.alu o x as)) (hx : b.lookup z = some v)
    (hon : ((v != 0) == pol) = true) (hv : vals W b as = some ns)
    (hl : as.length = o.arity) (hu : o.unspec ns = none) (hw : o.apply ns = w) :
    Segment T i (j+1) (pc+1) m c ((x,w)::b) rs := by
  have l := p.here.fetch h hp hc
  have on_ : Guard.eval e (T.state j) (some (z,pol)) = some true := by
    simp only [Guard.eval,TState.val,p.here.kn hx,Option.map_some,hon]
  have can := alu_can (x := x) h p.here hv hl ((gives_apply hu).mpr hw.symm)
  have ht := Flow.took l on_ (T.valid (can.valid l on_))
  obtain ⟨eq,u,hg,hz⟩ := alu_did h p.current hv hl ht
  rw [(gives_apply hu).mp hg,hw] at hz
  exact of_here (p.path.silent (p.toWalk.active h hp) eq) hz

theorem jump {g : Guard Reg}
    (hc : line pc = (g,.bra k)) (on_ : g.eval e (T.state j) = some true) :
    Segment T i (j+1) k m c b rs := by
  have l := p.here.fetch h hp hc
  have can : Can e (T.state j) (.bra k) := ⟨.all,.all,_,_,rfl⟩
  obtain ⟨_,_,hs⟩ := Flow.took l on_ (T.valid (can.valid l on_))
  have eq : some ((⟨[],[]⟩ : Record), {(T.state j) with pc := k}) = _ := hs
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj eq)
  refine of_here (p.path.silent (p.toWalk.active h hp) hr.symm) ?_
  rw [← hz]
  exact ⟨rfl,p.here.mt,p.here.kn,p.phase⟩

theorem branch (hc : line pc = (some (x,true),.bra k)) (hx : b.lookup x = some 1) :
    Segment T i (j+1) k m c b rs :=
  p.jump h hp hc (by rw [p.here.guard hx]; rfl)

theorem next {op : Instr Reg} (hc : line pc = (some (x,true),op)) (hx : b.lookup x = some 0) :
    Segment T i (j+1) (pc+1) m c b rs :=
  p.skip h hp hc hx rfl

theorem one {op : Instr Reg} {out : Record}
    (hc : line pc = (none,op))
    (step : ∀ u f, Instr.step e (T.state j) u f op = some (out,(T.state j).adv)) :
    Segment T i (j+1) (pc+1) m c b (rs ++ [(j,out)]) := by
  have can : Can e (T.state j) op := ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨u,f,hs⟩ := T.took (p.here.fetch h hp hc) can
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u f)))
  exact of_here (p.path.act (p.toWalk.active h hp) hr) (by rw [hz]; exact p.current.next)

theorem put {sm : Strength Wr} {sp : Win} {ls : List (List Location)}
    (hc : line pc = (none,.st sm sp k a as)) (ha : opd W b a = some v)
    (hv : vals W b as = some ns) (mem : e.elems sp k as.length v = some ls) :
    Segment T i (j+1) (pc+1) m c b (rs ++ [(j,writeVec ls sm k ns)]) := by
  apply p.one h hp hc
  intro u f
  rw [Instr.step,p.here.kn.opd h ha]
  simp only [Option.bind_eq_bind,Option.bind_some,mem,p.here.kn.opds h hv]
  rfl

theorem read {sp : Win} {fp : List Location}
    (hc : line pc = (none,.ld .weak sp k [x] a)) (ha : opd W b a = some v)
    (mem : e.bytes sp k k v = some fp) :
    ∃ u f, Segment T i (j+1) (pc+1) m c ((x,Val.loaded k u f)::b)
      (rs ++ [(j,⟨[[.acc ⟨fp,.read .weak .ret u⟩]],[]⟩)]) := by
  have step (u : Told) (f : Pick) :
      Instr.step e (T.state j) u f (.ld .weak sp k [x] a) =
      some ((⟨[[.acc ⟨fp,.read .weak .ret (u.own 0)⟩]],[]⟩ : Record),
        ((T.state j).set x ((u.own 0).loaded k (f.num 0))).adv) := by
    simp only [Instr.step,loadStep,p.here.kn.opd h ha, Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.length_nil,Nat.zero_add,Env.elems_one,mem,Option.map_some]
    rfl
  obtain ⟨u,f,hs⟩ := T.took (p.here.fetch h hp hc) ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u f)))
  exact ⟨_,_,of_here (p.path.act (p.toWalk.active h hp) hr) (by rw [hz]; exact (p.current.set _ _).next)⟩

end Lachesis.Router.Cluster.Segment

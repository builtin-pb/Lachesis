import Kernels.AllReduce.Walk
import Kernels.AllReduce.Prefix

/-! # Lines that issue actions

A load keeps the reply and the fallback choice together until the execution identifies the bytes. A parameter load is the exception, with its host-supplied value already known. -/

namespace Lachesis.AllReduce
open Front Flow

abbrev Location := Option Nat × Loc

def readVec (ls : List (List Location)) (sem : Strength Rd) (u : Told) : Record :=
  ⟨[ls.zipIdx.map fun (l,i) => .acc ⟨l,.read sem .ret (u.own i)⟩],[]⟩

def writeVec (ls : List (List Location)) (sem : Strength Wr) (k : Nat) (xs : List Nat) : Record :=
  ⟨[(ls.zip xs).map fun (l,x) => .acc ⟨l,.write sem (x % 2^(8*k))⟩],[]⟩

def reply (u : Told) (p : Pick) (i : Nat) : Nat := (u.own i).loaded 4 (p.num i)

namespace Track.Walk

variable {e : Env Reg Location} {good : Record → Prop} {T : Track e good}
    {line : Nat → Flow.Line} {N i j pc m : Nat} {b : Regs} {rs : List (Nat × Record)}
    {sp : Win} {ls : List (List Location)} {a : Src Reg} {v x y z w k : Nat} {sem : Strength Rd}
    (p : T.Walk i j pc m b rs)
include p

theorem one {op : Instr Reg} {out : Record} (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,op))
    (step : ∀ u c, Instr.step e (T.state j) u c op = some (out,(T.state j).adv)) :
    T.Walk i (j+1) (pc+1) m b (rs ++ [(j,out)]) := by
  have can : Can e (T.state j) op := ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨u,c,hs⟩ := T.took (p.here.fetch h hp hc) can
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u c)))
  exact ⟨p.path.act (p.live h hp) hr,by rw [hz]; exact p.here.next⟩

theorem exit (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.exit)) :
    T.Walk i (j+1) e.code.length m [] (rs ++ [(j,⟨[[.exit]],[]⟩)]) := by
  have can : Can e (T.state j) .exit := ⟨.all,.all,_,_,rfl⟩
  obtain ⟨_,_,hs⟩ := T.took (p.here.fetch h hp hc) can
  have eq : some ((⟨[[.exit]],[]⟩ : Record),{T.state j with pc := e.code.length}) = _ := hs
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj eq)
  refine ⟨p.path.act (p.live h hp) hr.symm,?_⟩
  rw [← hz]
  exact ⟨rfl,p.here.mt,by simp [Knows],trivial⟩

theorem put {as : List (Src Reg)} {xs : List Nat} {sm : Strength Wr}
    (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.st sm sp k a as)) (ha : opd 0 b a = some v)
    (hv : vals 0 b as = some xs) (mem : e.elems sp k as.length v = some ls) :
    T.Walk i (j+1) (pc+1) m b (rs ++ [(j,writeVec ls sm k xs)]) := by
  apply p.one h hp hc
  intro u c
  rw [Instr.step,p.here.kn.opd h ha]
  simp only [Option.bind_eq_bind,Option.bind_some,mem,p.here.kn.opds h hv]
  rfl

theorem read4 (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.ld sem sp 4 [x,y,z,w] a)) (ha : opd 0 b a = some v)
    (mem : e.elems sp 4 4 v = some ls) :
    ∃ u c, T.Walk i (j+1) (pc+1) m
      ((w,reply u c 3)::(z,reply u c 2)::(y,reply u c 1)::(x,reply u c 0)::b)
      (rs ++ [(j,readVec ls sem u)]) := by
  have step (u : Told) (c : Pick) :
      Instr.step e (T.state j) u c (.ld sem sp 4 [x,y,z,w] a) =
        some (readVec ls sem u, (((((T.state j).set x (reply u c 0)).set y (reply u c 1)).set z
          (reply u c 2)).set w (reply u c 3)).adv) := by
    simp only [Instr.step,loadStep,p.here.kn.opd h ha, Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.length_nil,mem]
    rfl
  obtain ⟨u,c,hs⟩ := T.took (p.here.fetch h hp hc) ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u c)))
  exact ⟨u,c,p.path.act (p.live h hp) hr,by rw [hz]; exact ((((p.here.set _ _).set _ _).set _ _).set _ _).next⟩

theorem read2 (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.ld sem sp 4 [x,y] a)) (ha : opd 0 b a = some v)
    (mem : e.elems sp 4 2 v = some ls) :
    ∃ u c, T.Walk i (j+1) (pc+1) m ((y,reply u c 1)::(x,reply u c 0)::b)
      (rs ++ [(j,readVec ls sem u)]) := by
  have step (u : Told) (c : Pick) :
      Instr.step e (T.state j) u c (.ld sem sp 4 [x,y] a) =
        some (readVec ls sem u, (((T.state j).set x (reply u c 0)).set y (reply u c 1)).adv) := by
    simp only [Instr.step,loadStep,p.here.kn.opd h ha, Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.length_nil,mem]
    rfl
  obtain ⟨u,c,hs⟩ := T.took (p.here.fetch h hp hc) ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u c)))
  exact ⟨u,c,p.path.act (p.live h hp) hr,by rw [hz]; exact ((p.here.set _ _).set _ _).next⟩

theorem read1 (h : OfText e line N 0) (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.ld sem sp 4 [x] a)) (ha : opd 0 b a = some v)
    (mem : e.elems sp 4 1 v = some ls) :
    ∃ u c, T.Walk i (j+1) (pc+1) m ((x,reply u c 0)::b) (rs ++ [(j,readVec ls sem u)]) := by
  have step (u : Told) (c : Pick) : Instr.step e (T.state j) u c (.ld sem sp 4 [x] a) =
      some (readVec ls sem u, ((T.state j).set x (reply u c 0)).adv) := by
    simp only [Instr.step,loadStep,p.here.kn.opd h ha, Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.length_nil,mem]
    rfl
  obtain ⟨u,c,hs⟩ := T.took (p.here.fetch h hp hc) ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u c)))
  exact ⟨u,c,p.path.act (p.live h hp) hr,by rw [hz]; exact (p.here.set _ _).next⟩

end Track.Walk

namespace Track.Walk
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
  {T : Track (S.prog.env t) (Follows (S := S) t.1)}
  {line : Nat → Flow.Line} {N i j pc m : Nat} {b : Regs} {rs : List (Nat × Record)}
  {a : Src Reg} {o n x v : Nat}

theorem field (p : T.Walk i j pc m b rs) (H : History S C) (h : OfText (S.prog.env t) line N 0)
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.ld .weak (.sp .param) n [x] a))
    (ha : opd 0 b a = some (262144+o)) (hn : n = 4 ∨ n = 8)
    (ho : o % n = 0) (he : o+n ≤ 648)
    (hv : (S.launches[t.1].ℓ.arg 0).field o n = v) :
    T.Walk i (j+1) (pc+1) m ((x,v)::b) (rs ++ [(j,argumentRead (S := S) t.1 o n (.num v))]) := by
  have mem := H.param_bytes t hn ho he
  have step (u : Told) (c : Pick) :
      Instr.step (S.prog.env t) (T.state j) u c (.ld .weak (.sp .param) n [x] a) =
      some (argumentRead (S := S) t.1 o n (u.own 0),
        ((T.state j).set x ((u.own 0).loaded n (c.num 0))).adv) := by
    simp only [Instr.step,loadStep,p.here.kn.opd h ha, Option.bind_eq_bind, Option.bind_some,
      List.length_cons,List.length_nil,Nat.zero_add,Env.elems_one,mem,Option.map_some]
    rfl
  let u₀ := {Told.all with own := fun _ => Val.num v}
  have can : Can (S.prog.env t) (T.state j) (.ld .weak (.sp .param) n [x] a) :=
    ⟨u₀,.all,_,_,step _ _⟩
  have l := p.here.fetch h hp hc
  have chosen : Follows (S := S) t.1 (T.recd j) := by
    apply T.prefer
    refine ⟨argumentRead (S := S) t.1 o n (.num v), ((T.state j).set x (Val.loaded n (.num v) 0)).adv,?_,?_⟩
    · unfold Valid
      rw [l]
      exact ⟨u₀,.all,step u₀ .all⟩
    · rw [← hv]
      exact ⟨supplied,by simp [argumentRead,refused]⟩
  obtain ⟨u,c,hs⟩ := T.took l can
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u c)))
  have read := (chosen.1 o n _ (by omega) hr).trans (congrArg Val.num hv)
  rw [read] at hr hz
  have lt : v < 2^(8*n) := by
    rw [← hv,Nat.field,pow_mul]
    exact Nat.mod_lt _ (by positivity)
  rw [Val.loaded,Nat.mod_eq_of_lt lt] at hz
  exact ⟨p.path.act (p.live h hp) hr,by rw [hz]; exact (p.here.set _ _).next⟩

end Track.Walk
end Lachesis.AllReduce

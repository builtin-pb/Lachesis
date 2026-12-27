import Kernels.MoeDispatch.Prefix

/-! # Walking an argument load with its value from the host -/

namespace Lachesis
open Front Flow Dispatch

variable {S : Launches} {C : Dispatch.Calls} {allow : Record → Prop} {t : S.Thread}
  {T : Track (S.prog.env t) (Dispatch.Follows (S := S) t.1 allow)}
  {line : Nat → Flow.Line} {N i j pc m : Nat} {b : Regs} {rs : List (Nat × Record)}
  {a : Src Reg} {o n x v : Nat}

theorem AllReduce.Track.Walk.loadField (p : T.Walk i j pc m b rs) (H : Dispatch.History S C) {param : Var} {idx : Nat}
    (h : OfText (S.prog.env t) line N 0)
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.ld .weak (.sp .param) n [x] a))
    (ha : opd 0 b a = some (param.base + o)) (hn : n = 4 ∨ n = 8)
    (arg : S.launches[t.1].d.params[idx]? = some param)
    (hal : param.align % n = 0) (ho : o % n = 0) (he : o+n ≤ param.size)
    (hv : (S.launches[t.1].ℓ.arg idx).field o n = v)
    (ok : allow (Dispatch.argumentRead (S := S) t.1 param o n (.num v))) :
    T.Walk i (j+1) (pc+1) m ((x,v)::b) (rs ++ [(j,Dispatch.argumentRead (S := S) t.1 param o n (.num v))]) := by
  have mem := H.param_bytes t (List.mem_of_getElem? arg) (by omega : 0 < n) hal ho he
  have step (u : Told) (c : Pick) :
      Instr.step (S.prog.env t) (T.state j) u c (.ld .weak (.sp .param) n [x] a) =
      some (Dispatch.argumentRead (S := S) t.1 param o n (u.own 0),
        ((T.state j).set x ((u.own 0).loaded n (c.num 0))).adv) := by
    simp only [Instr.step,loadStep,p.here.kn.opd h ha, Option.bind_eq_bind, Option.bind_some,
      List.length_cons,List.length_nil,Nat.zero_add,Env.elems_one,mem,Option.map_some]
    rfl
  let u₀ := {Told.all with own := fun _ => Val.num v}
  have can : Can (S.prog.env t) (T.state j) (.ld .weak (.sp .param) n [x] a) :=
    ⟨u₀,.all,_,_,step _ _⟩
  have l := p.here.fetch h hp hc
  have chosen : Dispatch.Follows (S := S) t.1 allow (T.recd j) := by
    apply T.prefer
    refine ⟨Dispatch.argumentRead (S := S) t.1 param o n (.num v), ((T.state j).set x (Val.loaded n (.num v) 0)).adv,?_,?_⟩
    · unfold Valid
      rw [l]
      exact ⟨u₀,.all,step u₀ .all⟩
    · refine ⟨?_,by simp [Dispatch.argumentRead,refused],ok⟩
      rw [← hv]
      exact Dispatch.supplied arg (H.param_names t.1)
  obtain ⟨u,c,hs⟩ := T.took l can
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u c)))
  have read := (chosen.1 idx param o n _ arg (by omega) hr).trans (congrArg Val.num hv)
  rw [read] at hr hz
  have lt : v < 2^(8*n) := by
    rw [← hv,Nat.field,pow_mul]
    exact Nat.mod_lt _ (by positivity)
  rw [Val.loaded,Nat.mod_eq_of_lt lt] at hz
  exact ⟨p.path.act (p.live h hp) hr,by rw [hz]; exact (p.here.set _ _).next⟩

end Lachesis

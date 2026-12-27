import Kernels.DeepSeekRouter.Prefix

/-! # Argument loads by either grid

A two-element parameter instruction issues two separate reads. The full
access needs vector alignment, and each destination receives one field.
These rules apply at every cluster rank. -/

namespace Lachesis
open Front Flow AllReduce Router

namespace Router

variable {S : Launches}

/-- The two fields in one vector instruction. -/
def pairRead (κ : Fin S.launches.length) (p : Var) (o n : Nat) (v w : Val) : Record :=
  ⟨[[.acc ⟨Dispatch.paramBytes (S := S) κ p o n, .read .weak .ret v⟩,
     .acc ⟨Dispatch.paramBytes (S := S) κ p (o+n) n, .read .weak .ret w⟩]], []⟩

def PairSupplied (κ : Fin S.launches.length) (r : Record) : Prop :=
  ∀ j p o n v w, S.launches[κ].d.params[j]? = some p → 0 < n →
    r = pairRead (S := S) κ p o n v w →
    v = .num ((S.launches[κ].ℓ.arg j).field o n) ∧
    w = .num ((S.launches[κ].ℓ.arg j).field (o+n) n)

theorem pairSupplied {κ : Fin S.launches.length} {j o n : Nat} {p : Var}
    (h : S.launches[κ].d.params[j]? = some p) (names : (S.launches[κ].d.params.map (·.name)).Nodup) :
    PairSupplied (S := S) κ (pairRead (S := S) κ p o n
      (.num ((S.launches[κ].ℓ.arg j).field o n)) (.num ((S.launches[κ].ℓ.arg j).field (o+n) n))) := by
  intro i q a b v w hi hb eq
  simp only [pairRead, StepOut.mk.injEq, List.cons.injEq, Ev.acc.injEq, Access.mk.injEq,
    Op.read.injEq, true_and, and_true] at eq
  constructor
  · apply Dispatch.supplied (o := o) (n := n) h names i q a b v hi hb
    simp only [Dispatch.argumentRead,eq.1.1,eq.1.2]
  · apply Dispatch.supplied (o := o+n) (n := n) h names i q (a+b) b w hi hb
    simp only [Dispatch.argumentRead,eq.2.1,eq.2.2]

/-- Split an aligned footprint into its read or write events. -/
theorem elems_of_bytes {e : Env Reg Location} {sp : Win} {w c u : Nat} {f : Nat → Location}
    (hb : e.bytes sp (w*c) (w*c) u = some ((List.range (w*c)).map f)) :
    e.elems sp w c u = some ((List.range c).map fun i => (List.range w).map fun j => f (i*w+j)) := by
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
  obtain ⟨_, hg, hb⟩ := hb
  have hj := (Front.mapM_getElem? hb).2
  simp only [Env.elems, hg, Option.bind_eq_bind, Option.bind_some]
  refine mapM_some fun i hi => mapM_some fun j hj' => ?_
  rw [List.mem_range] at hi hj'
  have : i*w+j < w*c := by
    have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ, Nat.mul_comm] at this
    omega
  simpa [this, Nat.add_assoc] using hj (i*w+j)

end Router

variable {g : Gate} {S : Launches} {A B : Launched} {allow : Record → Prop} {t : S.Thread}
  {T : Track (S.prog.env t) (Dispatch.Follows (S := S) t.1 allow)}
  {line : Nat → Flow.Line} {N W i j pc m : Nat} {b : Regs} {rs : List (Nat × Record)}
  {a : Src Reg} {o n x y v w : Nat}

theorem AllReduce.Track.Walk.active {L : Type} {e : Env Reg L} {good : StepOut L → Prop}
    {U : Track e good} {us : List (Nat × StepOut L)} (p : U.Walk i j pc m b us)
    (h : OfText e line N W) (hp : Nat.blt pc N = true) : ¬Exited e (U.state j) := by
  have l := p.here.fetch h hp (Eq.refl _)
  exact fun he => by cases l.symm.trans he

theorem AllReduce.Track.Walk.loadFieldAt (p : T.Walk i j pc m b rs) (H : Router.History g S A B) {param : Var} {idx : Nat}
    (h : OfText (S.prog.env t) line N W)
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.ld .weak (.sp .param) n [x] a))
    (ha : opd W b a = some (param.base + o)) (hn : 0 < n)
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
  exact ⟨p.path.act (p.active h hp) hr,by rw [hz]; exact (p.here.set _ _).next⟩

theorem AllReduce.Track.Walk.loadPairAt (p : T.Walk i j pc m b rs) (H : Router.History g S A B)
    {param : Var} {idx : Nat} (h : OfText (S.prog.env t) line N W)
    (hp : Nat.blt pc N = true) (hc : line pc = (none,.ld .weak (.sp .param) n [x,y] a))
    (ha : opd W b a = some (param.base + o)) (hn : 0 < n)
    (arg : S.launches[t.1].d.params[idx]? = some param)
    (hal : param.align % (n*2) = 0) (ho : o % (n*2) = 0) (he : o+n*2 ≤ param.size)
    (hv : (S.launches[t.1].ℓ.arg idx).field o n = v)
    (hw : (S.launches[t.1].ℓ.arg idx).field (o+n) n = w)
    (ok : allow (pairRead (S := S) t.1 param o n (.num v) (.num w)))
    (fromAllow : ∀ r, allow r → PairSupplied (S := S) t.1 r) :
    T.Walk i (j+1) (pc+1) m ((y,w)::(x,v)::b)
      (rs ++ [(j,pairRead (S := S) t.1 param o n (.num v) (.num w))]) := by
  have bytes := H.param_bytes t (List.mem_of_getElem? arg) (by omega : 0 < n*2) hal ho he
  have mem : (S.prog.env t).elems (.sp .param) n 2 (param.base + o) =
      some [Dispatch.paramBytes (S := S) t.1 param o n, Dispatch.paramBytes (S := S) t.1 param (o+n) n] := by
    rw [elems_of_bytes bytes]
    simp only [Dispatch.paramBytes, show List.range 2 = [0,1] from rfl, List.map_cons, List.map_nil,
      Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.add_assoc]
  have step (u : Told) (c : Pick) :
      Instr.step (S.prog.env t) (T.state j) u c (.ld .weak (.sp .param) n [x,y] a) =
      some (pairRead (S := S) t.1 param o n (u.own 0) (u.own 1),
        (((T.state j).set x ((u.own 0).loaded n (c.num 0))).set y ((u.own 1).loaded n (c.num 1))).adv) := by
    simp only [Instr.step,loadStep,p.here.kn.opd h ha, Option.bind_eq_bind, Option.bind_some,
      List.length_cons,List.length_nil,mem]
    rfl
  let u₀ := {Told.all with own := fun k => if k = 0 then Val.num v else Val.num w}
  have can : Can (S.prog.env t) (T.state j) (.ld .weak (.sp .param) n [x,y] a) :=
    ⟨u₀,.all,_,_,step _ _⟩
  have l := p.here.fetch h hp hc
  have chosen : Dispatch.Follows (S := S) t.1 allow (T.recd j) := by
    apply T.prefer
    refine ⟨pairRead (S := S) t.1 param o n (.num v) (.num w),
      (((T.state j).set x (Val.loaded n (.num v) 0)).set y (Val.loaded n (.num w) 0)).adv,?_,?_⟩
    · unfold Valid
      rw [l]
      exact ⟨u₀,.all,step u₀ .all⟩
    · refine ⟨?_,by simp [pairRead,refused],ok⟩
      intro i q o n r _ _ hr
      simp [pairRead,Dispatch.argumentRead] at hr
  obtain ⟨u,c,hs⟩ := T.took l can
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step u c)))
  obtain ⟨h₁,h₂⟩ := fromAllow _ chosen.2.2 idx param o n _ _ arg hn hr
  rw [hv] at h₁
  rw [hw] at h₂
  rw [h₁,h₂] at hr hz
  have lt : v < 2^(8*n) := by
    rw [← hv,Nat.field,pow_mul]
    exact Nat.mod_lt _ (by positivity)
  have lt' : w < 2^(8*n) := by
    rw [← hw,Nat.field,pow_mul]
    exact Nat.mod_lt _ (by positivity)
  simp only [Val.loaded,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt lt'] at hz
  exact ⟨p.path.act (p.active h hp) hr,by rw [hz]; exact ((p.here.set _ _).set _ _).next⟩

end Lachesis

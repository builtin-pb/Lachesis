import Proofs.Kit.FaultReach
import Proofs.Kit.Walk
import Proofs.Kit.Events

/-!
# A thread's query sees its own later asynchronous arrival

The query in T438 / T438b can already be true. Here its answer first controls the
alignment of an intervening store, either to shared before the copy or to global
after it. S:7237–7240 leaves the asynchronous arrival unordered with instructions
other than the copies. On sm_90a, sm_100a and sm_103a ptxas issues that arrival before
even using the answer in the global case. Neither inserted store has a GPU result.

In an ordinary failure the prefix would lack the arrive-on, its only source of a
completed phase (`ordinary`). Counting the independent arrival issued past the
failure makes the program undefined (`issued`), through a fault cycle (`cycle`).
-/

namespace Lachesis.OneShot
open Runner Replay

set_option maxHeartbeats 2000000

private def text (g : Bool) :=
  if g then include_str "../../litmus/queries/one-shot-query-feeds-misaligned-global-store-before-async-arrive.litmus"
  else include_str "../../litmus/queries/one-shot-query-feeds-misaligned-store-before-async-arrive.litmus"
private def file (g : Bool) := (testOf (text g)).toOption.get (by cases g <;> native_decide)
/-- The run the search finds undefined, keeping every location. -/
private def hit (g : Bool) := ((file g).sample "undefined").get (by cases g <;> native_decide)
private def x (g : Bool) := (hit g).2
def program (g : Bool) := (x g).prog (file g).R.d

private abbrev T (g : Bool) := RTh (x g)
private abbrev L (g : Bool) := RLoc (x g)
private abbrev S := TState Front.Reg
private abbrev Rec (g : Bool) := StepOut (L g)
private def t (g : Bool) : T g := ⟨0,by cases g <;> native_decide⟩
private def e (g : Bool) := (program g).env (t g)
private def bar (g : Bool) : Src Front.Reg := match (e g).code[(e g).start.pc]? with
  | some (_, .mbInit a _) => a
  | _ => .imm 0
private def test (g : Bool) : Instr Front.Reg := .test .cta 0 (bar g) .parity (.imm 0)
private def after (g : Bool) (n : Nat) : S := ((e g).start.adv.set 0 n).adv
private def parity := Cond.parity false
private def phase (g : Bool) : List (L g) :=
  (((e g).start.adv.val (e g) (bar g)).bind ((e g).mbar (.sp .shared))).getD []

private def Away (g : Bool) (r : Rec g) :=
  (r.own = [] ∨ r.own = [[.issue .cpAsync]]) ∧
    ∀ s ∈ r.unit, ∀ b ∈ s, ∀ l ∈ b.fp, l ∉ phase g

private def cp : Src Front.Reg × Src Front.Reg := match (e true).code[(after true 1).pc]? with
  | some (_, .cpAsync d a ..) => (d,a)
  | _ => (.imm 0,.imm 0)

/-- The copy touches no byte of the barrier. -/
private theorem copy {r : Rec true} {u : S} (hv : Valid (e true) (after true 1) r u) :
    Away true r ∧ u = (after true 1).adv := by
  have hc : (e true).code[(after true 1).pc]? = some (none,.cpAsync cp.1 cp.2 4 (.imm 4)) :=
    by native_decide
  obtain ⟨_,_,hq⟩ := valid_line hc hv
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at hq
  obtain ⟨n,hn,_,_,d,hd,ld,hld,s,hs,he⟩ := hq
  change some 4 = some n at hn
  obtain rfl := Option.some.inj hn
  cases hls : (e true).bytes (.sp .global) 4 4 s <;> simp [hls] at he
  rename_i ls
  obtain ⟨rfl,rfl⟩ := he
  have disj : ∀ l ∈ (((after true 1).val (e true) cp.1).bind
      ((e true).bytes (.sp .shared) 4 4)).getD [] ++
      (((after true 1).val (e true) cp.2).bind ((e true).bytes (.sp .global) 4 4)).getD [],
      l ∉ phase true := by native_decide
  simp only [hd,hs,Option.bind_some,hld,hls,Option.getD_some] at disj
  refine ⟨⟨.inr rfl,?_⟩,rfl⟩
  intro bs hbs
  obtain rfl := List.mem_singleton.mp hbs
  intro b hb l hl
  rcases List.mem_cons.mp hb with rfl|hb
  · exact disj l (List.mem_append.mpr (.inr hl))
  · obtain rfl := List.mem_singleton.mp hb
    exact disj l (List.mem_append.mpr (.inl (List.mem_of_mem_take hl)))

/-- In a failure, only the query and fresh phase are allowed to touch the barrier. -/
private theorem blocked (g : Bool) {rs : List (Rec g)} {z : S} (h : Run (e g) (e g).start rs z)
    (hn : Prog.NoStep (e g) z) :
    ∃ a c v xs, rs = ⟨[[.acc ⟨a,.fresh c⟩]],[]⟩ ::
      ⟨[[.acc ⟨phase g,.read (.strong .relaxed .cta) (.test parity) v⟩]],[]⟩ :: xs ∧
      parity.eval v = some true ∧ ∀ r ∈ xs, Away g r := by
  have hinit : (e g).code[(e g).start.pc]? = some (none,.mbInit (bar g) (.imm 1)) :=
    by cases g <;> native_decide
  have htest : (e g).code[(e g).start.adv.pc]? = some (none,test g) := by cases g <;> native_decide
  have next {s : S} {p} (hc : (Cert.stepAt (e g) s p).isSome) (hh : Run (e g) s [] z) : False := by
    have eq : z = s := hh
    subst z
    obtain ⟨⟨_,_⟩,hx⟩ := Option.isSome_iff_exists.mp hc
    exact hn.2 _ _ (Cert.valid_of hx)
  rcases rs with _ | ⟨q,rs⟩
  · exact (next (p := idle) (by cases g <;> native_decide) h).elim
  obtain ⟨u,hv,h⟩ := h
  obtain ⟨a,c,rfl,_,_,rfl⟩ := valid_mbInit hinit hv
  rcases rs with _ | ⟨r,xs⟩
  · exact (next (p := idle) (by cases g <;> native_decide) h).elim
  obtain ⟨u,hv,h⟩ := h
  unfold test at htest
  obtain ⟨told,_,hq⟩ := valid_line htest hv
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at hq
  obtain ⟨_,ha,b,hb,_,_,n,hv,hq⟩ := hq
  change some 0 = some n at hv
  obtain rfl := Option.some.inj hv
  cases hq
  have eq : phase g = b := by simp [phase,ha,hb]
  generalize told.own 0 = v at h ⊢
  change Run (e g) (after g (if parity.eval v = some true then 1 else 0)) xs z at h
  by_cases ok : parity.eval v = some true
  · rw [ite_eq_left ok] at h
    subst b
    refine ⟨a,c,v,xs,rfl,ok,?_⟩
    have silent (r : Rec g) (hr : r = ⟨[],[]⟩) : Away g r := by simp [Away,hr]
    cases g with
    | false =>
      have fw : walk (e false) (after false 1) 10 = some (List.replicate 4 ⟨[],[]⟩,some 6) :=
        by native_decide
      exact fun r hr => silent r (List.mem_replicate.mp ((walk_of fw h).1.subset hr)).2
    | true =>
      rcases xs with _ | ⟨r,xs⟩
      · simp
      obtain ⟨_,hv,h⟩ := h
      obtain ⟨hr,rfl⟩ := copy hv
      have fw : walk (e true) (after true 1).adv 10 = some (List.replicate 4 ⟨[],[]⟩,some 7) :=
        by native_decide
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact hr
      exact silent q (List.mem_replicate.mp ((walk_of fw h).1.subset hq)).2
  · rw [ite_eq_right ok] at h
    exact (progress_of (show progress (e g) (after g 0) 16 = true by cases g <;> native_decide) h hn).elim

/-- No ordinary source can make the phase complete. The fresh phase has parity zero,
and a numerical read value cannot be a completed mbarrier phase. -/
theorem ordinary (g : Bool) : ¬(program g).OrdinaryFailure := by
  intro failure
  obtain ⟨rs,_,⟨u,z,h,hn,_⟩,E,G,hx,ha⟩ := failure.stuck (by cases g <;> native_decide)
  have only : ∀ u, u = t g := by cases g <;> native_decide
  obtain rfl := only u
  obtain ⟨a,c,v,xs,eq,yes,rest⟩ := blocked g h hn
  have shape : ∀ u r, r ∈ rs u → r = ⟨[[.acc ⟨a,.fresh c⟩]],[]⟩ ∨
      r = ⟨[[.acc ⟨phase g,.read (.strong .relaxed .cta) (.test parity) v⟩]],[]⟩ ∨ Away g r := by
    intro u r hr
    rw [only u,eq] at hr
    exact (List.mem_cons.mp hr).imp_right fun h => (List.mem_cons.mp h).imp_right (rest _)
  have init {w : E} {l v} (he : G.ev w = .init l v) : v = (program g).init l := hx.initial_value he
  obtain ⟨name,_,cov,hv,_⟩ := hx
  have ho : ownAt rs (t g) 1 0 0 =
      some (.acc ⟨phase g,.read (.strong .relaxed .cta) (.test parity) v⟩) := by simp [ownAt,eq]
  obtain ⟨r,pos⟩ := cov (.own (t g) 1 0 0) (by simp [Prog.evAt,ho])
  have he := Prog.ev_own hv pos ho
  have src (w : E) (l : L g) (hs : G.rf w l r) : parity.eval (G.wv w) ≠ some true := by
    cases hw : G.ev w with
    | init a v =>
      rw [Exec.wv,hw,init hw]
      exact (show ∀ l, parity.eval ((program g).init l) ≠ some true by cases g <;> native_decide) a
    | own u p k o =>
      obtain ⟨i,j,_,_,ho⟩ := Prog.own_name hv hw
      simp only [ownAt,Option.bind_eq_some_iff] at ho
      obtain ⟨q,hq,s,hs,hj⟩ := ho
      have mem : o ∈ q.own.flatten := List.mem_flatten.mpr ⟨s,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
      rcases shape u q (List.mem_of_getElem? hq) with rfl|rfl|⟨h,_⟩
      · simp at mem; subst o
        simp [Exec.wv,Exec.acc?,hw,Op.mapR,parity,Cond.eval,MbState.fresh]
      · simp at mem; subst o
        simp [Exec.wv,Exec.acc?,hw,Op.mapR,parity,Cond.eval]
      · rcases h with h|h <;> simp [h] at mem
        subst o
        simp [Exec.wv,Exec.acc?,hw,parity,Cond.eval]
    | unit i b =>
      obtain ⟨u,n,_,_,q,b',_,hq,hb,_,hof⟩ := Prog.unit_name hv hw
      obtain ⟨s,hs',hj⟩ := Option.bind_eq_some_iff.mp hb
      have hqs := List.mem_of_getElem? hs'
      rcases shape u q (List.mem_of_getElem? hq) with rfl|rfl|hu
      · simp at hqs
      · simp at hqs
      obtain ⟨_,_,hl,hl'⟩ := ha.wf.rf_wf w l r hs
      have fp : b.fp = b'.fp := congrArg Access.fp hof
      simp only [Exec.In,Exec.fp,he,hw,fp] at hl hl'
      exact (hu.2 s hqs b' (List.mem_of_getElem? hj) l hl hl').elim
  have wf := ha.wf.rv_wf r (by rw [Exec.Reads,Exec.acc?,he]; rfl)
  have rv : G.rv r = v := by rw [Exec.rv,Exec.acc?,he]; rfl
  rcases wf with ⟨_,w,l,hs,hw⟩ | ⟨⟨n,hn,_⟩,_⟩
  · exact src w l hs (by rw [←hw,rv,yes])
  rw [←rv,hn] at yes
  contradiction

theorem issued (g : Bool) : (program g).Undefined := (file g).certified (hit g) (by cases g <;> native_decide)

theorem cycle (g : Bool) : (program g).FaultCycle := (issued g).ordinary_or_cycle.resolve_left (ordinary g)

#print axioms ordinary
#print axioms issued
#print axioms cycle

end Lachesis.OneShot

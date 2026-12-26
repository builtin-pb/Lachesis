import Kernels.GemmFp4.Reunion
import Kernels.GemmFp4.Seed

/-! # All threads of the pair have arrived before the last cluster wait returns -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {stop : Thread ℓ → Nat} {name : E → Name (Thread ℓ) Loc} {runs : Thread ℓ → List (StepOut Loc)}
  {s t : Thread ℓ} {c : Slot} {q e : E} {m u : Nat}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

theorem Contract.clu_same (h : Contract ℓ text.program) (same : pair s = pair t) :
    ℓ.clusters.clu s.1 = ℓ.clusters.clu t.1 := by
  change ℓ.clusters.cta s.1 0 = ℓ.clusters.cta t.1 0
  rw [h.cta_eq,h.cta_eq,same]

theorem gated (t : Thread ℓ) (win : Bool) : Made t win (heading 124) ∧ Made t win (heading 125) ∧ Made t win (heading 156) :=
  ⟨(made_iff (by decide : 124 ∈ control)).mpr (.inl ⟨rfl,rfl⟩),(made_iff (by decide : 125 ∈ control)).mpr (.inl ⟨rfl,rfl⟩),
    (made_iff (by decide : 156 ∈ control)).mpr (.inl ⟨rfl,rfl⟩)⟩

variable (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : Window ℓ text.program runs X stop) (ad : X.Admitted)
include a h hr hx ad

theorem Window.at_round {r : StepOut Loc} (le : m ≤ stop t) (row : (runs t)[m]? = some r)
    (slot : (tape t (wins ℓ t))[m]? = some c) (op : c.op.isSome) (low : c.spot.pc ≤ 156) :
    ∃ s z : State, s.clu = countAt c.spot.pc ∧ Took Eₜ s (callAt t c.spot (data s)) r z := by
  obtain ⟨_,run⟩ := hr.1 t
  obtain ⟨x,_⟩ := Flow.of_run run
  have lt := (List.getElem?_eq_some_iff.mp row).1
  obtain ⟨pre,eq⟩ := Flow.of_run (x.prior lt.le)
  have len := List.length_take_of_le lt.le
  have ans := (checked_prefix a h hr.issued hx ad t (List.take_prefix _ _) (len.le.trans le) pre).1
  have v := x.step row
  rw [← eq] at v
  obtain ⟨d,now,at_⟩ := next_slot h a ans v
  have step := slot_steps h a t (wins ℓ t) pre ans
  have count := (kept (x := pre) (List.getElem?_eq_some_iff.mp now).1.le
    (fun j lt b hit => (step _ lt.le _ hit).2 lt)).2
  rw [len] at now
  obtain rfl := Option.some.inj (now.symm.trans slot)
  exact ⟨_,_,(count (at_.1 ▸ low)).trans (congrArg countAt at_.1),did_call h a (List.mem_of_getElem? now) op at_ v⟩

theorem Window.last_arrival (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
    (arr : X.Arrival (.cround u 2) e) :
    ∃ t i o x, name e = .own t i 2 0 ∧ i ≤ stop t ∧
      (∃ c : Slot, (tape t (wins ℓ t))[i]? = some c ∧ c.spot = heading 125) ∧ ℓ.clusters.clu t.1 = u ∧
      X.ev e = .own t (t,i) 2 (.acc ⟨[.cround u 2],.rmw (.strong (.relaxed,o) .cluster) .rendezvousArrive none x⟩) := by
  obtain ⟨t,_,j,sm,x,ev⟩ := arr
  obtain ⟨i,k,rfl,key,here⟩ := Prog.own_name named ev
  obtain ⟨r,row,hit⟩ := Option.bind_eq_some_iff.mp here
  have le := hx.past ev
  obtain ⟨c,slot,op,s,_,mark,pc,_⟩ := hx.touched h a hr ad le row
    (Touch.own hit (show Loc.cround u 2 ∈ [_] from List.mem_singleton_self _))
  obtain ⟨g,b,line,form⟩ := mark
  have lines : Static.lines (fun n gi => !(gi.2 matches .cluArrive _ | .cluWait) ||
      [97,98,115,116,125,156].contains n) 0 text.program.body := by by_reduction
  have which : c.spot.pc ∈ [97,98,115,116,125,156] := by
    rw [← pc]
    cases b <;> cases form <;> simpa using Static.lines.get lines line
  simp only [List.mem_cons,List.not_mem_nil,or_false] at which
  obtain ⟨v,z,cl,took⟩ := hx.at_round a h hr ad le row slot op (by omega)
  have alt : callAt t c.spot (data v) = .cluWait ∨
      callAt t c.spot (data v) = .cluArrive .relaxed ∧ c.spot.pc ∈ [97,115,125] := by
    unfold callAt
    rcases which with e|e|e|e|e|e <;> rw [e] <;> first | exact .inl rfl | exact .inr ⟨rfl,by decide⟩
  obtain ⟨told,pick,step⟩ := took
  rcases alt with ins|⟨ins,arrives⟩
  all_goals
    rw [ins] at step
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,step⟩ := step
    rcases meetStep_cases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
    all_goals
      rcases j with _|_|_|j <;> rcases k with _|_|k <;>
        simp [syncEvs,meetEv,env_meet,env_round] at hit
  obtain ⟨⟨eq,two⟩,rfl,rfl⟩ := hit
  have line125 : c.spot.pc = 125 := by
    rw [cl] at two
    simp only [List.mem_cons,List.not_mem_nil,or_false] at arrives
    rcases arrives with l|l|l <;> rw [l] at two <;> first | contradiction | assumption
  have made : Made t (wins ℓ t) c.spot := ⟨_,List.mem_of_getElem? slot,op,rfl⟩
  locate made line125 with site
  exact ⟨t,i,_,_,key,le,⟨_,slot,site⟩,eq,ev⟩

/-- **A returned wait of the last round saw every thread of its pair arrive.** -/
theorem Window.round_seen (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
    (inj : Function.Injective name) {j : Nat} {z : Val} (same : pair s = pair t)
    (eb : X.ev q = .own t (t,j) 2 (.acc ⟨[((ℓ.prog text.program).env t).round 2],
      .read (.strong .acquire .cluster) (.wait (.reached ((ℓ.prog text.program).env t).cluSize)) z⟩)) :
    ∃ a o x i, i ≤ stop s ∧ (∃ c : Slot, (tape s (wins ℓ s))[i]? = some c ∧ c.spot = heading 125) ∧
      X.ev a = .own s (s,i) 2 (.acc ⟨[((ℓ.prog text.program).env t).round 2],.rmw (.strong (.relaxed,o) .cluster) .rendezvousArrive none x⟩) ∧ X.Obs a q := by
  let P := ℓ.prog text.program
  let peers := Finset.univ.filter fun y => P.clu (P.cta y) = P.clu (P.cta t)
  have admitLaunch := a
  have he := hx.events
  have thread {e y} {i k : Nat} {z : Ev Loc} (ev : X.ev e = .own y (y,i) k z) : X.thOf e = some y := by simp [thOf,ev]
  have size : (P.env t).cluSize = peers.card := (ℓ.prog_launch text.program a t).2.1
  have count : X.Counted ((P.env t).round 2) := cluster_counted hr he _ _
  obtain ⟨a,arr,th,obs⟩ := count.reunion ad (Counted.finite he _) peers size.ge
    (fun a ha => by obtain ⟨y,_,_,_,_,_,_,clu,ev⟩ := hx.last_arrival admitLaunch h hr ad named ha; exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,clu⟩,thread ev⟩)
    (by
      intro e he f hf eq
      obtain ⟨y,_,_,_,ny,_,⟨c,hc,sc⟩,_,ev⟩ := hx.last_arrival admitLaunch h hr ad named he
      obtain ⟨y',_,_,_,ny',_,⟨c',hc',sc'⟩,_,ev'⟩ := hx.last_arrival admitLaunch h hr ad named hf
      obtain rfl := Option.some.inj ((thread ev).symm.trans (eq.trans (thread ev')))
      obtain rfl := (sorted_index (tape_sorted _ _) hc hc').2.mp (sc.trans sc'.symm)
      exact inj (ny.trans ny'.symm)) eb s (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.clu_same same⟩)
  obtain ⟨_,i,o,x,_,le,at_,_,ea⟩ := hx.last_arrival admitLaunch h hr ad named arr
  obtain rfl := Option.some.inj ((thread ea).symm.trans th)
  have group : X.cluOf a = X.cluOf q := by
    obtain ⟨_,_,_,_,_,_,clu,_⟩ := he
    rw [cluOf,cluOf,hx.events.own_cta ea,hx.events.own_cta eb,clu]
    exact h.clu_same same
  refine ⟨a,o,x,i,le,at_,ea,obs (MorallyStrong.of_acc ea eb (.inr ⟨?_,?_⟩))⟩
  all_goals simp [ScopeIncludes,scope?,acc?,ea,eb,Op.scope?,group]

end Lachesis.GemmFp4

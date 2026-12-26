import Kernels.GemmFp4.RoundWord
import Kernels.GemmFp4.LocalWait
import Proofs.Kit.Launch

/-! # Every earlier cluster arrival is already counted -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

private theorem head_arrivals {r : Role} (ok : r.Ok) :
    ([97,115,125].all fun p : Nat => r.legs.head.log.any fun a => a.pc == p && a.op.isSome) = true := by
  by_roles ok

variable {ℓ : KLaunch} {t u : Thread ℓ} {k m n : Nat} {c d : Slot} {s z : State} {r : StepOut Loc}

private theorem arrives_at (t : Thread ℓ) (p : Nat) (yes : p ∈ [97,115,125]) :
    ∃ j : Nat, ∃ b : Slot, (tape t (wins ℓ t))[j]? = some b ∧ b.spot = ⟨0,0,0,0,p⟩ ∧ b.op.isSome := by
  have meet := List.all_eq_true.mp (head_arrivals (Contract.kind_role t (wins ℓ t))) _ yes
  obtain ⟨entry,mem,hit⟩ := List.any_eq_true.mp meet
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  rw [Bool.and_eq_true,beq_iff_eq] at hit
  refine ⟨j,entry.slot (⟨0,0,0,0,·⟩) ((role t (wins ℓ t)).config false true false)
      (rho ℓ (rank t) (kind t) t.2.val (pair t) 0 0),(tape_head t (wins ℓ t) (List.getElem?_eq_some_iff.mp hj).1).trans (by rw [hj]; rfl),?_,hit.2⟩
  exact congrArg (fun p => (⟨0,0,0,0,p⟩ : Spot)) hit.1

local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

theorem did_call (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
    (hit : c ∈ tape t (wins ℓ t)) (op : c.op.isSome) (site : c.At Eₜ s) (v : Valid Eₜ s r z) :
    Took Eₜ s (callAt t c.spot (data s)) r z := by
  have made := (tape_call h a hit).resolve_left (by intro no; simp [no] at op) s
  obtain ⟨_,eq,got⟩ := Option.bind_eq_some_iff.mp made
  have body := site.2
  simp only [eq] at body
  obtain ⟨_,_,_,made',iff⟩ := body
  cases made'.symm.trans got
  exact (iff _ _).mp v

namespace Stall
variable {C : Stall ℓ} (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
include a h

theorem First.passed (first : C.First t c k) (slot : (tape u (wins ℓ u))[m]? = some d)
    (early : ∀ j, time u d.spot j < time t c.spot k) : m < C.stop u := by
  have le := first.reached a h slot (early 0)
  refine le.lt_of_ne fun eq => ?_
  subst m
  obtain ⟨_,e,l,w⟩ := (C.at_front a h u).resolve_left fun ⟨_,len⟩ => (List.getElem?_eq_some_iff.mp slot).1.ne len
  obtain rfl := Option.some.inj (w.here.symm.trans slot)
  exact first.least _ _ _ w (early _)

private theorem present (first : C.First t c k)
    (pc : c.spot.pc ∈ [98,116,156]) (u : Thread ℓ) :
    ∃ e, C.D e ∧ C.X.thOf e = some u ∧
      C.X.Arrival (.cround (ℓ.clusters.clu u.1) (countAt c.spot.pc / 2)) e := by
  obtain ⟨p,hp,lt,round⟩ : ∃ p ∈ [97,115,125], p < c.spot.pc ∧ countAt p / 2 = countAt c.spot.pc / 2 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at pc
    rcases pc with e|e|e <;> rw [e]
    · exact ⟨97,by decide,by decide,rfl⟩
    · exact ⟨115,by decide,by decide,rfl⟩
    exact ⟨125,by decide,by decide,rfl⟩
  obtain ⟨m,d,hit,spot,op⟩ := arrives_at u p hp
  have low : p ≤ 125 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hp; omega
  have passed := first.passed a h hit (by
    intro j
    rw [spot,time,time]
    simp only [ite_true,show ¬(kind u = 4 ∧ 378 ≤ p) by omega,ite_false]
    split_ifs <;> rw [time_lt] <;> omega)
  obtain ⟨s,z,r,row,v,site,ok,_,kept⟩ := C.returned a h passed hit
  have here : s.pc = p := site.1.trans (congrArg Spot.pc spot)
  have clu := kept (by omega)
  rw [here] at clu
  have run : Took ((ℓ.prog text.program).env u) s (.cluArrive .relaxed) r z := by
    have made := did_call h a (List.mem_of_getElem? hit) op site v
    rw [spot] at made
    have call : callAt u ⟨0,0,0,0,p⟩ (data s) = .cluArrive .relaxed := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl <;> rfl
    rw [call] at made
    exact made
  obtain ⟨told,pick,run⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨_,_,run⟩ := run
  rcases meetStep_cases run with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
  swap; · simp [StepOut.fails] at ok
  have ar : ownAt C.runs u m 2 0 = some (.acc ⟨[.cround (ℓ.clusters.clu u.1) (s.clu / 2)],
      .rmw (.strong (.relaxed,.relaxed) .cluster) .rendezvousArrive none (told.own 2)⟩) := by
    rw [ownAt,row]; rfl
  obtain ⟨e,ev⟩ := C.window.done passed ar
  have he := C.restriction.own_iff.mp ev
  refine ⟨e.1,e.2,by rw [Exec.thOf,he],?_⟩
  rw [clu,round] at he
  exact ⟨_,_,_,_,_,he⟩

private theorem round_ready (first : C.First t c k) (pc : c.spot.pc ∈ [98,116,156])
    {b : C.E} {v : Val} (ev : C.X.ev b = .own t (t,C.stop t) k (.acc
      ⟨[.cround (ℓ.clusters.clu t.1) (countAt c.spot.pc / 2)],
        .read (.strong .acquire .cluster) (.wait (.reached ((ℓ.prog text.program).env t).cluSize)) v⟩)) :
    C.X.AnswersLast C.H b := by
  classical
  let P := ℓ.prog text.program
  let word := Loc.cround (ℓ.clusters.clu t.1) (countAt c.spot.pc / 2)
  let A := (Exec.Counted.finite C.exec.upTo word).toFinset.filter C.D
  have hA : ∀ e, e ∈ A ↔ C.X.Arrival word e ∧ C.D e := fun e => by simp [A]
  have enough : (P.env t).cluSize ≤ A.card := by
    rw [show (P.env t).cluSize = _ from (ℓ.prog_launch text.program a t).2.1]
    apply le_trans _ (Finset.card_image_le (s := A) (f := C.X.thOf))
    rw [← Finset.card_image_of_injective _ (Option.some_injective (α := Thread ℓ))]
    apply Finset.card_le_card
    intro x mem
    obtain ⟨u,member,rfl⟩ := Finset.mem_image.mp mem
    have same : ℓ.clusters.clu u.1 = ℓ.clusters.clu t.1 := (Finset.mem_filter.mp member).2
    obtain ⟨e,done,th,ar⟩ := present a h first pc u
    rw [same] at ar
    exact Finset.mem_image.mpr ⟨e,(hA e).2 ⟨ar,done⟩,th⟩
  obtain ⟨init,hi⟩ := C.exec.initial word
  have ini : C.X.IsInit init := ⟨_,_,hi⟩
  have mem : C.X.In init word := by simp [Exec.In,fp,hi]
  obtain ⟨⟨w,wr,at_,last⟩,all⟩ := (cluster_counted C.run C.exec.upTo _ _).last
    C.restriction C.admitted ini mem (C.hang.1 _ ini) hA
  change C.X.ev b = .own t (t,C.stop t) k (.acc ⟨[word],
    .read (.strong .acquire .cluster) (.wait (.reached (P.env t).cluSize)) v⟩) at ev
  refine ⟨.arrived A.card,rfl,⟨w,word,by simp [Exec.In,fp,ev,Ev.fp],wr,at_,last⟩,?_,?_⟩
  · intro w l atB written onWord maximal
    obtain rfl : l = word := by simpa [Exec.In,fp,ev,Ev.fp] using atB
    exact all _ written onWord maximal
  simp [acc?,ev,Op.withVal,Op.answers,Cond.eval,enough]

theorem First.no_cluster (first : C.First t c k) : c.spot.pc ∉ [98,116,156] := by
  intro pc
  obtain ⟨b,j,y,w,ev,blocks,r,s,z,row,hit,clock,v,site,took,kept⟩ := first.wait
  have instruction : callAt t c.spot (data s) = .cluWait := by
    unfold callAt
    simp only [List.mem_cons,List.not_mem_nil,or_false] at pc
    rcases pc with e|e|e <;> rw [e] <;> rfl
  have met : c.meets = true := by
    have op : c.op ≠ none := by
      intro no
      have line := site.2
      simp only [no] at line
      simp [line.2 _ _ v] at hit
    have made := (tape_call h a (List.mem_of_getElem? first.here)).resolve_left op s
    rw [instruction] at made
    exact made_meets made
  rw [instruction] at took
  obtain ⟨told,pick,step⟩ := took
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
  obtain ⟨_,_,step⟩ := step
  rcases meetStep_cases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
  all_goals
    rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv] at hit
    all_goals subst y
  · cases blocks
  · rw [show Instr.maskAt ((ℓ.prog text.program).env t) s .cluWait = full by rfl,
      peers (by rw [h.threads]),clock] at ev
    exact first.no_warp a h met w ev
  · have pc' : s.pc = c.spot.pc := site.1
    have low : s.pc ≤ 156 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at pc; omega
    rw [kept low,pc'] at ev
    exact (round_ready a h first pc ev).not_blocked (C.blocked b w)

end Stall
end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Stall.First.no_cluster

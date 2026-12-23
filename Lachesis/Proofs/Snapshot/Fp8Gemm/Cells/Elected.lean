import Proofs.Snapshot.Fp8Gemm.Cells.Events

/-! # The path of the elected lane

The elected lane of an MMA warp takes none of the branches that skip a multiply or a commit. -/
namespace Lachesis.Gemm.Cells
open Front Project Flow Reader Warp Prologue Iterations

/-- Each election: its line, mask, results and the mask's load; the flag its winner sets, the flag's test and the branch
that the losers take. -/
structure Skip where
  vote : Ballot
  flag : Nat
  test : Nat
  leave : Nat
  target : Nat

def skips' : List Skip :=
  [⟨⟨916,769,770,766,913⟩,767,771,920,929⟩,⟨⟨932,784,785,781,929⟩,782,786,936,948⟩,⟨⟨951,802,803,799,948⟩,800,804,955,967⟩,
    ⟨⟨972,822,823,819,969⟩,820,824,976,986⟩,⟨⟨991,838,839,835,988⟩,836,840,995,998⟩,⟨⟨1006,846,847,843,1003⟩,845,848,1011,1014⟩]

def Skip.shaped (s : Skip) (code : List Flow.Line) : Bool :=
  let p := s.vote.pc
  code[p+1]? == some (some (s.vote.out,true),.alu .mov s.flag [.imm 1]) &&
    code[p+3]? == some (none,.alu (.setp .eq 32 false) s.test [.reg s.flag,.imm 0]) &&
    code[s.leave]? == some (some (s.test,true),.bra s.target) &&
    Interval.check ⟨p+1,p+1,[s.vote.out]⟩ code && Interval.check ⟨p+2,p+3,[s.flag]⟩ code &&
    Interval.check ⟨p+4,s.leave,[s.test]⟩ code && decide (p+3 < s.leave)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
theorem shapes : skips'.all (·.shaped program.body) = true := by by_reduction

theorem fair : ∀ s ∈ skips', s.vote.Good program := by
  intro s hs
  simp only [skips',List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact Mma.lastVote
    | exact Mma.verified _ (by simp [Mma.ballots])

/-- The sites of an MMA warp's elected lane. -/
def chosen : Chart := { anywhere with
  choice := fun p => if p = 889 ∨ (skips'.any (·.leave == p)) then some false else none }

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {t : Thread ℓ} {win : Nat → Nat → Fin 32}

theorem elects (seen : Present v t) (real : ∀ t, (v.run t).Sound) (elec : Warp.Elections ℓ program runs (won win))
    (yes : won win t = true) : (v.run t).Follows chosen := by
  refine ⟨fun k lt g q b site on live => ?_,fun _ _ => rfl⟩
  simp only [chosen] at on
  split at on
  swap; · cases on
  rename_i which
  cases on
  rcases which with pc|which
  · exact (loops seen).known k lt g q false site (by change (if _ = 889 then _ else _) = _; rw [ite_eq_left pc]) rfl
  obtain ⟨s,hs,eq⟩ := List.any_eq_true.mp which
  have pc : ((v.run t).st k).pc = s.leave := (beq_iff_eq.mp eq).symm
  have ok := List.all_eq_true.mp shapes s hs
  simp only [Skip.shaped,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨sets,tests⟩,leaves⟩,keepOut⟩,keepFlag⟩,keepTest⟩,far⟩ := ok
  change program.body[_]? = _ at site
  rw [pc] at site
  cases site.symm.trans leaves
  have clean {j} (hj : j < (runs t).length) := (real t).clean (v.run t) hj
  have test := (v.run t).calculate (xs := [1,0]) (v.start t) rfl lt.le keepTest tests (by omega) pc.le fun j hj at_ => by
    obtain ⟨m,hm,here,_,keep⟩ := Interval.source (v.run t) keepFlag (by rw [v.start]; rfl) (hj.le.trans lt.le) (by omega) at_.le
    obtain ⟨n,hn,vote,_,held⟩ := Interval.source (v.run t) keepOut (by rw [v.start]; rfl) ((hm.trans hj).le.trans lt.le) (by omega) here.le
    have out := ((fair s hs).result (by rw [Scheduler.threads h]) elec (v.start t) vote (by omega) (clean (by omega)) (clean (by omega))).2
    rw [yes] at out
    have one := (v.run t).step (List.getElem?_eq_getElem (show m < (runs t).length by omega))
    have post := one.alu (on := true) (vs := [1]) (by rw [here]; exact sets) (clean (by omega))
      (by simp only [Guard.eval,TState.val,held _ List.mem_cons_self,out]; rfl) (by simp [TState.val])
    simp only [ite_true] at post
    simp [TState.val,keep _ List.mem_cons_self,post,TState.set,TState.adv]
  simp only [Guard.eval,TState.val,test]
  rfl

end Lachesis.Gemm.Cells

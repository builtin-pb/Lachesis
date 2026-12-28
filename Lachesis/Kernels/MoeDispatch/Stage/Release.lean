import Kernels.MoeDispatch.Stage.Barrier
import Kernels.MoeDispatch.Stage.Trace
import Kernels.MoeDispatch.Launch.Access
import Kernels.MoeDispatch.Launch.Lanes
import Kernels.MoeDispatch.Exchange.Record
import Kernels.MoeDispatch.Observed
import Kernels.MoeDispatch.Bar.Path

/-! # From the expert or staging store to the release for combine

For an expert store the release follows a grid wait. For a staging store
use the release of the writer's block, after all the stores by its first
seven warps. The only trigger in that block is the leader's.
-/

namespace Lachesis.Dispatch.Stage
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t u l : S.Thread}
    {P : H.Prefix l (fun _ => True)} {i j s k r m x y : Nat} {a g w : H.E} {d : Bool}

set_option maxRecDepth 5000 in
private theorem Plan.trigger_pos (p : Plan P r m x y d) (pa : P.Aligned)
    (ev : H.X.ev g = .own l (l,i) k (.launchDependents true)) :
    y = 0 ∧ i = tailAt (entry l.1.val) x y m d p.count+4 := by
  obtain ⟨mem,hit⟩ := P.observed pa ev p.walk
  let quiet := fun q : Nat × Record => q.2.own.flatten.all fun e => match e with
    | .launchDependents _ => false | _ => true
  have no {rs : Actions} (hm : (i,P.recd i) ∈ rs) (ok : rs.all quiet = true) : False :=
    Bool.false_ne_true (List.all_eq_true.mp (List.all_eq_true.mp ok _ hm) _
      (List.mem_flatten.mpr hit.mem))
  simp only [actions,List.mem_append] at mem
  rcases mem with (((q|q)|q)|q)|q
  · exact (no q (by unfold admission; split <;> rfl)).elim
  · exact (no q rfl).elim
  · exact (no q (by split_ifs <;> rfl)).elim
  · unfold signal at q
    split at q
    next zero =>
      rcases List.mem_append.mp q with fence|trig
      · exact (no fence rfl).elim
      exact ⟨zero,(Prod.mk.inj (List.mem_singleton.mp trig)).1⟩
    contradiction
  · exact (no q rfl).elim

private theorem Plan.first_trigger (p : Plan P r m x y d) (pa : P.Aligned) (zero : y = 0)
    (go : H.X.LetsGo (fun _ => True) l) :
    ∃ g, H.X.Triggers true g ∧ H.X.ctaOf g = H.X.cta l := by
  rcases go with ⟨g,_,hg,cta⟩|⟨ended,no⟩
  · exact ⟨g,hg,cta⟩
  obtain ⟨_,_,e,_,exit⟩ := H.exit_of_ended ended
  obtain ⟨j,rfl,_⟩ := H.exit_pos exit
  have bound := History.Prefix.exit_lower pa exit p.walk
  rw [last,ite_eq_left zero] at bound
  have trig : P.recd (tailAt (entry l.1.val) x y m d p.count+4) =
      ⟨[[.launchDependents p.first]],[]⟩ := by
    apply fun hm => (p.walk.path.record hm).2.2
    simp [actions,signal,zero,trigger]
  obtain ⟨g,ev,_⟩ := Exchange.previous pa exit
    (i := tailAt (entry l.1.val) x y m d p.count+4) (k := 0)
    (x := .launchDependents p.first) (by omega) (by rw [trig]; rfl)
  cases he : p.first with
  | false =>
    rw [he] at ev
    exact (no g trivial ⟨_,_,_,ev⟩ (ctaOf_own ev)).elim
  | true =>
    rw [he] at ev
    exact ⟨g,⟨_,_,_,ev⟩,ctaOf_own ev⟩

variable (plansT : ∀ t : S.Thread, t.1.val/8%6 = 4 → ∃ P : H.Prefix t (fun _ => True), P.Aligned)
    (hs : s < 8) (idx : t.1.val = launch j 5 s)
    (start : H.X.ev w = .own t (t,0) 0 (.asyncWait .start))
include plansT hs idx start

private theorem released (leader : l.1.val = launch j 4 s) (zero : l.2.2.val = 0) :
    ∃ f n, H.X.ev f = .own l (l,n) 0 (.fence (.thread .release .gpu)) ∧
      H.PastGrid f ∧ (C.direct j s = false → 0 < H.barIndex l n) ∧ H.X.LetsStart f w := by
  have hk : l.1.val/8%6 = 4 := by unfold launch at leader; omega
  have flight : H.X.InFlight l t :=
    H.flight ((H.contract.inFlight _ _).mpr (by unfold launch at idx leader; omega))
  have begin_ : H.X.IsStart w := ⟨_,_,_,start⟩
  have th : H.X.thOf w = some t := by simp [thOf,start]
  obtain ⟨P,pa⟩ := plansT l hk
  obtain ⟨p⟩ := trace P hk
  obtain ⟨g,⟨u,_,_,ev⟩,cta⟩ := p.first_trigger pa zero (H.ok.gridsEnded.2 w l t begin_ th flight)
  rw [ctaOf_own ev,H.cta_location,H.cta_location] at cta
  obtain ⟨same,block⟩ := Prod.mk.inj cta
  obtain ⟨i,_,rfl,_⟩ := H.own ev
  have eq : u = l := by
    have hu : u.1.val/8%6 = 4 := by rw [same,hk]
    obtain ⟨Q,qa⟩ := plansT u hu
    obtain ⟨q⟩ := trace Q hu
    exact thread_ext same block ((q.trigger_pos qa ev).1.trans zero.symm)
  subst u
  let n := tailAt (entry l.1.val) l.2.1.val l.2.2.val (C.slots (l.1.val/48))
    (C.direct (l.1.val/48) (l.1.val%8)) p.count
  have pos : i = n+4 := (p.trigger_pos pa ev).2
  have release : P.recd (n+3) = ⟨[[.fence (.thread .release .gpu)]],[]⟩ := by
    apply fun hm => (p.walk.path.record hm).2.2
    simp [n,actions,signal,zero]
  obtain ⟨f,hf,po⟩ := Exchange.previous pa ev (i := n+3) (k := 0)
    (x := .fence (.thread .release .gpu)) (by omega) (by rw [release]; rfl)
  refine ⟨f,n+3,hf,Exchange.past pa hf ?_ p.grid,?_,?_,?_,?_,begin_,g,l,t,po,⟨_,_,_,ev⟩,
    by simp [thOf,hf],th,flight⟩
  · unfold n tailAt joinAt Site.stageGrid; split_ifs <;> omega
  · intro staged
    have d : C.direct (l.1.val/48) (l.1.val%8) = false := by
      unfold launch at leader
      rwa [show l.1.val/48 = j by omega,show l.1.val%8 = s by omega]
    have lt : joinAt (entry l.1.val) l.2.1.val l.2.2.val (C.slots (l.1.val/48)) p.count < n+3 := by
      simp [n,tailAt,d]; omega
    exact Nat.zero_le _ |>.trans_lt (H.barIndex_lt l (p.arrival d (lt.trans (pa.seen hf))) lt)
  · simp [rel,hf]
  · simp [Writes,acc?,hf]
  · rw [ScopeIncludes,show H.X.scope? f = some .gpu by simp [scope?,hf]]
    change H.X.deviceOf f = H.X.deviceOf w
    rw [H.own_device hf,H.own_device start]
    unfold launch at leader idx; omega

theorem before_start {fp v} (ha : H.X.ev a = .own u (u,i) k (.acc ⟨fp,.write .weak v⟩))
    (owner : u.1.val = launch j 3 s ∨ u.1.val = launch j 4 s ∧ Access H u i k a) :
    ∃ f, H.X.BaseCause a f ∧ H.X.LetsStart f w := by
  rcases owner with expert|⟨stage,store⟩
  · have hj : j < C.count := by have := H.contract.bound t.1; unfold launch at idx; omega
    obtain ⟨l,leader,_,zero⟩ := H.contract.lane hj (s := 4) (by decide) hs (x := 0) (u := 0)
      (by change 0 < max _ 1; omega) (by change 0 < 256; decide)
    obtain ⟨f,_,hf,past,_,lets⟩ := released plansT hs idx start leader zero
    have flight : u.1.val ∈ S.launches[l.1].inFlight :=
      (H.contract.inFlight _ _).mpr (by unfold launch at leader expert; omega)
    obtain ⟨d,wait,kind,_,later⟩ :=
      H.grid_wait (b := f) (u := u) (t := l) (by simp [thOf,hf]) past flight
    have after : H.X.AfterGrid a d := ⟨u,by simp [thOf,ha],wait⟩
    exact ⟨f,after.reach (later.path kind.plain (by simp [Plain,tcgen05,issueOf,hf])).to_reflTransGen,lets⟩
  let l : S.Thread := ⟨u.1,u.2.1,⟨0,(H.admits u.1).launchable.2.1⟩⟩
  obtain ⟨f,n,hf,_,positive,lets⟩ := released plansT hs idx start (l := l) stage rfl
  refine ⟨f,BasePath.reach ?_,lets⟩
  cases store with
  | phase _ _ _ _ _ ev | count _ _ _ _ _ _ ev | source _ _ _ _ _ _ _ _ _ _ _ _ ev =>
    cases ha.symm.trans ev
  | send pa p staged live active a' ha' b hb pos _ _ _ =>
    have lt : i < joinAt (entry u.1.val) u.2.1.val u.2.2.val (C.slots (u.1.val/48)) p.count := by
      rw [joinAt,ite_eq_left live,ite_eq_left active]; omega
    have cut := pa.seen ha
    have ord : H.barIndex u i = 0 := by
      by_contra! ne
      obtain ⟨_,h,arr,_⟩ := H.barIndex_before u (Nat.pos_of_ne_zero ne)
      exact p.before (h.trans cut) (h.trans lt) arr
    have d : C.direct j s = false := by
      unfold launch at stage
      rwa [show u.1.val/48 = j by omega,show u.1.val%8 = s by omega] at staged
    exact H.bar_path ha hf rfl rfl (ord ▸ positive d) (p.before cut lt)

end Lachesis.Dispatch.Stage
#print axioms Lachesis.Dispatch.Stage.before_start

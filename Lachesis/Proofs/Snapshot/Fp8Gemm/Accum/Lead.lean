import Proofs.Snapshot.Fp8Gemm.Accum.Output
import Proofs.Snapshot.Fp8Gemm.Iterations.MmaAgreement
import Proofs.Snapshot.Fp8Gemm.Iterations.MmaRelease

/-! # The MMA warp's wait for an empty accumulator and its commit, visit by visit

The commit's mask selects the two CTAs of the pair. It is issued by the lane that wins the vote before it. -/
namespace Lachesis.Gemm.Accum
open Front Project Flow Reader Iterations Relay Prologue

section
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
trace_registers mask from text in program.body at 838 => 846 with [212,213,16] => [712]
private theorem kept : Interval.check ⟨6,845,[16]⟩ program.body ∧ Interval.check ⟨272,845,[212]⟩ program.body ∧
    Interval.check ⟨273,845,[213]⟩ program.body ∧ Interval.check ⟨839,845,[]⟩ program.body ∧
    Interval.check ⟨0,845,[]⟩ program.body ∧ Interval.check ⟨846,1081,[712]⟩ program.body :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
private theorem copies : program.body[271]? = some (none,.alu .mov 212 [.reg 3]) ∧
    program.body[272]? = some (none,.alu .mov 213 [.reg 4]) ∧
    Interval.check ⟨0,271,[3]⟩ program.body ∧ Interval.check ⟨0,272,[4]⟩ program.body :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
theorem gaps : intact 889 1003 [745,712] program.body ∧ intact 879 887 [] program.body ∧ intact 895 901 [] program.body :=
  ⟨by by_reduction,by by_reduction,by by_reduction⟩
end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {t : Thread ℓ} {i k : Nat} {r : StepOut Loc} {win : Nat → Nat → Fin 32}
local notation "X" => v.run t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

include h in
theorem place_rank (u : Nat) : (ℓ.clusters.place u).1 = ℓ.clusters.rank u % 2 ∧
    (ℓ.clusters.place u).2.1 = ℓ.clusters.rank u / 2 := by
  have low := h.rank_lt u
  simp only [Clusters.rank,linearIndex,Clusters.place,h.cluster] at low ⊢
  omega

theorem pair_mask (role : View.assigned t .mma) (live : k ≤ (runs t).length) (lo : 845 < ((X).st k).pc)
    (hi : ((X).st k).pc ≤ 1081) : ((X).st k).regs 712 = some (3*4^(R/2)) := by
  have warp := role.mma_warp
  have low := h.rank_lt t.1
  refine Calculation.retained (v.start t) rfl kept.2.2.2.2.1 kept.2.2.2.2.2 mask_ok live lo hi
    (vs := [(212,some (R%2)),(213,some (R/2)),(16,some 0)]) ?_ ?_
  · intro z lt pc
    obtain ⟨j,before,at_,_⟩ := Interval.source (X) kept.2.2.2.1 (by rw [v.start]; rfl) (lt.le.trans live) (by omega) pc.le
    have le : j ≤ (runs t).length := by omega
    refine ⟨j,before.le,at_,?_,?_,?_,trivial⟩
    · refine (X).calculate (xs := [R%2]) (v.start t) rfl le kept.2.1 copies.1 (by omega) (by omega) fun m hm pm => ?_
      have := Interval.initial (X) copies.2.2.1 (v.start t) rfl (hm.le.trans le) pm.le
      change ((X).st m).regs 3 = some (ℓ.clusters.place t.1).1 at this
      simp [TState.val,this,(place_rank (h := h) t.1).1]
    · refine (X).calculate (xs := [R/2]) (v.start t) rfl le kept.2.2.1 copies.2.1 (by omega) (by omega) fun m hm pm => ?_
      have := Interval.initial (X) copies.2.2.2 (v.start t) rfl (hm.le.trans le) pm.le
      change ((X).st m).regs 4 = some (ℓ.clusters.place t.1).2.1 at this
      simp [TState.val,this,(place_rank (h := h) t.1).2]
    obtain ⟨m,hm,pm,next,keep⟩ := Interval.source (X) kept.1 (by rw [v.start]; rfl) le (by omega) (by omega)
    rw [keep _ List.mem_cons_self]
    by_cases near : ((X).st (m+1)).pc ≤ 714
    · rw [firstWarp v t (i := m+1) (by omega) (by have := next.1; omega) near,warp]
    have row := (X).step (List.getElem?_eq_getElem (show m < (runs t).length by omega))
    obtain ⟨g,o,site,_⟩ := row.frame
    have := row.edge site (test := fun q => decide (q ≤ 714)) (by
      change program.body[_]? = _ at site
      rw [pm] at site ⊢
      have line : program.body[5]? = some (none,.shfl .idx 16 17 (.reg 15) (.imm 0) (.imm 31) (.imm 4294967295)) := by
        set_option maxRecDepth 64000 in by_reduction
      cases site.symm.trans line
      rfl)
    exact (near (of_decide_eq_true this)).elim
  rw [mask_formula]
  generalize R = r at low ⊢
  interval_cases r <;> rfl

/-- No lane fails the vote before the commit. -/
def Voted (v : View h runs G) (t : Thread ℓ) : Prop :=
  ∀ k < (runs t).length, ((v.run t).st k).pc = 1006 → ((v.run t).st k).fault = false

/-- Where a commit with the pair's mask lands. -/
def pairWords (ℓ : KLaunch) (u off : Nat) :=
  (List.range 2).map fun j => bytes (ℓ.clusters.cta u (ℓ.clusters.rank u/2*2+j)) off 8

private theorem two_targets {e : Env Nat Loc} {src r : Nat} {target : Nat → List Loc} (low : r < 4)
    (good : ∀ j < 2, ∃ y, (Traffic.Input.A 0).routeTo e (r/2*2+j) src = some y ∧ e.mbar .cluster y = some (target j)) :
    (e.dests .cluster (some (3*4^(r/2)))).mapM (Project.commitTarget e src) = some ((List.range 2).map target) := by
  have two : e.dests .cluster (some (3*4^(r/2))) =
      (List.range 2).map fun j => (.cluster,(Traffic.Input.A 0).routeTo e (r/2*2+j)) := by
    interval_cases r <;> rfl
  rw [two,List.mapM_map]
  refine Front.mapM_some fun q mem => ?_
  obtain ⟨y,go,land⟩ := good q (List.mem_range.mp mem)
  change ((Traffic.Input.A 0).routeTo _ _ _).bind _ = _
  rw [go,Option.bind_some,land]

theorem pair_targets {u j off : Nat} (h : Host ℓ program a b c) (room : off+8 ≤ 230400) (al : off%8 = 0) :
    ((ℓ.env program u j).dests .cluster (some (3*4^(ℓ.clusters.rank u/2)))).mapM
      (Project.commitTarget (ℓ.env program u j) (base (ℓ.clusters.rank u) off)) = some (pairWords ℓ u off) := by
  have low := h.rank_lt u
  refine two_targets (e := ℓ.env program u j) (target := fun j => bytes (ℓ.clusters.cta u (ℓ.clusters.rank u/2*2+j)) off 8)
    low fun q lt => ?_
  have hq : ℓ.clusters.rank u/2*2+q < 4 := by omega
  exact ⟨_,Traffic.Input.redirected (u := u) (t := j) (d := .A 0) (off := off) h low hq (by omega),
    h.barrier (t := j) (u := u) layout (.there _ hq) room al⟩

private theorem small {n : Nat} (low : n < 4) : base n (8*slot i) < 2^64 ∧ 3*4^(n/2) < 2^64 := by
  have := slot_lt i
  constructor
  · unfold base PTX.ctaSharedWindow; omega
  interval_cases n <;> decide

section
variable (w : Mma.Worker v win t)
include w

theorem opened (hi : i ≤ (v.book t).last) : ∃ j, (X).Passage (v.head t i) j 853 879 ∧ (X).reach j 879 (Mma.header ℓ i) := by
  have top := Mma.current v w.role w.seen w.lead hi
  obtain ⟨q,pre,gate⟩ := Calculation.move (X) (v.start t) Mma.pair_ok top (Mma.result_pair ℓ i)
  have next : (X).reach (q+1) 879 (Mma.header ℓ i) := (X).jump_over (v.start t) Mma.bypass gate
  exact ⟨q+1,pre.join (gate.cross next (by decide)),next⟩

theorem lead_entered (hi : i ≤ (v.book t).last) : ∃ j e, (X).Passage (v.head t i) j 853 879 ∧
    (X).reach j 879 [(713,some (bit false i)),(715,some (slot i))] ∧
    opening.Image (X) j e (args R t.2 false 715 (slot i) 713 (bit false i)) := by
  obtain ⟨j,path,out⟩ := opened w hi
  have enter : (X).reach j 879 [(713,some (bit false i)),(715,some (slot i))] :=
    fun le => ⟨(out le).1,(out le).2.2.2.2.2.2.1,(out le).2.2.2.2.2.2.2.2.1,trivial⟩
  obtain ⟨ok,first,last,none,gap⟩ := opening_ok
  obtain ⟨e,im⟩ := v.slice t (fixed h false ((slot_lt i).trans (by decide)) (bit_lt ..)) ok (by rwa [first,last])
    (by rwa [first]) (opening_in t.2 i R) (by simp [Slice.Fragment.Supplied,none])
  exact ⟨j,e,path,enter,im⟩

theorem crosses_empty (hi : i ≤ (v.book t).last) : v.Crosses t .mma 887 i :=
  let ⟨_,_,path,enter,_⟩ := lead_entered w hi; .on path enter gaps.2.1

/-- The inner loop runs at least once, so a visit crosses its fence. -/
theorem crosses_fence (hi : i ≤ (v.book t).last) : v.Crosses t .mma 901 i := by
  obtain ⟨j,path,active⟩ := opened w hi
  obtain ⟨l,chk,test⟩ := Calculation.move (X) (v.start t) Mma.test_ok active (Mma.result_test h i)
  have run : (X).reach (l+1) 890 (Mma.header ℓ i) := (X).jump_over (v.start t) Mma.skip test
  obtain ⟨m,enter,loop⟩ := Calculation.move (X) (v.start t) Mma.arm_ok run (Mma.result_arm h i)
  exact .on ((path.join chk).join ((test.cross run (by decide)).join enter)) loop gaps.2.2

/-- The wait before visit `i` asks for one lap less than the wait for a full accumulator. -/
theorem empty_poll (x : v.At t 887 i k) :
    Polls (runs t) k .relaxed .cluster (bytes t.1 (272+8*slot i) 8) (i/4%2 == 0) := by
  obtain ⟨j,e,path,_,im⟩ := lead_entered w x.bound
  have vals := x.read (d := .mma) once.1 w.role path im (by decide) (by rw [opening_ok.2.2.1]; decide)
    (fixed h false ((slot_lt i).trans (by decide)) (bit_lt ..)) (opening_wait t.2 i (h.rank_lt _))
  have site := sites.2.1
  rw [← x.pc] at site
  have bar := h.barrier (u := t.1) (t := t.2) layout .here (off := 272+8*slot i)
    (by have := slot_lt i; omega) (by omega)
  refine polls (Trace.atWait (v.start t) x.live site vals ⟨_,bar⟩).2 bar ?_
  refine Bool.eq_iff_iff.mpr ?_
  simp only [Phase.odd,bit,Rotation.lap,Rotation.bit,Bool.not_false,ite_true,beq_iff_eq]
  omega

variable (votes : Voted v t)
include votes

theorem closed (hi : i ≤ (v.book t).last) : ∃ j e, (X).Passage (v.head t i) j 853 1003 ∧
    closing.Image (X) j e (args R t.2 (won win t) 745 (base R (8*slot i)) 712 (3*4^(R/2))) := by
  obtain ⟨j,e,path,_,im⟩ := lead_entered w hi
  have out := im.finish (opening_out t.2 i (h.rank_lt _))
  have mid := im.walk
  rw [opening_ok.2.1,opening_ok.2.2.1] at mid
  rw [opening_ok.2.2.1] at out
  obtain ⟨l,go,keep⟩ := (X).cross (i := e) gaps.1 (fun le => ⟨(out le).1.ge,(out le).1.le.trans (by decide)⟩)
  have enter : (X).reach l 1003 [(712,some (3*4^(R/2))),(745,some (base R (8*slot i)))] := fun le =>
    ⟨go.endAt le,pair_mask w.role le (by rw [go.endAt le]; decide) (by rw [go.endAt le]; decide),
      (keep le 745 (by decide)).trans (out (go.le.trans le)).2.1,trivial⟩
  obtain ⟨ok,first,last,vote,gap⟩ := closing_ok
  have low := h.rank_lt t.1
  have small := small (i := i) low
  obtain ⟨f,im'⟩ := v.slice t (fixed h (won win t) small.1 small.2) ok (by rwa [first,last])
    (by rwa [first]) (closing_in t.2 i R _ (won win t)) fun k _ lt post d term mem => by
      rw [vote,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq] at mem
      obtain ⟨pc,rfl,rfl⟩ := mem
      exact Mma.lastVote.result (by rw [Scheduler.threads h]) w.elec (v.start t) pc lt (votes k lt pc) post
  exact ⟨l,f,(path.join mid).join go,im'⟩

/-- The commit of visit `i`, by the winning lane, arrives once at the pair's two full words. -/
theorem full_row (x : v.At t 1013 i k) : won win t ∧ ∀ out, (runs t)[k]? = some out →
    Committed out (pairWords ℓ t.1 (240+8*slot i)) := by
  obtain ⟨j,e,path,im⟩ := closed w votes x.bound
  have low := h.rank_lt t.1
  have small := small (i := i) low
  have vals := x.read (d := .mma) once.2.1 w.role path im (by decide) (by rw [closing_ok.2.2.1]; decide)
    (fixed h _ small.1 small.2) (closing_pay t.2 i low _ (won win t))
  obtain ⟨lo,hi⟩ := x.inside (d := .mma) once.2.1 w.role path im (by decide) (by rw [closing_ok.2.2.1]; decide)
  refine ⟨im.ran (v.start t) (closing_vote _ R _ _ (won win t)) lo hi x.live x.pc,?_⟩
  obtain ⟨p,m,addr,sel,eq⟩ := Warp.mapM_two vals
  obtain ⟨rfl,rfl⟩ : base R (240+8*slot i) = p ∧ 3*4^(R/2) = m := by simpa using eq
  have site := sites.2.2.2
  rw [← x.pc] at site
  have clean := (X).unfaulted (v.start t) x.live site rfl
  obtain ⟨can,post⟩ := Project.commit addr (cm := some (.reg 712)) (m := some (3*4^(R/2))) (by simp [Option.mapM,sel])
    (pair_targets (u := t.1) (j := t.2) (off := 240+8*slot i) h (by have := slot_lt i; omega) (by omega))
  have ready : Ready Eₜ ((X).st k) := Can.valid site rfl clean can
  exact fun out row => post _ _ (took site rfl clean (ready.valid ((X).step row)))

end
end Lachesis.Gemm.Accum

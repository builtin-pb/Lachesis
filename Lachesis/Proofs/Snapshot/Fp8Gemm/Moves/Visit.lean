import Proofs.Snapshot.Fp8Gemm.Moves.Output

/-! # A whole visit goes through

At a visit's start every warp is level at its loop's header, and the visits before have retired. Then the scheduler
sends the replies; the MMA and output warps read them; the loaders and the leading MMA warps pass the fills; the
leading warps commit; the output warps use the accumulators; the loaders read their replies; and every warp is level at
the next header. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Scheduler Reader Iterations Inputs CLC

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c} {C : Stall (ℓ.prog program)}
  {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u) {win : Nat → Nat → Fin 32}
  {r : Fin 4} {p : Fin 2} {x : Actor} {l : Fin 32} {i j k n : Nat} (team : Workers v u win) (acc : Accum.Team v u win)
local notation "T" => place h u
local notation "S(" y "," k ")" => Trace.st (View.run v (place h u y)) k
local notation "K" => Iterations.count ℓ

/-- Lane `l` of rank `r`'s MMA warp. -/
def mma (r : Fin 4) (l : Fin 32) : Actor := ((r,0),l)

theorem mma_role (r : Fin 4) (l : Fin 32) : View.assigned (T (mma r l)) .mma :=
  (place_job h u _).trans ((by decide : ∀ r : Fin 4, job r (0 : Fin 8) = .work .mma) r)

theorem reader_cases (hx : x ∈ readers) :
    (∃ l, x = manager l) ∨ (∃ r l, x = loader r l) ∨ (∃ r l, x = mma r l) ∨ ∃ r y, x = crew r y := by
  obtain ⟨⟨r,w⟩,l⟩ := x
  have := reader_iff.mp hx
  have cases' : ∀ r : Fin 4, ∀ w : Fin 8, job r w ≠ .idle → (r = 0 ∧ w = 1) ∨ w = 2 ∨ w = 0 ∨ 4 ≤ w.val := by decide
  rcases cases' r w this with ⟨rfl,rfl⟩|rfl|rfl|big
  · exact .inl ⟨l,rfl⟩
  · exact .inr (.inl ⟨r,l,rfl⟩)
  · exact .inr (.inr (.inl ⟨r,l,rfl⟩))
  refine .inr (.inr (.inr ⟨r,(⟨w.val-4,by omega⟩,l),?_⟩))
  have : (⟨w.val-4+4,by omega⟩ : Fin 8) = w := Fin.ext (by dsimp only; omega)
  simp only [crew,this]

include f

/-- The visits before a sent one ended with replies that asked for more. -/
theorem lasting (hx : x ∈ readers) (hi : i ≤ f.stream.extra) (earlier : ∀ j < i, f.retired j) :
    i ≤ (v.book (T x)).last := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    obtain ⟨le,past⟩ := earlier i (Nat.lt_succ_self _) _ hx
    change i ≤ (v.book (T x)).last at le
    have diff : i ≠ (v.book (T x)).last := fun e => (Nat.ne_of_lt hi) ((f.agreed hx le past).2.mp e)
    omega

section
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
omit f

theorem load_open : onlyAt 410 439 [417] program.body ∧ onlyAt 543 644 [550] program.body ∧
    intact 425 490 [] program.body := ⟨by by_reduction,by by_reduction,by by_reduction⟩
theorem gives : intact 1130 1740 [] program.body ∧ program.body[1740]? = some (none,
    .arrive (.strong (.relaxed,.relaxed) .cluster) .cluster 1534 (.disp 1533 32 0) (.imm 1) (.imm 0)) :=
  ⟨by by_reduction,by by_reduction⟩
theorem mma_open : onlyAt 853 895 [859,887] program.body ∧ onlyAt 1003 1025 [] program.body ∧
    onlyAt 853 1025 [859,887,900] program.body := ⟨by by_reduction,by by_reduction,by by_reduction⟩
theorem mma_quiet : (List.range' 853 26 ++ List.range' 1014 11).all (fun p => !Trace.meeting program.body p) ∧
    (List.range' 853 42).all (fun p => !Trace.meeting program.body p) ∧ Trace.meeting program.body 1006 ∧
    intact 1003 1006 [] program.body := ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
end

theorem load_start (hi : i ≤ f.stream.extra) (earlier : ∀ j < i, f.retired j)
    (here : Level f r 2 fun l => v.head (T (loader r l)) i) : Level f r 2 (loads f team r i 0) := by
  have bound (l) := lasting f (loader_reads r l) hi earlier
  have laps (l) := Load.fills (load_worker team r l) (alive f _)
  refine here.advance (word := []) (fun l => ?_) (fun l lo up => ?_)
  · obtain ⟨_,_,all⟩ := laps l
    exact (all i (bound l)).1.start
  change _ ≤ f.stop (loader r l) at lo
  change f.stop (loader r l) < _ at up
  obtain ⟨_,_,all⟩ := laps l
  have y := (all i (bound l)).1
  have cut := (f.cursor (loader r l)).bound
  have region := y.enter.inside lo up cut
  obtain ⟨wait,join|site⟩ := held f load_open.1 region.1 region.2
  · exact join
  have pc : S(loader r l,f.stop (loader r l)).pc = 417 := by simpa using site
  have zero := Permit.whereRank v (t := T (loader r l)) cut (by omega) (by omega)
  have rank : ℓ.clusters.rank (T (loader r l)).1 = r := place_rank h u _
  obtain rfl : r = 0 := Fin.ext (rank.symm.trans zero)
  have paid : v.head (T (loader 0 l)) i + 9 < f.stop (loader 0 l) := (f.offers hi earlier l).2
  obtain ⟨replay,at_⟩ := Permit.offers v zero (loader_role 0 l) (bound l)
  by_cases near : f.stop (loader 0 l) < v.head (T (loader 0 l)) i + 15
  · obtain ⟨_,position⟩ := (f.cursor (loader 0 l)).position (f.actual _) replay lo near
    have : f.stop (loader 0 l) = v.head (T (loader 0 l)) i + 7 := List.mem_singleton.mp position
    omega
  have := (intact.carry (x := v.run (T (loader 0 l))) load_open.2.2 (fun le => (at_ le).ge)
    (fun k a b ok => (y.enter.inside (le_trans (Nat.le_add_right _ _) a) (lt_trans b up) ok).2.trans (by decide)) (not_lt.mp near) cut).1
  omega

theorem load_end (hi : i ≤ f.stream.extra) (earlier : ∀ j < i, f.retired j) (sent : ∀ j ≤ i, f.sent j)
    (here : Level f r 2 (loads f team r i K)) : Level f r 2 fun l => v.head (T (loader r l)) (i+1) := by
  have bound (l) := lasting f (loader_reads r l) hi earlier
  have laps (l) := Load.fills (load_worker team r l) (alive f _)
  have live (l) : loads f team r i K l ≤ (C.runs (T (loader r l))).length := (here.reached l).trans (f.cursor _).bound
  refine here.advance (word := [544]) (fun l => ?_) (fun l lo up => ?_)
  · obtain ⟨_,_,all⟩ := laps l
    exact ((all i (bound l)).1.exit (live l)).2.1
  change _ ≤ f.stop (loader r l) at lo
  change f.stop (loader r l) < _ at up
  obtain ⟨_,_,all⟩ := laps l
  have y := (all i (bound l)).1
  have cut := (f.cursor (loader r l)).bound
  have region := (y.exit (live l)).2.2 _ lo up cut
  obtain ⟨wait,join|site⟩ := held f load_open.2.1 region.1 (Nat.lt_succ_of_le region.2)
  · exact join
  have eq := at_reply (d := .loader) (loader_role r l) ⟨bound l,y.whole.le.trans lo,up⟩ cut (show _ = 550 by simpa using site)
  rw [eq] at wait
  exact (f.no_reply_wait (loader_reads r l) (bound l) sent wait).elim

/-- A lane past an arrival has made it. -/
theorem arrives {sem : Strength (Rd × Wr)} {d : Nat} {a n m : Src Nat} (lt : k < f.stop x)
    (line : program.body[S(x,k).pc]? = some (none,.arrive sem .cluster d a n m)) : ∃ e, v.name e = .own (T x) k 0 0 := by
  have row := List.getElem?_eq_getElem (f.record lt)
  have step := (C.tape (T x)).step row
  rw [← f.actual] at step
  obtain ⟨z,step⟩ := took line rfl (Warp.stepFacts step).1 step
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,out,_⟩ := step
  exact f.event (k := 0) (m := 0) lt row (by rw [← out]; rfl)

/-- Past a visit an output lane has given its accumulator back. -/
theorem emptied (wx : Writes x) (hi : i ≤ (v.book (T x)).last) (reach : v.head (T x) (i+1) ≤ f.stop x) :
    ∃ k e, Cells.Event v (T x) 1740 i k ∧ v.name e = .own (T x) k 0 0 := by
  have role := writer_role (h := h) (u := u) wx
  obtain ⟨m,path,_⟩ := (v.run (T x)).cross (i := v.head (T x) i) gives.1 (fun le => by
    rw [(v.header (T x) role hi le).1]; decide)
  obtain ⟨q,eq,atQ,le,_⟩ := v.boundary (T x) role hi (alive f x)
  have bound := (f.cursor x).bound
  have near : m < q := by
    have atQ : S(x,q).pc = 1852 := atQ (by omega)
    rcases lt_trichotomy m q with lt|e|gt
    · exact lt
    · have := path.endAt (by omega); rw [e] at this; omega
    have := (path.inside le gt (by omega)).2; omega
  have pc := path.endAt (show m ≤ (C.runs (T x)).length by omega)
  have ev : Cells.Event v (T x) 1740 i m := ⟨⟨hi,path.le,by omega⟩,by omega,pc⟩
  obtain ⟨e,he⟩ := arrives f (show m < f.stop x by omega) (by rw [pc]; exact gives.2)
  exact ⟨m,e,ev,he⟩

include acc in
theorem lead_start (hi : i ≤ f.stream.extra) (earlier' : ∀ j < i, f.retired j) (sent : ∀ j ≤ i, f.sent j)
    (outs : ∀ x, Writes x → v.head (T x) i ≤ f.stop x)
    (here : Level f (lead p) 0 fun l => v.head (T (leader p l)) i) : Level f (lead p) 0 (uses f team p i 0) := by
  have bound (l) := lasting f (leader_role (h := h) (u := u) p l).reader hi earlier'
  have laps (l) := (Mma.fills (lead_worker acc.toWorkers p l) (alive f _) (bound l)).1
  refine here.advance (word := []) (fun l => (laps l).start) (fun l lo up => ?_)
  change _ ≤ f.stop (leader p l) at lo
  change f.stop (leader p l) < _ at up
  have cut := (f.cursor (leader p l)).bound
  have region := (laps l).enter.inside lo up cut
  obtain ⟨wait,join|site⟩ := held f mma_open.1 region.1 region.2
  · exact join
  have within : v.Within (T (leader p l)) i (f.stop (leader p l)) := by
    obtain ⟨q,eq,atQ,le,_⟩ := v.boundary (T (leader p l)) (leader_role p l) (bound l) (alive f _)
    refine ⟨bound l,lo,?_⟩
    by_contra! far
    have : S(leader p l,q).pc = 1024 := atQ (by omega)
    have := ((laps l).enter.inside le (lt_trans (show q < f.stop (leader p l) by omega) up) (by omega)).2
    omega
  rcases (show _ = 859 ∨ _ = 887 by simpa using site) with pc|pc
  · have eq := at_reply (d := .mma) (leader_role p l) within cut pc
    rw [eq] at wait
    exact (f.no_reply_wait (leader_role (h := h) (u := u) p l).reader (bound l) sent wait).elim
  obtain ⟨i',lt,_,y,wy,_,no⟩ := empty_wait_owed f acc ⟨within,C.record wait,pc⟩ wait (fun l' j ev => by
    have calm : C.clock (T (leader p l)) (f.stop (leader p l)) = C.clock (T (leader p l)) (v.head (T (leader p l)) i) := by
      refine still f lo cut (fun k hk => by rw [f.actual]; exact (f.cursor _).clean hk) (fun k a b => ?_)
      have := (laps l).enter.inside a (lt_trans b up) (b.le.trans cut)
      have := List.all_eq_true.mp mma_quiet.2.1 S(leader p l,k).pc (List.mem_range'.mpr ⟨S(leader p l,k).pc-853,by omega,by omega⟩)
      simpa using this
    obtain ⟨m,path,_⟩ := (v.run (T (leader p l'))).cross (i := Mma.opens (lead_worker acc.toWorkers p l') (alive f _) i K) mma_quiet.2.2.2
      (fun le => by rw [(laps l').whole.endAt le]; decide)
    obtain ⟨j',less,vote⟩ := ev.at_.earlier (d := .mma) (p := 1006) ⟨_,(laps l').whole.join path⟩ (by decide)
    have grow := past f less ev.live (by rw [vote.pc]; exact mma_quiet.2.2.1)
    have start := Stall.mono (c := C) vote.lo vote.live
    have same := here.same l l'
    exact calm.trans_lt (same.trans_lt (start.trans_lt grow)))
  have hy : y ∈ readers := (writer_role (h := h) (u := u) wy).reader
  obtain ⟨k,e,ev,pos⟩ := emptied f wy ((Nat.le_of_lt lt).trans (lasting f hy hi earlier'))
    (((v.grows (T y)).monotone lt).trans (outs y wy))
  exact (no k e ev pos).elim

theorem lead_end (hi : i ≤ f.stream.extra) (earlier' : ∀ j < i, f.retired j)
    (here : Level f (lead p) 0 (uses f team p i K)) : Level f (lead p) 0 fun l => v.head (T (leader p l)) (i+1) := by
  have bound (l) := lasting f (leader_role (h := h) (u := u) p l).reader hi earlier'
  have laps (l) := (Mma.fills (lead_worker team p l) (alive f _) (bound l)).1
  have live (l) : uses f team p i K l ≤ (C.runs (T (leader p l))).length := (here.reached l).trans (f.cursor _).bound
  refine here.advance (word := [1006]) (fun l => ((laps l).exit (live l)).2.1) (fun l lo up => ?_)
  have region := ((laps l).exit (live l)).2.2 _ lo up (f.cursor (leader p l)).bound
  obtain ⟨_,join|site⟩ := held f (x := leader p l) mma_open.2.1 region.1 (Nat.lt_succ_of_le region.2)
  · exact join
  cases site

/-- The MMA warp of a CTA that does not lead its pair only reads the replies. -/
theorem follow (odd : r.val%2 ≠ 0) (hi : i ≤ f.stream.extra) (earlier' : ∀ j < i, f.retired j) (sent : ∀ j ≤ i, f.sent j)
    (here : Level f r 0 fun l => v.head (T (mma r l)) i) : Level f r 0 fun l => v.head (T (mma r l)) (i+1) := by
  have reads (l) : mma r l ∈ readers := (mma_role (h := h) (u := u) r l).reader
  have bound (l) := lasting f (reads l) hi earlier'
  have away (l k) (live : k ≤ (C.runs (T (mma r l))).length) (lo : 878 < S(mma r l,k).pc) (up : S(mma r l,k).pc ≤ 1013) : False := by
    have := Iterations.Mma.pair_leader v (t := T (mma r l)) live lo up
    rw [place_rank] at this
    exact odd this
  have lines (l k) (lo : v.head (T (mma r l)) i ≤ k) (up : k < v.head (T (mma r l)) (i+1)) (live : k ≤ (C.runs (T (mma r l))).length) :
      853 ≤ S(mma r l,k).pc ∧ S(mma r l,k).pc ≤ 1024 :=
    View.Within.lines ⟨bound l,lo,up⟩ (mma_role r l) live (loops .mma)
  refine here.advance (word := []) (fun l => ?_) (fun l lo up => ?_)
  · refine Trace.Score.skip (v.grows _ (Nat.lt_succ_self i)).le fun k lo up live => ?_
    have := lines l k lo up live.le
    have no := away l k live.le
    change Trace.meeting program.body S(mma r l,k).pc = false
    have out : S(mma r l,k).pc ≤ 878 ∨ 1014 ≤ S(mma r l,k).pc := by
      by_contra! mid
      exact no (by omega) (by omega)
    have := List.all_eq_true.mp mma_quiet.1 S(mma r l,k).pc (by
      simp only [List.mem_append,List.mem_range']
      by_cases low : S(mma r l,k).pc ≤ 878
      · exact .inl ⟨S(mma r l,k).pc-853,by omega,by omega⟩
      exact .inr ⟨S(mma r l,k).pc-1014,by omega,by omega⟩)
    simpa using this
  change _ ≤ f.stop (mma r l) at lo
  change f.stop (mma r l) < _ at up
  have cut := (f.cursor (mma r l)).bound
  have region := lines l _ lo up cut
  obtain ⟨wait,join|site⟩ := held f mma_open.2.2 region.1 (Nat.lt_succ_of_le region.2)
  · exact join
  have no := away l _ cut
  rcases (show _ = 859 ∨ _ = 887 ∨ _ = 900 by simpa using site) with pc|pc|pc
  · have eq := at_reply (d := .mma) (mma_role r l) ⟨bound l,lo,up⟩ cut pc
    rw [eq] at wait
    exact (f.no_reply_wait (reads l) (bound l) sent wait).elim
  · exact (no (by omega) (by omega)).elim
  exact (no (by omega) (by omega)).elim

/-- Every warp stands level at the header of visit `i`, and all replies before it have been retired. -/
structure Start (f : Halt v u) (i : Nat) : Prop where
  loaders : ∀ r, Level f r 2 fun l => v.head (T (loader r l)) i
  mmas : ∀ r, Level f r 0 fun l => v.head (T (mma r l)) i
  outs : ∀ r, Together f r false fun x => v.head (T x) i
  retired : ∀ j < i, f.retired j

omit f in
theorem Start.reach {f : Halt v u} (s : Start f i) {d : Client} (role : View.assigned (T x) d) : v.head (T x) i ≤ f.stop x := by
  rcases reader_cases role.reader with ⟨l,rfl⟩|⟨r,l,rfl⟩|⟨r,l,rfl⟩|⟨r,y,rfl⟩
  · unfold View.assigned at role; rw [place_job] at role; cases role
  · exact (s.loaders r).reached l
  · exact (s.mmas r).reached l
  exact ((s.outs r).level y.1).reached y.2

/-- Fills of visits whose end a lane has passed. -/
theorem spent (hi : i ≤ (v.book (T x)).last+1)
    (reach : v.head (T x) i ≤ f.stop x) (n : Nat) (lt : n < i*K) :
    (View.assigned (T x) .loader → Load.Passed f win x n) ∧ (View.assigned (T x) .mma → Mma.Passed f win x n) := by
  have pos := positive h
  have less : n/K < i := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have small : n%K < K := Nat.mod_lt _ pos
  have eq : n/K*K+n%K = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n K
  have bound := (f.cursor x).bound
  have next : v.head (T x) (n/K+1) ≤ f.stop x := ((v.grows (T x)).monotone less).trans reach
  constructor <;> intro role <;> rw [← eq]
  · refine Load.passed f (alive f x) (Nat.le_of_lt_succ (less.trans_le hi)) small fun w => ?_
    obtain ⟨_,_,all⟩ := Load.fills w (alive f x)
    have y := (all _ (Nat.le_of_lt_succ (less.trans_le hi))).1
    obtain ⟨q,e,atQ,l,prior⟩ := v.boundary (T x) role (Nat.le_of_lt_succ (less.trans_le hi)) (alive f x)
    have := (y.whole.cut l atQ prior Iterations.Load.last).1 (by omega)
    have := y.mono (show n%K+1 ≤ K from small) le_rfl
    omega
  refine Mma.passed f (alive f x) (Nat.le_of_lt_succ (less.trans_le hi)) small fun w => ?_
  have y := (Mma.fills w (alive f x) (Nat.le_of_lt_succ (less.trans_le hi))).1
  obtain ⟨q,e,atQ,l,prior⟩ := v.boundary (T x) role (Nat.le_of_lt_succ (less.trans_le hi)) (alive f x)
  have := (y.whole.cut l atQ prior Iterations.Mma.leave).1 (by omega)
  have := y.mono (show n%K+1 ≤ K from small) le_rfl
  omega

include acc in
/-- **A visit that starts ends.** -/
theorem visit_passes (hi : i ≤ f.stream.extra) (s : Start f i) : Start f (i+1) := by
  have sent (j) (le : j ≤ i) : f.sent j := f.requested (le.trans hi) fun k lt => s.retired k (lt.trans_le le)
  have bound {x : Actor} {d : Client} (role : View.assigned (T x) d) : i ≤ (v.book (T x)).last :=
    lasting f role.reader hi s.retired
  have loaders (r) := load_start f acc.toWorkers hi s.retired (s.loaders r)
  have leaders (p) := lead_start f acc.toWorkers acc hi s.retired sent (fun x wx => s.reach (writer_role wx)) (s.mmas (lead p))
  obtain ⟨loaded,led,_⟩ := fills_pass (team := acc.toWorkers) (fun r l => bound (loader_role r l)) (fun p l => bound (leader_role p l))
    loaders leaders
    (fun n lt r l => (spent f (bound (loader_role r l)).step (s.reach (loader_role r l)) n lt).1 (loader_role r l))
    (fun n lt p l => (spent f (bound (leader_role p l)).step (s.reach (leader_role p l)) n lt).2 (leader_role p l))
    le_rfl
  have newLoaders (r) := load_end f acc.toWorkers hi s.retired sent (loaded r)
  have newLeaders (p) := lead_end f acc.toWorkers hi s.retired (led p)
  have newMmas (r : Fin 4) : Level f r 0 fun l => v.head (T (mma r l)) (i+1) := by
    by_cases even : r.val%2 = 0
    · have : lead (Inputs.group r) = r := Fin.ext (by simp only [lead,Inputs.group]; omega)
      have next := newLeaders (Inputs.group r)
      simp only [leader,this] at next
      exact next
    exact follow f even hi s.retired sent (s.mmas r)
  have newOuts (r : Fin 4) : Together f r false fun x => v.head (T x) (i+1) := by
    refine output_step f acc (fun y => bound (crew_role y)) (s.outs r) sent fun i' le => ?_
    exact filled f acc (fun l => le.trans (bound (leader_role _ l))) (fun l =>
      ((v.grows _).monotone (Nat.succ_le_succ le)).trans ((newLeaders (Inputs.group r)).reached l)) r
  refine ⟨newLoaders,newMmas,newOuts,fun j lt => ?_⟩
  rcases (show j < i ∨ j = i by omega) with less|rfl
  · exact s.retired j less
  intro x hx
  have done {d : Client} (role : View.assigned (T x) d) (reach : v.head (T x) (j+1) ≤ f.stop x) :
      j ≤ (v.book (T x)).last ∧ (v.book (T x)).ack j < f.stop x :=
    ⟨bound role,(v.answer_span (T x) role (bound role) (alive f x)).2.trans_le reach⟩
  rcases reader_cases hx with ⟨l,rfl⟩|⟨r,l,rfl⟩|⟨r,l,rfl⟩|⟨r,y,rfl⟩
  · exact f.retire sent
  · exact done (loader_role r l) ((newLoaders r).reached l)
  · exact done (mma_role r l) ((newMmas r).reached l)
  exact done (crew_role y) (((newOuts r).level y.1).reached y.2)

include acc in
/-- Every visit goes through. -/
theorem visits_pass (s : Start f 0) (hi : i ≤ f.stream.extra+1) : Start f i := by
  induction i with
  | zero => exact s
  | succ i ih => exact visit_passes f acc (by omega) (ih (by omega))

end Lachesis.Gemm.Moves

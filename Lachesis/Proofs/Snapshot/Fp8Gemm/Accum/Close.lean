import Proofs.Snapshot.Fp8Gemm.Accum.Tail

/-! # The teardown handshake of a pair

After its last visit each lane of the MMA warp arrives once at the other CTA's word and waits for the 32 arrivals at its
own: the follower's lanes arrive before they wait, the leader's after. -/
namespace Lachesis.Gemm.Accum
open Front Project Flow Reader Iterations Relay Prologue

/-- The line at which a lane of a leading or following CTA arrives. -/
def payAt (r : Nat) : Nat := if r%2 = 0 then 1078 else 1065

section
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

def decisions (_ : Nat) (l : Flow.Line) : List (Src Nat) :=
  match l with
  | (some (d,_),.bra _) => [.reg d]
  | _ => []

noncomputable def teardown : Slice.Fragment := by_elab Slice.extract text 1025 1081 [] decisions limits
theorem teardown_ok : teardown.check limits program.body ∧ teardown.first = 1025 ∧ teardown.last = 1081 ∧
    teardown.supplied = [] ∧ intact 1025 1081 [] program.body :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
theorem teardown_in (r t x : Nat) : teardown.regs teardown.first (args r t false 24 x 24 x) = [(24,some x)] := by
  by_reduction
theorem skipped (r t : Nat) : teardown.avoids program.body (args r t false 24 0 24 0) 1062 1066 ∧
    teardown.avoids program.body (args r t false 24 1 24 1) 1075 1079 := ⟨by by_reduction,by by_reduction⟩
private theorem entrance : Interval.check ⟨1026,1081,[]⟩ program.body ∧ Interval.check ⟨0,1080,[]⟩ program.body :=
  ⟨by by_reduction,by by_reduction⟩
theorem single : ∀ p ∈ [1065,1071,1078], Interval.check ⟨0,p,[]⟩ program.body ∧ unmasked program.body p := by
  intro p mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> exact ⟨by by_reduction,by by_reduction⟩
private theorem zeros : program.body[1069]? = some (none,.alu .mov 897 [.imm 0]) ∧
    program.body[1070]? = some (none,.alu .mov 898 [.imm 10000000]) ∧
    Interval.check ⟨1070,1071,[897]⟩ program.body ∧ Interval.check ⟨1071,1071,[898]⟩ program.body :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
theorem ends : program.body[1071]? = some (none,.waitLoop .acquire .cluster 899 (.disp 896 32 0) .parity (.reg 897)
      [] 899 false (some (.reg 898))) ∧
    program.body[1065]? = some (none,.arrive (.strong (.relaxed,.release) .cluster) .cluster 893 (.disp 892 32 0)
      (.imm 1) (.imm 0)) ∧
    program.body[1078]? = some (none,.arrive (.strong (.relaxed,.relaxed) .cluster) .cluster 903 (.disp 902 32 0)
      (.imm 1) (.imm 0)) := ⟨by by_reduction,by by_reduction,by by_reduction⟩
end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {t : Thread ℓ} {j k p : Nat} {r : StepOut Loc}
local notation "X" => v.run t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- A thread is at each of these lines at most once. -/
theorem lone (mem : p ∈ [1065,1071,1078]) (hj : j ≤ (runs t).length) (hk : k ≤ (runs t).length)
    (pj : ((X).st j).pc = p) (pk : ((X).st k).pc = p) : j = k := by
  obtain ⟨head,plain⟩ := single p mem
  have go {j k : Nat} (hk : k ≤ (runs t).length) (pj : ((X).st j).pc = p) (pk : ((X).st k).pc = p) : k ≤ j := by
    by_contra! lt
    obtain ⟨g,o,site,_⟩ := ((X).step (List.getElem?_eq_getElem (show j < (runs t).length by omega))).frame
    have next : p < ((X).st (j+1)).pc := by
      have line := (X).step (List.getElem?_eq_getElem (show j < (runs t).length by omega))
      have ok : edges (fun q => decide (p < q)) program.body.length p g o := by
        change program.body[_]? = _ at site
        rw [pj] at site
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl|rfl
        · cases site.symm.trans ends.2.1; rfl
        · cases site.symm.trans ends.1; rfl
        cases site.symm.trans ends.2.2; rfl
      exact of_decide_eq_true (line.edge site (test := fun q => decide (p < q)) (by rw [pj]; exact ok))
    have := (X).past_head head next (show j+1 ≤ k from lt) hk
    omega
  exact le_antisymm (go hj pk pj) (go hk pj pk)

/-- Which of the two arrivals a lane makes is its CTA's place in the pair. -/
theorem pay_line (live : k ≤ (runs t).length) (pc : ((X).st k).pc = 1065 ∨ ((X).st k).pc = 1078) :
    ((X).st k).pc = payAt R := by
  obtain ⟨j,lt,at_,_⟩ := Interval.source (X) entrance.1 (by rw [v.start]; rfl) live (by omega) (by omega)
  have le : j ≤ (runs t).length := by omega
  have side := Mma.side v (t := t) (k := j) le (by omega) (by omega)
  obtain ⟨ok,first,last,none,gap⟩ := teardown_ok
  have two : R%2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨e,im⟩ := v.slice t (j := j) (fixed h false (d := 24) (d' := 24) (x := R%2) (y := R%2) (by omega) (by omega)) ok
    (by rwa [first,last]) (by rw [first]; exact fun _ => ⟨at_,side,trivial⟩) (teardown_in _ _ _)
    (by simp [Slice.Fragment.Supplied,none])
  have hi : k ≤ e := by
    by_contra! far
    have atE := im.walk.endAt (far.le.trans live)
    have := (X).past_head entrance.2 (k := e) (by omega) far.le live; omega
  unfold payAt
  split <;> rename_i even
  · rw [even] at im
    have := im.outside (v.start t) (skipped _ _).1 lt.le hi live; omega
  rw [show R%2 = 1 by omega] at im
  have := im.outside (v.start t) (skipped _ _).2 lt.le hi live; omega

theorem close_poll (live : k ≤ (runs t).length) (pc : ((X).st k).pc = 1071) :
    Polls (runs t) k .acquire .cluster (bytes t.1 336 8) (1%2 == 0) := by
  have site := ends.1
  rw [← pc] at site
  obtain ⟨ns,vals,good⟩ := Traffic.placed h (u := t.1) (t := t.2) (X) (v.start t) live site (by simp [Traffic.inspect])
  have bar := h.barrier (u := t.1) (t := t.2) layout .here (off := 336) (by decide) (by decide)
  have one := (X).calculate (xs := [0]) (v.start t) rfl live zeros.2.2.1 zeros.1 (by omega) (by omega) (fun _ _ _ => rfl)
  have two := (X).calculate (xs := [10000000]) (v.start t) rfl live zeros.2.2.2 zeros.2.1 (by omega) (by omega)
    (fun _ _ _ => rfl)
  obtain ⟨x,ha,rfl⟩ := Warp.mapM_one vals
  rw [pc] at good
  obtain rfl : x = base R 336 := beq_iff_eq.mp good
  refine polls (Trace.atWait (v.start t) live site (y := 10000000) (n := 0) ?_ ⟨_,bar⟩).2 bar rfl
  simp only [List.mapM_cons,List.mapM_nil,show ((X).st k).val Eₜ (.disp 896 32 0) = some _ from ha,show ((X).st k).val Eₜ (.reg 897) = some 0 from one,
    show ((X).st k).val Eₜ (.reg 898) = some 10000000 from two,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

theorem close_row (live : k ≤ (runs t).length) (pc : ((X).st k).pc = 1065 ∨ ((X).st k).pc = 1078)
    (row : (runs t)[k]? = some r) : ∃ o z, r = ⟨[[.acc ⟨bytes (ℓ.clusters.cta t.1 (R ^^^ 1)) 336 8,
      .rmw (.strong (.relaxed,o) .cluster) (.mb 1 0) (some .ret) z⟩]],[]⟩ := by
  have low := h.rank_lt t.1
  have peer : R ^^^ 1 < 4 := by
    generalize R = q at low ⊢
    interval_cases q <;> decide
  have bar := h.barrier (u := t.1) (t := t.2) layout (.there (R ^^^ 1) peer) (off := 336) (by decide) (by decide)
  have go {o : Wr} {d a : Nat} (site : program.body[((X).st k).pc]? = some (none,.arrive (.strong (.relaxed,o) .cluster)
      .cluster d (.disp a 32 0) (.imm 1) (.imm 0))) :
      ∃ z, r = ⟨[[.acc ⟨bytes (ℓ.clusters.cta t.1 (R ^^^ 1)) 336 8,
        .rmw (.strong (.relaxed,o) .cluster) (.mb 1 0) (some .ret) z⟩]],[]⟩ := by
    obtain ⟨ns,vals,good⟩ := Traffic.placed h (u := t.1) (t := t.2) (X) (v.start t) live site (by simp [Traffic.inspect])
    have at_ : ns = [base (R ^^^ 1) 336,1,0] := by
      obtain ⟨x,y,z,_,_,_,rfl⟩ := Warp.mapM_three vals
      rcases pc with pc|pc <;> rw [pc] at good <;>
        simpa [Traffic.profile,Traffic.postAt,Traffic.credit,and_assoc,and_comm,and_left_comm] using good
    exact (Trace.atArrival (v.start t) live site (at_ ▸ vals) ⟨⟨_,bar⟩,⟨1,by decide⟩,rfl⟩).2.arrive row bar
      (by decide) (by decide)
  rcases pc with pc|pc
  · exact ⟨_,go (by rw [pc]; exact ends.2.1)⟩
  exact ⟨_,go (by rw [pc]; exact ends.2.2)⟩

end Lachesis.Gemm.Accum

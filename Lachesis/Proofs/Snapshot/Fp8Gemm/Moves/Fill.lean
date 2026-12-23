import Proofs.Snapshot.Fp8Gemm.Moves.Ring

/-! # Every fill of a visit goes through

The loaders wait for the returns of earlier fills and the leading MMA warps for the deliveries of this fill and earlier
ones. So from a visit's start both sides pass its fills in turn. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Scheduler Reader Traffic Prologue Iterations Inputs

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c} {C : Stall (ℓ.prog program)}
  {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u) {win : Nat → Nat → Fin 32}
  {r : Fin 4} {p : Fin 2} {l : Fin 32} {n m i j k : Nat}
local notation "T" => place h u
local notation "S(" y "," k ")" => Trace.st (View.run v (place h u y)) k
local notation "K" => Iterations.count ℓ

/-- Lane `l` of the MMA warp that leads pair `p`. -/
def leader (p : Fin 2) (l : Fin 32) : Actor := ((lead p,0),l)

include f in
theorem alive (x : Actor) : v.entry (T x) ≤ (C.runs (T x)).length := (f.entered x).trans (f.cursor x).bound

theorem leader_role (p : Fin 2) (l : Fin 32) : View.assigned (T (leader p l)) .mma :=
  (place_job h u _).trans (lead_task p)

section
variable (team : Workers v u win)
include team

theorem load_worker (r : Fin 4) (l : Fin 32) : Load.Worker v win (T (loader r l)) :=
  team.load _ (local_to h u _) (loader_role r l)

theorem lead_worker (p : Fin 2) (l : Fin 32) : Mma.Worker v win (T (leader p l)) :=
  team.multiply _ (local_to h u _) (leader_role p l) (by rw [place_rank]; simp [leader,lead])
end

/-- Where fill `m` of visit `i` starts, on a loader lane and on a leading MMA lane. -/
noncomputable def loads (f : Halt v u) (team : Workers v u win) (r : Fin 4) (i m : Nat) (l : Fin 32) : Nat :=
  Load.opens (load_worker team r l) (alive f _) i m
noncomputable def uses (f : Halt v u) (team : Workers v u win) (p : Fin 2) (i m : Nat) (l : Fin 32) : Nat :=
  Mma.opens (lead_worker team p l) (alive f _) i m

variable {f} {team : Workers v u win}

set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem fill_sites : onlyAt 439 543 [444,500] program.body ∧ onlyAt 895 1003 [900] program.body :=
  ⟨by by_reduction,by by_reduction⟩

theorem same_slot (s : Fin 8) (m : Nat) : Inputs.slot (Inputs.turn s m) = s := Fin.ext (by simp [Inputs.slot])

theorem load_step (bound : ∀ l, i ≤ (v.book (T (loader r l))).last) (lt : m < K)
    (here : Level f r 2 (loads f team r i m))
    (used : ∀ n < i*K+m, ∀ p l, Mma.Passed f win (leader p l) n) : Level f r 2 (loads f team r i (m+1)) := by
  refine here.advance (word := Load.letter ℓ m) (fun l => ?_) (fun l lo up => ?_)
  · obtain ⟨_,_,all⟩ := Load.fills (load_worker team r l) (alive f _)
    exact ((all i (bound l)).1.row m lt).2.2.2.2
  change _ ≤ f.stop (loader r l) at lo
  change f.stop (loader r l) < _ at up
  have w := load_worker team r l
  obtain ⟨_,_,all⟩ := Load.fills w (alive f _)
  have cut := (f.cursor (loader r l)).bound
  have region := (all i (bound l)).1.within m lt _ lo up cut
  obtain ⟨wait,join|at_⟩ := held f fill_sites.1 region.1 region.2.1
  · exact join
  have hit := Load.at_wait w (alive f _) (bound l) lt lo up cut (by simpa using at_)
  obtain ⟨m',less,miss⟩ := empty_owed f team (r := r) w (local_to h u _) (place_rank h u _) hit wait (by
    intro y w' j cta at' live
    obtain ⟨l',rfl⟩ := mates (h := h) (u := u) (r := r) (w := 2) (l := l) (t := y) cta (by
      rw [w'.role.loader_warp]; exact (loader_role r l).loader_warp.symm)
    have one := Load.waits f w (alive f _) lt hit (fun i hi => by rw [f.actual]; exact (f.cursor _).clean hi)
    have two := Load.sends f w' (alive f _) lt at' live
    have three := here.same l l'
    exact (one.trans three).trans_lt two)
  refine (empty_paid f team (n := Inputs.turn (Inputs.slot (i*K+m)) m') (fun p l => used _ ?_ p l) r ?_).elim
  · unfold Inputs.turn; simp only [Inputs.slot]; omega
  rwa [same_slot,lap]

theorem use_step (bound : ∀ l, i ≤ (v.book (T (leader p l))).last) (lt : m < K)
    (here : Level f (lead p) 0 (uses f team p i m))
    (sent : ∀ n ≤ i*K+m, ∀ r l, Load.Passed f win (loader r l) n) : Level f (lead p) 0 (uses f team p i (m+1)) := by
  refine here.advance (word := Iterations.Mma.ballotPCs) (fun l => ?_) (fun l lo up => ?_)
  · exact ((Mma.fills (lead_worker team p l) (alive f _) (bound l)).1.row m lt).2.2.2.2
  change _ ≤ f.stop (leader p l) at lo
  change f.stop (leader p l) < _ at up
  have w := lead_worker team p l
  obtain ⟨y,glue⟩ := Mma.fills w (alive f _) (bound l)
  have cut := (f.cursor (leader p l)).bound
  have region := y.within m lt _ lo up cut
  obtain ⟨wait,join|at_⟩ := held f fill_sites.2 region.1 region.2.1
  · exact join
  have pc : S(leader p l,f.stop (leader p l)).pc = 900 := by simpa using at_
  have hit := glue m lt _ lo up cut (by rw [pc]) (by rw [pc]; unfold Iterations.Mma.marked; omega)
  rw [pc] at hit
  obtain ⟨m',less,miss⟩ := full_owed f team (p := p) w (local_to h u _) (place_rank h u _) hit wait (by
    intro y w' j cta at' live
    obtain ⟨l',rfl⟩ := mates (h := h) (u := u) (r := lead p) (w := 0) (l := l) (t := y) cta (by
      rw [w'.role.mma_warp]; exact (leader_role p l).mma_warp.symm)
    have one := Mma.waits f w (alive f _) lt hit (fun i hi => by rw [f.actual]; exact (f.cursor _).clean hi)
    have two := Mma.commits f w' (alive f _) lt at' live
    have three := here.same l l'
    exact (one.trans three).trans_lt two)
  refine (full_paid f team (n := Inputs.turn (Inputs.slot (i*K+m)) m') (fun r l => sent _ ?_ r l) p ?_).elim
  · unfold Inputs.turn; simp only [Inputs.slot]; omega
  rwa [same_slot,lap]

/-- **Both sides pass all fills of a visit they have started.** -/
theorem fills_pass (atL : ∀ r l, i ≤ (v.book (T (loader r l))).last) (atM : ∀ p l, i ≤ (v.book (T (leader p l))).last)
    (loaders : ∀ r, Level f r 2 (loads f team r i 0)) (leaders : ∀ p, Level f (lead p) 0 (uses f team p i 0))
    (sent : ∀ n < i*K, ∀ r l, Load.Passed f win (loader r l) n)
    (used : ∀ n < i*K, ∀ p l, Mma.Passed f win (leader p l) n) (le : m ≤ K) :
    (∀ r, Level f r 2 (loads f team r i m)) ∧ (∀ p, Level f (lead p) 0 (uses f team p i m)) ∧
      (∀ n < i*K+m, ∀ r l, Load.Passed f win (loader r l) n) ∧ ∀ n < i*K+m, ∀ p l, Mma.Passed f win (leader p l) n := by
  induction m with
  | zero => exact ⟨loaders,leaders,sent,used⟩
  | succ m ih =>
    obtain ⟨one,two,three,four⟩ := ih (by omega)
    have lt : m < K := le
    have next := fun r => load_step (atL r) lt (one r) four
    have sent' : ∀ n < i*K+(m+1), ∀ r l, Load.Passed f win (loader r l) n := by
      intro n hn r l
      rcases (show n < i*K+m ∨ n = i*K+m by omega) with less|rfl
      · exact three n less r l
      exact Load.passed f (alive f _) (atL r l) lt fun _ => (next r).reached l
    have next' := fun p => use_step (atM p) lt (two p) (fun n hn => sent' n (by omega))
    refine ⟨next,next',sent',fun n hn p l => ?_⟩
    rcases (show n < i*K+m ∨ n = i*K+m by omega) with less|rfl
    · exact four n less p l
    exact Mma.passed f (alive f _) (atM p l) lt fun _ => (next' p).reached l

end Lachesis.Gemm.Moves

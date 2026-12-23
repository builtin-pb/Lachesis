import Proofs.Snapshot.Fp8Gemm.Moves.Visit

/-! # Every warp reaches its first visit

The loaders walk straight to their loop. The MMA warps allocate and arrive at barrier 6. The output warps wait there for
them and for each other. What the allocation waits for is taken here as a hypothesis, proved in `Moves/Grant.lean`. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Scheduler Reader Iterations Inputs CLC

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c} {C : Stall (ℓ.prog program)}
  {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u)
  {r : Fin 4} {x : Actor} {l : Fin 32} {i k n : Nat} {s : Bool} {d : Client}
local notation "T" => place h u
local notation "S(" y "," k ")" => Trace.st (View.run v (place h u y)) k

/-- A lane of an MMA warp stopped at line `p` waits for its warp. -/
def Meets (f : Halt v u) (p : Nat) : Prop := ∀ r l, S(mma r l,f.stop (mma r l)).pc = p →
  C.Waiting (T (mma r l)) (f.stop (mma r l)) → C.Joining (T (mma r l)) (f.stop (mma r l))

section
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
theorem first_sites : onlyAt 373 410 [] program.body ∧ onlyAt 810 853 [813,817] program.body ∧
    onlyAt 1084 1130 [1086] program.body ∧ intact 810 817 [] program.body :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
end

include f

theorem opened (role : View.assigned (T x) d) : (v.run (T x)).Passage (v.entry (T x)) (v.head (T x) 0)
    (Reader.sites d).first (Reader.sites d).header ∧ S(x,v.entry (T x)).pc = (Reader.sites d).first := by
  obtain ⟨_,s,_⟩ := v.turns (T x) role (alive f x)
  exact ⟨s.setup,s.entry⟩

/-- No thread uses a named barrier before its role's work. -/
theorem unused (x : Actor) (s : Bool) : Named.turn C.runs (T x).1 (Crews.name s) (T x) (v.entry (T x)) = 0 := by
  have none : ∀ i ≤ v.entry (T x), Named.turn C.runs (T x).1 (Crews.name s) (T x) i = 0 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      classical
      rw [Named.turn,tally]
      have no : ¬Named.Hit C.runs (T x).1 (Crews.name s) (T x) i := by
        intro hit
        obtain ⟨out,row,touch⟩ := id hit
        have on := (hit_iff f (s := s) (hi.trans (f.entered x))).mp hit
        have site := (Bool.and_eq_true_iff.mp on).1
        simp only [Crews.table,List.map_cons,List.map_nil,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at site
        obtain ⟨_,g⟩ := (v.log (T x)).chose
        have := (g.range (by omega) (by omega) row (by rintro rfl; cases touch <;> contradiction)).1
        omega
      have := ih (by omega)
      rw [Named.turn] at this
      simp [this,no]
  exact none _ le_rfl

theorem load_begin (r : Fin 4) : Level f r 2 fun l => v.head (T (loader r l)) 0 := by
  refine (level_entry f (r := r) (w := 2) (loader_role r)).advance (word := []) (fun l => ?_) (fun l lo up => ?_)
  · obtain ⟨path,at_⟩ := opened f (loader_role r l)
    exact Trace.Score.of_passage path (fun _ => at_) (by by_reduction)
  obtain ⟨path,_⟩ := opened f (loader_role r l)
  have region := path.inside lo up (f.cursor (loader r l)).bound
  obtain ⟨_,join|site⟩ := held f (x := loader r l) first_sites.1 region.1 region.2
  · exact join
  cases site

theorem mma_begin (grants : Meets f 813) (r : Fin 4) : Level f r 0 fun l => v.head (T (mma r l)) 0 := by
  refine (level_entry f (r := r) (w := 0) (mma_role r)).advance (word := Iterations.Mma.opening) (fun l => ?_) (fun l lo up => ?_)
  · obtain ⟨path,at_⟩ := opened f (mma_role r l)
    exact Trace.Score.of_passage path (fun _ => at_) Iterations.Mma.startUp
  obtain ⟨path,_⟩ := opened f (mma_role r l)
  have region := path.inside lo up (f.cursor (mma r l)).bound
  obtain ⟨wait,join|site⟩ := held f (x := mma r l) first_sites.2.1 region.1 region.2
  · exact join
  rcases (show _ = 813 ∨ _ = 817 by simpa using site) with pc|pc
  · exact grants r l pc wait
  rcases bar_wait f (s := true) wait (by rw [pc]; decide) with join|⟨_,waits,_⟩
  · exact join
  exact (((Crews.waiting v).mp waits).2 pc).elim

/-- An MMA lane past its opening has arrived at barrier 6. -/
theorem mma_arrived (reach : v.head (T (mma r l)) 0 ≤ f.stop (mma r l)) :
    0 < Named.turn C.runs (T (mma r l)).1 (Crews.name true) (T (mma r l)) (f.stop (mma r l)) := by
  obtain ⟨path,at_⟩ := opened f (mma_role r l)
  obtain ⟨m,go,_⟩ := (v.run (T (mma r l))).cross (i := v.entry (T (mma r l))) first_sites.2.2.2 (fun _ => by rw [at_]; decide)
  have bound := (f.cursor (mma r l)).bound
  have lt : m < v.head (T (mma r l)) 0 := by
    have top : S(mma r l,v.head (T (mma r l)) 0).pc = 853 := path.endAt (by omega)
    rcases lt_trichotomy m (v.head (T (mma r l)) 0) with lt|e|gt
    · exact lt
    · have := go.endAt (by omega); rw [e] at this; omega
    have := (go.inside path.le gt (by omega)).2; omega
  have hit := (hit_iff f (x := mma r l) (s := true) (lt.trans_le reach)).mpr (by rw [go.endAt (by omega)]; decide)
  exact (Nat.zero_le _).trans_lt (Named.turn_lt hit (lt.trans_le reach))

theorem output_begin (mmas : ∀ r, Level f r 0 fun l => v.head (T (mma r l)) 0) (r : Fin 4) :
    Together f r false fun x => v.head (T x) 0 := by
  have start (s) : Together f r s fun x => v.entry (T x) :=
    ⟨fun w => level_entry f fun l => crew_role (w,l),fun y y' => (unused f _ s).trans (unused f _ s).symm⟩
  have path (y : Fin 4 × Fin 32) : (v.run (T (crew r y))).Score (v.entry (T (crew r y))) (v.head (T (crew r y)) 0) [1086] := by
    obtain ⟨path,at_⟩ := opened f (crew_role (h := h) (u := u) (r := r) y)
    exact Trace.Score.of_passage path (fun _ => at_) Defined.Output.started
  have next := (start true).advance (q := fun x => v.head (T x) 0) path (fun y lo up => ?_) (fun y n p' letter on t mem low k le => ?_)
  · refine ⟨next.level,fun y y' => ?_⟩
    have reach (y : Fin 4 × Fin 32) : v.head (T (crew r y)) 0 ≤ f.stop (crew r y) := (next.level y.1).reached y.2
    have zero (n) : ([1086].take n).countP (bars false) = 0 := by
      have := countP_take (word := [1086]) (on := bars false) (show n ≤ max n 1 from le_max_left _ _)
      rw [List.take_of_length_le (show ([1086] : List Nat).length ≤ max n 1 from le_max_right _ _)] at this
      exact Nat.le_zero.mp (this.trans_eq (by decide))
    have none (y : Fin 4 × Fin 32) := uses_at (f := f) (s := false) (p := fun x => v.entry (T x)) (q := fun x => v.head (T x) 0) y
      (path y) (path y).le le_rfl (reach y)
    rw [none y,none y',zero,zero,unused f,unused f]
  · obtain ⟨p,_⟩ := opened f (crew_role (h := h) (u := u) (r := r) y)
    have region := p.inside lo up (f.cursor (crew r y)).bound
    obtain ⟨wait,join|site⟩ := held f (x := crew r y) first_sites.2.2.1 region.1 region.2
    · exact .inl join
    exact .inr ⟨wait,by rw [List.mem_singleton.mp site]; decide⟩
  have small := (List.getElem?_eq_some_iff.mp letter).1
  obtain rfl : n = 0 := by simpa using small
  rw [unused f] at le
  obtain rfl : k = 0 := by simpa using le
  obtain ⟨cta,uses⟩ := Crews.mem_seats.mp mem
  have warp : t.2.val/32 = 0 := by
    simp only [Crews.uses,Bool.or_eq_true,decide_eq_true_eq,Bool.true_and,beq_iff_eq] at uses
    omega
  obtain ⟨l,rfl⟩ := mates (h := h) (u := u) (r := r) (w := 0) (l := 0) (t := t) cta (by rw [warp,place_warp]; rfl)
  exact arrivals (f := f) (x := mma r l) (mma_arrived f ((mmas r).reached l))

theorem begin_passes (grants : Meets f 813) : Start f 0 :=
  ⟨load_begin f,mma_begin f grants,output_begin f (mma_begin f grants),fun _ lt => (Nat.not_lt_zero _ lt).elim⟩

end Lachesis.Gemm.Moves

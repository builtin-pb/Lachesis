import Proofs.Snapshot.Fp4Gemm.NeverUndefined
import Proofs.Snapshot.Fp4Gemm.Moves
import Proofs.Snapshot.Fp4Gemm.LedgerWindows
import Proofs.Snapshot.Fp4Gemm.Launches
import Proofs.Snapshot.Fp4Gemm.Decode.Source
import Proofs.Snapshot.Shared.Project.Constants
import Proofs.Kit.Coherent

/-! # What the claim is made of

The claim follows from three obligations on the executions of every launch the host makes (`Sound`). The rest is settled here:
the text decodes and the contract has launches (`decoded`, `inhabited`); a safe launch has a complete run
(`fit`, `realizable_of_safe`); no run is longer than its thread's tape (`bounded`); and the kernel has neither a
non-coherent load nor a request to cancel a launch.

`full_tale` is where every obligation on an execution starts: in it every record is its slot's. -/
namespace Lachesis.Fp4
open Front Static Project Warp Exist.PlacedMaps

variable {ℓ : KLaunch}

section
variable {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- **Every admitted execution of runs has a view that holds all of its events, and there every record is its slot's.** -/
theorem full_tale (h : Host ℓ) (hr : (ℓ.prog program).Runs runs) (hx : (ℓ.prog program).Executes runs G)
    (ad : G.Admitted) : ∃ (v : View ℓ runs G) (wins : Thread ℓ → Bool), Total (ℓ.prog program) runs v.name ∧
      Tale v (fun t => (runs t).length) wins := by
  obtain ⟨each,met,_⟩ := hr
  have trace (t : Thread ℓ) : Prog.Later ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (runs t) ∧
      ∃ x : Trace ((ℓ.prog program).env t) (runs t), x.st 0 = ((ℓ.prog program).env t).start := by
    obtain ⟨s,run⟩ := each t
    exact ⟨⟨s,Project.Defined.issuedRun run⟩,(trace_of_run (Project.Defined.issuedRun run)).imp fun _ p => p.1⟩
  choose later w start using trace
  obtain ⟨v,all,_,wins,won,pk⟩ := View.of h hx ad met later w start
  have R := Reach.full v h hx all
  exact ⟨v,wins,all,R.tale reckoned h won pk (handle_zero R (Kept.full all) reckoned h won (steps_all reckoned h) (fetches_all v reckoned h))⟩

/-- The steps of all the threads' tapes. -/
noncomputable def budget (ℓ : KLaunch) : Nat := ∑ t : Thread ℓ, ((tape t true).length + (tape t false).length)

/-- **No run is longer than its thread's tape.** -/
theorem bounded (h : Host ℓ) (hr : (ℓ.prog program).Runs runs) (hx : (ℓ.prog program).Executes runs G)
    (ad : G.Admitted) (t : Thread ℓ) : (runs t).length ≤ budget ℓ := by
  obtain ⟨_,wins,_,T⟩ := full_tale h hr hx ad
  refine (T.inside (t := t)).trans (le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)))
  cases wins t
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_right _ _

set_option maxRecDepth 100000 in
theorem simple_lines : program.body.all (fun l => !(l.2 matches .ldNc ..) && !(l.2 matches .tryCancel ..)) = true := by by_reduction

theorem no_line {g : Guard Nat} {i : Instr Nat} (mem : (g,i) ∈ program.body) : (∀ k ds a, i ≠ .ldNc k ds a) ∧ ∀ a mb all, i ≠ .tryCancel a mb all := by
  have := List.all_eq_true.mp simple_lines _ mem
  constructor <;> (rintro _ _ _ rfl; simp at this)

/-- No load is non-coherent. -/
theorem no_nc (hr : (ℓ.prog program).Runs runs) (hx : (ℓ.prog program).Executes runs G) {e : E} : ¬G.IsNc e :=
  hx.coherent hr (fun _ _ _ _ _ mem => (no_line mem).1 _ _ _ rfl) e

/-- No thread asks to cancel a launch. -/
theorem no_retry (hr : (ℓ.prog program).Runs runs) (hx : (ℓ.prog program).Executes runs G) : ¬G.RetryCancel :=
  hx.noRetryCancel (fun _ _ _ _ _ mem => (no_line mem).2 _ _ _ rfl) hr.1
end

/-! ## A safe launch runs -/

noncomputable def constants : List (Nat × Nat) := by_elab Project.fixed text

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem operands_fixed : mapsAt constants [4398047297536,4398047821824,4398048346112,4398048870400,4398049394688] program := by by_reduction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem counts_fixed : program.body.all (fun p => match p.2 with
    | .bar _ x f => (lit (constants.lookup ·) x).isSome && (f matches .sync | .arrive)
    | _ => true) := by by_reduction

/-- The maps' elements are of one or two bytes. -/
theorem Host.elements (h : Host ℓ) : Realizable.Elements ℓ := by
  obtain ⟨perm,ha,hb,hc,hd,he⟩ := h.maps
  rintro ⟨n,m⟩ mem ax head
  have key := perm.mem_iff.mp (List.mem_map.mpr ⟨(n,m),mem,rfl⟩)
  have unique : ℓ.maps.Pairwise (fun p q => p.1 = q.1 → p = q) :=
    h.admits.2.2.2.2.2.2.2.1.imp fun h he => by omega
  have eq {z} (found : ℓ.maps.lookup n = some z) : m = z :=
    congrArg Prod.snd (unique.forall_of_forall_of_flip (fun _ _ _ => rfl)
      (unique.imp fun h e => (h e.symm).symm) mem (Realizable.Layout.lookup_mem found) rfl)
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at key
  rcases key with rfl | rfl | rfl | rfl | rfl
  · obtain rfl := eq ha; cases head; exact (by decide : 1 ≤ 16)
  · obtain rfl := eq hb; cases head; exact (by decide : 1 ≤ 16)
  · obtain rfl := eq hc; cases head; exact (by decide : 2 ≤ 16)
  · obtain rfl := eq hd; cases head; exact (by decide : 2 ≤ 16)
  · obtain rfl := eq he; cases head; exact (by decide : 2 ≤ 16)

theorem fit (h : Host ℓ) : Exist.Fit (ℓ.prog program) := by
  obtain ⟨fixed,syncs⟩ := barriers (ℓ := ℓ) operands_fixed counts_fixed
  refine Exist.fit_of_tiled decoded h.admits.tiles h.admits.even fixed syncs h.elements (of_mapsAt operands_fixed fun n mem => ?_)
  obtain ⟨a,b,c,d,e⟩ := h.maps'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> simp only [a,b,c,d,e] <;> rfl

/-! ## The obligations -/

/-- One location is free of races, and no access reads leftover contents from it. -/
structure Settled {I : Ids} [I.One] {E : Type} (G : Exec I E) (l : I.Loc) : Prop where
  race : ¬G.RaceAt l
  fed : ∀ {w r}, G.rf w l r → G.obj r = false → G.wv w ≠ .leftover

/-- The obligations on the runs, stopped anywhere, of one launch. -/
structure Sound (ℓ : KLaunch) : Prop where
  settled : ∀ {runs}, (ℓ.prog program).Runs runs → ∀ {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E},
    (ℓ.prog program).Executes runs G → G.Admitted → ∀ l, Settled G l
  valid : ∀ {runs}, (ℓ.prog program).Runs runs → ∀ {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E},
    (ℓ.prog program).Executes runs G → G.Admitted → ¬G.Invalid
  ends : ∀ {runs}, (ℓ.prog program).Runs runs → (ℓ.prog program).Complete runs →
    ∀ {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E},
    (ℓ.prog program).Executes runs G → G.Admitted → ¬G.OutsideLifetime ∧ ¬G.Leak

/-- **The claim, from the obligations of every launch the host makes.** -/
theorem claim (sound : ∀ {ℓ}, Host ℓ → Sound ℓ) : KernelClaim text Contract := by
  have safe {ℓ} (h : Host ℓ) : (ℓ.prog program).Safe := by
    have s := sound h
    have right {runs} (hr : (ℓ.prog program).Runs runs) {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
        (hx : (ℓ.prog program).Executes runs G) (ad : G.Admitted) : ¬G.Wrong := by
      rintro (⟨l,race⟩ | ⟨r,data,w,l,rf,left⟩ | bad | bad | ⟨r,w,nc,_⟩ | bad)
      · exact (s.settled hr hx ad l).race race
      · exact (s.settled hr hx ad l).fed rf data left
      · obtain ⟨v,wins,all,T⟩ := full_tale h hr hx ad
        exact windows T all bad
      · exact s.valid hr hx ad bad
      · exact no_nc hr hx nc
      · exact no_retry hr hx bad
    exact ⟨defined h,⟨budget ℓ,fun runs hr E G hx ad => ⟨bounded h hr hx ad,right hr hx ad,
      fun done bad => bad.elim (right hr hx ad) fun last =>
        last.elim (s.ends hr done hx ad).1 (s.ends hr done hx ad).2⟩⟩,moves h⟩
  exact ⟨program,decoded,rfl,inhabited,fun ℓ hc => ⟨safe (.of hc),Exist.realizable_of_safe (fit (.of hc)) (safe (.of hc))⟩⟩

end Lachesis.Fp4

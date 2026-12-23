import Proofs.Snapshot.Fp8Gemm.Accum.Code
import Proofs.Snapshot.Fp8Gemm.Output.Code
import Proofs.Snapshot.Shared.Project.Observe
import Proofs.Snapshot.Shared.Project.Report

/-! # The epilogue's wait for a full accumulator and its give-back, visit by visit -/
namespace Lachesis.Gemm.Accum
open Front Project Flow Reader Iterations Relay

section
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
theorem begins : Relay.check program.body 1130 [941,948] [1120,1127] 1084 [] =
    some [(941,some (.lit 0)),(948,some (.lit 0))] := by by_reduction
theorem header_plain : unmasked program.body 1130 := by by_reduction
theorem first_plain : unmasked program.body 1084 := by by_reduction
theorem held : intact 1130 1395 [941,948] program.body ∧ intact 1395 1401 [] program.body ∧
    intact 1395 1740 [] program.body := ⟨by by_reduction,by by_reduction,by by_reduction⟩
end

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {t : Thread ℓ} {i k : Nat} {r : StepOut Loc}
local notation "X" => v.run t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

/-- Row `k`, if issued, is a wait at `ls` for a phase of parity `p`: a first attempt and the answered query. -/
def Polls (rows : List (StepOut Loc)) (k : Nat) (o : Rd) (sc : Scope) (ls : List Loc) (p : Bool) : Prop :=
  ∀ ⦃r⦄, rows[k]? = some r → ∃ z y, r = ⟨[[.acc ⟨ls,.read (.strong .relaxed sc) (.test (.parity p)) z⟩],
    [.acc ⟨ls,.read (.strong o sc) (.wait (.parity p)) y⟩]],[]⟩

theorem Polls.query {rows : List (StepOut Loc)} {o : Rd} {sc : Scope} {ls : List Loc} {p : Bool}
    (x : Polls rows k o sc ls p) : Query rows k ls p := fun _ row =>
  let ⟨z,y,eq⟩ := x row; ⟨sc,o,z,y,eq⟩

theorem polls {e : Env Nat Loc} {rows : List (StepOut Loc)} {x : Trace e rows} {o : Rd} {sc : Scope} {ls : List Loc}
    {off n : Nat} {p : Bool} (said : x.Says k (.wait o sc off n)) (at_ : e.mbar (.sp .shared) off = some ls)
    (odd : Phase.parity.odd n = p) : Polls rows k o sc ls p := fun _ row => odd ▸ said.wait row at_

theorem slot_lt (i : Nat) : slot i < 4 := Nat.mod_lt _ (by decide)

theorem fixed (h : Host ℓ program a b c) (pick : Bool) {d x d' y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    Slice.Fixed Eₜ limits (args R t.2 pick d x d' y) :=
  bounded (t := t) h pick fun e => by split <;> [exact hx; split <;> [exact hy; decide]]

theorem bit_lt (f : Bool) (i : Nat) : bit f i < 2^64 := by
  unfold bit Rotation.lap Rotation.bit
  split <;> omega

variable (role : View.assigned t .output)
include role

theorem state (hi : i ≤ (v.book t).last) :
    (X).reach (v.head t i) 1130 [(941,some (slot i)),(948,some (bit true i))] := by
  refine cyclic v (p := 1852) (vs := fun i => [(941,some (slot i)),(948,some (bit true i))]) role ?_ ?_
    (fun _ => Output.final) hi
  · exact prepare v (vs := fun i => [(941,some (slot i)),(948,some (bit true i))]) role (init := [])
      (fun e => by
        obtain ⟨j,path,out⟩ := Relay.valuesAt (X) (v.start t) begins header_plain (ρ := fun _ => 0) rfl
          (i := v.entry t) (fun le => ⟨(e le).1,(X).clear (v.start t) (e le).1 le first_plain,trivial⟩)
        exact ⟨j,path,fun le => ⟨(out le).1,(out le).2.2⟩⟩) (fun _ _ _ _ => trivial)
  intro m _ enter
  refine Relay.Calculation.move (X) (v.start t) Output.tick_ok enter ?_
  obtain ⟨idx,flip⟩ := Rotation.advance (d := 4) (by decide) (by decide) false m
  rw [Output.tick_formula]
  unfold slot bit
  rw [← idx,Bool.not_true,← flip]
  rfl

theorem entered (hi : i ≤ (v.book t).last) : ∃ j e, (X).Passage (v.head t i) j 1130 1395 ∧
    (X).reach j 1395 [(948,some (bit true i)),(941,some (slot i))] ∧
    output.Image (X) j e (args R t.2 false 941 (slot i) 948 (bit true i)) := by
  obtain ⟨j,path,out⟩ := (state role hi).transfer held.1
  have enter : (X).reach j 1395 [(948,some (bit true i)),(941,some (slot i))] :=
    fun le => ⟨(out le).1,(out le).2.2.1,(out le).2.1,trivial⟩
  obtain ⟨ok,first,last,none,gap⟩ := output_ok
  obtain ⟨e,im⟩ := v.slice t (fixed h false ((slot_lt i).trans (by decide)) (bit_lt ..)) ok (by rwa [first,last])
    (by rwa [first]) (output_in t.2 i R) (by simp [Slice.Fragment.Supplied,none])
  exact ⟨j,e,path,enter,im⟩

theorem crosses_wait (hi : i ≤ (v.book t).last) : v.Crosses t .output 1401 i :=
  let ⟨_,_,path,enter,_⟩ := entered role hi; .on path enter held.2.1

/-- The wait at visit `i` asks its CTA's full word to have completed the lap of `i`. -/
theorem full_poll (x : v.At t 1401 i k) :
    Polls (runs t) k .acquire .cta (bytes t.1 (240+8*slot i) 8) ((i/4+1)%2 == 0) := by
  obtain ⟨j,e,path,_,im⟩ := entered role x.bound
  have vals := x.read (d := .output) once.2.2.1 role path im (by decide) (by rw [output_ok.2.2.1]; decide)
    (fixed h false ((slot_lt i).trans (by decide)) (bit_lt ..)) (output_wait t.2 i (h.rank_lt _))
  have site := sites.1
  rw [← x.pc] at site
  have bar := h.barrier (u := t.1) (t := t.2) layout .here (off := 240+8*slot i)
    (by have := slot_lt i; omega) (by omega)
  refine polls (Trace.atWait (v.start t) x.live site vals ⟨_,bar⟩).2 bar ?_
  refine Bool.eq_iff_iff.mpr ?_
  simp only [Phase.odd,bit,Rotation.lap,Rotation.bit,Bool.not_true,Bool.false_eq_true,ite_false,beq_iff_eq]
  omega

/-- The give-back at visit `i` arrives once at the leader's empty word. -/
theorem empty_row (x : v.At t 1740 i k) (row : (runs t)[k]? = some r) :
    ∃ z, r = ⟨[[.acc ⟨bytes (ℓ.clusters.cta t.1 (R/2*2)) (272+8*slot i) 8,
      .rmw (.strong (.relaxed,.relaxed) .cluster) (.mb 1 0) (some .ret) z⟩]],[]⟩ := by
  obtain ⟨j,e,path,_,im⟩ := entered role x.bound
  have vals := x.read (d := .output) once.2.2.2 role path im (by decide) (by rw [output_ok.2.2.1]; decide)
    (fixed h false ((slot_lt i).trans (by decide)) (bit_lt ..)) (output_pay t.2 i (h.rank_lt _))
  have site := sites.2.2.1
  rw [← x.pc] at site
  have low := h.rank_lt t.1
  have bar := h.barrier (u := t.1) (t := t.2) layout (.there (R/2*2) (by omega)) (off := 272+8*slot i)
    (by have := slot_lt i; omega) (by omega)
  exact (Trace.atArrival (v.start t) x.live site vals ⟨⟨_,bar⟩,⟨1,by decide⟩,rfl⟩).2.arrive row bar (by decide) (by decide)

end Lachesis.Gemm.Accum

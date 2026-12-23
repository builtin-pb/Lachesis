import Proofs.Snapshot.Fp8Gemm.Moves.Commit
import Proofs.Snapshot.Fp8Gemm.Moves.Bars
import Proofs.Snapshot.Fp8Gemm.Defined.Epilogue

/-! # An output visit goes through

Inside a visit the output warps of a CTA wait for the reply, for their accumulator and for each other. The first two
have been paid when the visit's replies are sent and its fills committed. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Scheduler Reader Iterations Inputs

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c}

section
variable {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {t : Thread ℓ} {d : Client} {i k : Nat}

/-- The wait for the reply, by its line and visit. -/
theorem at_reply (role : View.assigned t d) (at_ : v.Within t i k) (live : k ≤ (runs t).length)
    (pc : ((v.run t).st k).pc = (Reader.sites d).probe+5) : k = (v.book t).wake i := by
  have entry := (v.lower t i).trans (at_.lo.trans live)
  obtain ⟨site,s,eq⟩ := v.turns t role entry
  obtain ⟨m,hm,at_k⟩ := s.covers live (by omega) (by omega)
  rw [pc,Nat.add_sub_cancel_left] at at_k
  have span := s.span hm
  have : m = i := View.Within.unique v ⟨hm,by omega,by omega⟩ at_
  subst m
  rw [eq,at_k]
  rfl
end

variable {C : Stall (ℓ.prog program)} {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u) {win : Nat → Nat → Fin 32}
  {r : Fin 4} {x : Actor} {i j k n : Nat} (acc : Accum.Team v u win)
local notation "T" => place h u
local notation "S(" y "," k ")" => Trace.st (View.run v (place h u y)) k

theorem crew_writes (y : Fin 4 × Fin 32) : Writes (crew r y) := by simp [Writes,crew]
theorem crew_role (y : Fin 4 × Fin 32) : View.assigned (T (crew r y)) .output := writer_role (crew_writes y)
theorem crew_reads (y : Fin 4 × Fin 32) : crew r y ∈ readers :=
  reader_iff.mpr ((by decide : ∀ r : Fin 4, ∀ w : Fin 8, 4 ≤ w.val → job r w ≠ .idle) r _ (crew_writes y))

set_option maxRecDepth 64000 in
theorem flag_once : Interval.check ⟨0,20,[]⟩ program.body := by by_reduction

include f

/-- A stalled lane too has made the loads of its prologue. -/
theorem prologue_shown (x : Actor) : v.Shown (T x) 20 := by
  intro m at_ j ev part
  obtain ⟨out,row,part⟩ := Option.bind_eq_some_iff.mp part
  refine f.event ?_ row part
  by_contra! late
  obtain ⟨k,le,pc⟩ := f.published x
  rw [← f.actual] at pc
  have := (v.run (T x)).past_head flag_once (by omega) (le.trans late) (List.getElem?_eq_some_iff.mp row).1.le
  omega

theorem turnover (role : View.assigned (T x) .output) (hi : i ≤ (v.book (T x)).last) :
    (v.run (T x)).Score (v.head (T x) i) (v.head (T x) (i+1)) (Defined.Output.turnWord (Defined.Output.row ℓ)) :=
  Defined.Output.whole v (prologue_shown f x) role hi (alive f x)

omit f in
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem output_sites : onlyAt 1130 1853 (1136 :: 1401 :: (Crews.table.map (·.1)).filter (fun p => !Crews.six p)) program.body := by
  by_reduction

omit f in
/-- A record of a loop's visit lies between its header and its branch. -/
theorem _root_.Lachesis.Gemm.View.Within.lines {E : Type} {runs : Thread ℓ → List (StepOut Loc)}
    {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G} {t : Thread ℓ} {d : Client} (at_ : v.Within t i k)
    (role : View.assigned t d) (live : k ≤ (runs t).length)
    (closed : intact (Reader.sites d).header (Reader.sites d).branch [] program.body) :
    (Reader.sites d).header ≤ ((v.run t).st k).pc ∧ ((v.run t).st k).pc ≤ (Reader.sites d).branch := by
  obtain ⟨q,eq,atQ,_,before⟩ := v.boundary t role at_.bound ((v.lower t i).trans (at_.lo.trans live))
  have := at_.hi
  refine ⟨(intact.carry (x := v.run t) closed (fun le => (v.header t role at_.bound le).1.ge)
    (fun m l u ok => before m l (by omega) ok) at_.lo live).1,?_⟩
  rcases (show k = q ∨ k < q by omega) with rfl|lt
  · exact (atQ live).le
  exact (before k at_.lo lt live).le

omit f in
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem loops (d : Client) : intact (Reader.sites d).header (Reader.sites d).branch [] program.body := by
  cases d <;> by_reduction

include acc in
/-- **The output warps of a CTA leave a visit whose replies are sent and whose accumulators are filled.** -/
theorem output_step (bound : ∀ y, i ≤ (v.book (T (crew r y))).last)
    (here : Together f r false fun x => v.head (T x) i) (sent : ∀ j ≤ i, f.sent j)
    (ready : ∀ i' ≤ i, ∃ k e, Cells.Event v (T (Accum.committer u win (Inputs.group r))) 1013 i' k ∧
      v.name e = .unit (T (Accum.committer u win (Inputs.group r))) k (r.val%2) 0) :
    Together f r false fun x => v.head (T x) (i+1) := by
  refine here.advance (word := Defined.Output.turnWord (Defined.Output.row ℓ)) (fun y => turnover f (crew_role y) (bound y))
    (fun y lo up => ?_) (fun y _ _ _ _ t mem low => (own_barrier (t' := T (crew r y)) mem low).elim)
  have role := crew_role (h := h) (u := u) (r := r) y
  have cut := (f.cursor (crew r y)).bound
  have at_ : v.Within (T (crew r y)) i (f.stop (crew r y)) := ⟨bound y,lo,up⟩
  have lines : 1130 ≤ _ ∧ _ ≤ 1852 := at_.lines role cut (loops .output)
  obtain ⟨wait,join|site⟩ := held f output_sites lines.1 (Nat.lt_succ_of_le lines.2)
  · exact .inl join
  rcases (List.mem_cons.mp site).imp_right List.mem_cons.mp with pc|pc|on
  · have eq := at_reply (d := .output) role at_ cut pc
    rw [eq] at wait
    exact (f.no_reply_wait (crew_reads y) (bound y) sent wait).elim
  · obtain ⟨i',le,no⟩ := commit_owed acc (x := crew r y) (crew_writes y) ⟨at_,C.record wait,pc⟩ wait f.aligned
    obtain ⟨k,e,ev,pos⟩ := ready i' le
    exact (no k e ev pos).elim
  refine .inr ⟨wait,?_⟩
  obtain ⟨mem,kind⟩ := List.mem_filter.mp on
  exact Bool.and_eq_true_iff.mpr ⟨by simpa using mem,by simpa using kind⟩

end Lachesis.Gemm.Moves

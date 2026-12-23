import Proofs.Snapshot.Fp8Gemm.Moves.Accum

/-! # The commit at the end of a visit

After its fills a leading MMA warp elects once more, and the lane it picks commits the accumulator. The end of the visit
is a slice of the code whose one input is the outcome of that election. -/
namespace Lachesis.Gemm.Moves
open Front Project Flow Scheduler Reader Iterations Inputs Prologue

namespace Close
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

def votes : List Ballot := [⟨1006,846,847,843,1003⟩]

def inspect (_ : Nat) (l : Flow.Line) : List (Src Nat) :=
  match l with
  | (some (d,_),.bra _) => [.reg d]
  | _ => []

noncomputable def body : Slice.Fragment := by_elab
  Slice.extract text 1003 1024 [] inspect limits (Ballot.supply votes 2)

theorem checked : body.check limits program.body := by by_reduction
theorem lo : body.first = 1003 := by by_reduction
theorem hi : body.last = 1024 := by by_reduction
theorem fields : body.supplied = Ballot.supply votes 2 := by by_reduction
theorem good : ∀ b ∈ votes, b.Good program := by decide +kernel
theorem free (ρ : Valuation) : body.regs body.first ρ = [] := by by_reduction

def args (r t : Nat) (pick : Bool) := bindInputs r t pick fun _ => 0

theorem issues (r t : Nat) (pick : Bool) : body.guardAt program.body (args r t pick) 1012 1014 1013 pick := by
  cases pick <;> by_reduction
theorem once : Slice.Fragment.once program.body 1013 := by by_reduction
end Close

variable {ℓ : KLaunch} {a b c : Nat} {h : Host ℓ program a b c} {C : Stall (ℓ.prog program)}
  {v : View h C.runs C.H} {u : Fin ℓ.nctas} (f : Halt v u) {win : Nat → Nat → Fin 32} {p : Fin 2} {l : Fin 32}
  {i k : Nat} {t : Thread ℓ} (acc : Accum.Team v u win)
local notation "T" => place h u

include f in
/-- The elected lane of a leading warp commits before it leaves a visit. -/
theorem commit_made (w : Iterations.Mma.Worker v win t) (hi : i ≤ (v.book t).last) (le : v.entry t ≤ (C.runs t).length)
    (won : won win t) (reach : v.head t (i+1) ≤ (C.runs t).length) : ∃ k, Cells.Event v t 1013 i k := by
  obtain ⟨y,_⟩ := Mma.fills w le hi
  obtain ⟨q,eq,atQ,l,prior⟩ := v.boundary t w.role hi le
  have far : Mma.opens w le i (Iterations.count ℓ) ≤ q := (y.whole.cut l atQ prior Iterations.Mma.leave).1 (by omega)
  have path := (y.whole.cut l atQ prior Iterations.Mma.leave).2 far
  have im : Close.body.Image (v.run t) (Mma.opens w le i (Iterations.count ℓ)) q
      (Close.args (ℓ.clusters.rank t.1) t.2 true) := by
    refine Slice.Fragment.project (v.start t) ?_ (config h) Close.checked ?_ (by rw [Close.lo,Close.hi]; exact path) ?_
    · exact bounded h _ fun d => by omega
    · refine Slice.Fragment.beginAt ?_ (Close.free _)
      rw [Close.lo]
      exact fun le => ⟨y.whole.endAt le,trivial⟩
    intro k _ _ live post
    exact Ballot.supplied (var := 2) (by rw [threads h]) w.elec (v.start t) Close.good Close.fields (by rw [won]; rfl) live
      (fun _ => by rw [f.actual]; exact (C.tape t).fault_free live) post
  have site : (v.run t).Site ⟨Mma.opens w le i (Iterations.count ℓ),q⟩ 1013 true :=
    Slice.Fragment.Image.site im (v.start t) (Close.issues _ _ true) Close.once (by rw [Close.hi]; decide)
  obtain ⟨k,near,occ⟩ := site.complete rfl (show q ≤ _ by omega)
  have near : k < q := near
  have start : v.head t i ≤ Mma.opens w le i (Iterations.count ℓ) := y.whole.le
  have lo : Mma.opens w le i (Iterations.count ℓ) ≤ k := occ.lo
  exact ⟨k,⟨hi,start.trans lo,by omega⟩,by omega,occ.pc⟩

include f acc in
/-- Past a visit a leading warp has filled its accumulator for both CTAs of its pair. -/
theorem filled (bound : ∀ l, i ≤ (v.book (T (leader p l))).last)
    (reach : ∀ l, v.head (T (leader p l)) (i+1) ≤ f.stop (leader p l)) (r : Fin 4) :
    ∃ k e, Cells.Event v (T (Accum.committer u win p)) 1013 i k ∧ v.name e = .unit (T (Accum.committer u win p)) k (r.val%2) 0 := by
  let l := win (ℓ.clusters.cta u (lead p)) 0
  change ∃ k e, Cells.Event v (T (leader p l)) 1013 i k ∧ v.name e = .unit (T (leader p l)) k (r.val%2) 0
  obtain ⟨w,votes⟩ := Accum.worker acc (x := leader p l) (p := p) rfl
  have chosen : Prologue.won win (T (leader p l)) := by
    simp only [Prologue.won,place_lane,place_warp,beq_iff_eq]
    rfl
  obtain ⟨k,ev⟩ := commit_made f w (bound l) (alive f _) chosen ((reach l).trans (f.cursor _).bound)
  have lt : k < f.stop (leader p l) := ev.visit.hi.trans_le (reach l)
  have row := List.getElem?_eq_getElem (f.record lt)
  have out := (Accum.full_row w votes ev.at_).2 _ row
  have small : r.val%2 < (Accum.pairWords ℓ (T (leader p l)).1 (240+8*Accum.slot i)).length := by
    simp only [Accum.pairWords,List.length_map,List.length_range]; omega
  obtain ⟨b,at_⟩ := out.signal (List.getElem?_eq_getElem small)
  obtain ⟨e,he⟩ := f.event (k := 0) (m := r.val%2) lt row (ev := .issue .commit) (by
    rw [out.kind]; simp [out.size ▸ small])
  obtain ⟨e',pos⟩ := v.units he row (j := 0) (by rw [at_]; rfl)
  exact ⟨k,e',ev,pos⟩

end Lachesis.Gemm.Moves

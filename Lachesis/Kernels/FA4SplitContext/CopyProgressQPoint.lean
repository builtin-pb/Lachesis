import Kernels.FA4SplitContext.CopyProgressElection
import Kernels.FA4SplitContext.CopyProgressCut
import Kernels.FA4SplitContext.CorrQueryWord

/-! # Locating Q's opening in the table of query contributions
A put at 0 belongs to Q0. Neither rearm nor any other copy can put
that record there. This pins down the table's query origin even on
a prefix with no Q events. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block shared_offset)
open Corr.Fix.Overlay Corr.Fix.Overlay.Query
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {R : Runner H B t}
  {i j k m n d l u x : Nat} {e : H.E}

set_option maxRecDepth 8192 in
theorem q_charge (p f : Launched) (t : S.Thread) (B : Block c) (hu : u<2) :
    (Runner.body c p f t B)[Index.query u+3]? =
      some (release (1093+45*u) (shared t.2.1.val (8*u) 8) 49152) := by
  simp only [Runner.body,copies,Index.query,beginKV,beginQ,keys,queries,byWinner,if_pos rfl,
    List.cons_append,List.nil_append]
  interval_cases u <;> rfl

private def bill (x : Nat) : Record :=
  ⟨[[.acc ⟨shared x (8*0) 8,.rmw (.strong (.relaxed,.release) .cta)
    (.mb 1 49152) (some .ret) (.num 0)⟩]],[]⟩

private theorem match_bill {y : Entry Location} (hr : y.shape 0 (bill x))
    (open_ : Opening x u y) : u=0 := by
  obtain ⟨pc,rfl⟩ := open_
  obtain ⟨_,eq⟩ := hr
  have fp := congrArg (fun r : Record => ((r.own[0]?).bind (·[0]?)).map Ev.fp) eq
  change some (shared x (8*0) 8)=some (shared x (8*u) 8) at fp
  have := shared_offset (Option.some.inj fp)
  omega

theorem origin (R : Runner H B t) (sites : Positions c p f t B.b i j) :
    i=Runner.base c p f t B.b+10 := by
  have due := R.get (q_charge p f t B (u:=0) (by decide))
  let r := bill t.2.1.val
  have want : Wanted r := .inr ⟨t.2.1.val,8*0,1,49152,.num 0,by decide,by simp [r,bill]⟩
  have sh : (release (1093+45*0) (shared t.2.1.val (8*0) 8) 49152).shape 0 r :=
    ⟨.num 0,rfl⟩
  rcases (sites due sh want).2 with (⟨_,_,_,_,_,eq⟩|⟨_,_,_,_,_,_,_,eq⟩)|
      ⟨u,_,⟨idx,q⟩|⟨_,_,_,_,_,_,eq⟩⟩|⟨_,q,_⟩
  · rw [eq] at sh
    obtain ⟨_,_,bad⟩ := sh
    cases congrArg StepOut.unit bad
  · rw [eq] at sh
    obtain ⟨_,_,bad,_⟩ := sh
    cases bad
  · have := match_bill sh q
    unfold Index.query at idx
    omega
  · rw [eq] at sh
    obtain ⟨_,_,bad⟩ := sh
    cases congrArg StepOut.unit bad
  have := match_bill sh q
  omega

theorem only_late (U : H.Units) (hu : u<2) (bound : Ceiling R (base B+ask u))
    (sites : Positions c p f t B.b i j) (arr : e ∈ traffic H t.2.1.val (8*u)) :
    Later R.path j u e := by
  let L := R.lane
  obtain ⟨t',k,z,y,same,mk,pay⟩ := from_sender L.frame hu (traffic_iff.mp arr)
  have win := mk.editor L.frame L.inputs L.setup L.receipts L.host
    (by rw [same]; exact L.low) (by rw [same]; exact L.high)
  rw [same] at win
  obtain rfl := L.editor.unique win
  have later : ∀ q, Combine.Point R.path k q → i+10*u+3≤q → False := by
    intro q pt lo
    have a := origin R sites
    have le := bound pt mk.ev
    have step := query_rank R hu (d:=0) (by decide)
    have b := (Soft.meetings_mono _ (show Runner.base c p f t B.b+
      (Index.query u+(3+2*0))≤q by unfold Index.query; omega)).trans le
    rw [step.eq] at b
    omega
  obtain ⟨q,w,pt,get,⟨s,_,⟨rfl,op⟩|⟨d,hd,rfl,load⟩⟩|⟨rfl,op,prior⟩⟩ :=
    exact_position L U R.ok sites mk (pay.evidence hu)
  · obtain ⟨rfl,_,_⟩ := pay.credit mk pt get op
    exact (later _ pt le_rfl).elim
  · obtain ⟨rfl,_⟩ := pay.signal mk pt get load
    exact (later _ pt (by omega)).elim
  obtain ⟨rfl,rfl,charge⟩ := pay.credit mk pt get op
  obtain ⟨lt,_,hr,⟨_,w,rfl⟩,_⟩ := pt.prior (k:=j) (by omega) prior
  obtain ⟨d,act⟩ := Soft.Link.earlier_stage (k:=1) (op:=.read (.strong .acquire .cta)
    (.wait (.parity false)) w) mk.ev (.inl lt) hr rfl
  exact ⟨charge,d,_,_,act.event,H.po act.event mk.ev (.inl lt)⟩

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.only_late

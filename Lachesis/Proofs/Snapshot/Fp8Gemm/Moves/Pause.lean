import Proofs.Snapshot.Fp8Gemm.Moves.Level
import Proofs.Snapshot.Fp8Gemm.Named.Ledger

/-! # What holds a stopped lane

Inside a region of the code a stopped lane waits, at a warp meeting or at one of the region's few lines that can block
for another reason. An instruction whose record begins with a warp meeting waits there or at one of its later stages.
A lane at a counted barrier waits for a lane that has not arrived as often as itself. -/
namespace Lachesis.Project
open Front Warp Flow

/-- Each line from `lo` up to `hi` waits at most for its warp, but for the listed ones. -/
def onlyAt (lo hi : Nat) (sites : List Nat) (code : List Flow.Line) : Bool :=
  decide (hi ≤ code.length) && code.zipIdx.all fun ⟨(_,o),p⟩ =>
    if lo ≤ p ∧ p < hi then warpOnly o || sites.contains p else true

variable {ℓ : KLaunch} {d : KDecoded} {c : Stall (ℓ.prog d)}
  {t s : Fin ℓ.nctas × Fin ℓ.nthreads} {i j k n p q lo hi : Nat}
  {x : Trace ((ℓ.prog d).env t) (c.runs t)}

namespace Stall

theorem Cursor.pause (cut : c.Cursor t i) (actual : x.st = (c.tape t).st) (hw : ℓ.nthreads % 32 = 0)
    {sites : List Nat} (ok : onlyAt lo hi sites d.body) (low : lo ≤ (x.st i).pc) (high : (x.st i).pc < hi) :
    c.Waiting t i ∧ (c.Joining t i ∨ (x.st i).pc ∈ sites) := by
  rw [actual] at low high ⊢
  obtain ⟨size,lines⟩ := Bool.and_eq_true_iff.mp ok
  have size := of_decide_eq_true size
  have wait := cut.why.resolve_right (by
    rintro ⟨rfl,out⟩
    exact (List.getElem?_eq_none_iff.mp out).not_gt (high.trans_le size))
  refine ⟨wait,?_⟩
  have row := List.getElem?_eq_getElem (c.record wait)
  have step := (c.tape t).step row
  obtain ⟨_,g,o,site,_⟩ := stepFacts step
  have line := List.all_eq_true.mp lines ((g,o),_) (List.mk_mem_zipIdx_iff_getElem?.2 site)
  simp only [low,high,and_self,ite_true,Bool.or_eq_true,List.contains_iff_mem] at line
  exact line.imp (fun simple => c.joining hw wait row (Simple.valid site simple step)) id

/-- A record that begins with its warp's meeting waits there, having arrived, or at a later stage. -/
theorem met {out : StepOut Loc} {a : Nat} {ord : Bool} {mt : Meet} {rest : List (List (Ev Loc))}
    (hw : ℓ.nthreads % 32 = 0) (wait : c.Waiting t i) (row : (c.runs t)[i]? = some out)
    (shape : out.own = syncEvs ((ℓ.prog d).env t) ((c.tape t).st i) a ord mt ++ rest) :
    c.Joining t i ∨ Early c.X c.D t (.meet t.1 (t.2.val/32) (c.clock t i)) ∧ ∃ b k j a, c.X.WaitsAt c.D b ∧
      c.name b = .own t i (k+2) j ∧ (rest[k]?).bind (·[j]?) = some (.acc a) ∧ a.op.blocks := by
  obtain ⟨b,k,j,a,pause,pos,part,test⟩ := c.access wait
  have event := Prog.ev_own c.index.atName pos part
  have has : ownAt c.runs t i 0 1 = some (.acc ⟨[.meet t.1 (t.2.val/32) (c.clock t i)],
      .rmw (if ord then .strong (.relaxed,.release) .cta else .weak) .rendezvousArrive none mt.2.1⟩) := by
    rw [ownAt,row,Option.bind_some,shape]; rfl
  rw [ownAt,row,Option.bind_some,shape] at part
  have early (h : 0 < k) : Early c.X c.D t (.meet t.1 (t.2.val/32) (c.clock t i)) := by
    obtain ⟨u,hu,_⟩ := c.prior pause pos (.inr ⟨rfl,h⟩) has
    exact ⟨u.1,_,_,_,_,u.2,Nat.zero_le _,Prog.ev_own c.index.atName hu has⟩
  match k,j with
  | 0,0 => simp [syncEvs,meetEv] at part
  | 0,1 => simp [syncEvs] at part; subst a; contradiction
  | 0,j+2 => simp [syncEvs] at part
  | 1,0 =>
    simp only [syncEvs,List.cons_append,List.nil_append,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.bind_some,
      Option.some.injEq,Ev.acc.injEq] at part
    subst a
    rw [peers hw] at event
    exact .inl ⟨early (by decide),b,1,_,_,pause,event⟩
  | 1,j+1 => simp [syncEvs] at part
  | k+2,j => exact .inr ⟨early (by omega),b,k,j,a,pause,pos,by simpa [syncEvs] using part,test⟩

end Stall

namespace Named
open Protocol Stall

variable {cta : Nat} {b : BarId} {seats : Finset (Seat ℓ)}

/-- A lane stopped at a barrier lacks an arrival of its own use of the barrier or of an earlier one. -/
theorem owed (I : Index (ℓ.prog d) c.runs c.H c.label) (C : Crew c.runs cta b seats n)
    {z : c.E} (pause : c.X.WaitsAt c.D z) (pos : c.name z = .own t i 3 0) (w : Waits c.runs cta b t i) :
    ∃ s ∈ seats, ∃ k ≤ turn c.runs cta b t i,
      ¬∃ j e, Hit c.runs cta b s j ∧ turn c.runs cta b s j = k ∧ c.label e = .own s j 2 0 := by
  obtain ⟨r,u,hr,row⟩ := C.arrive (C.only w)
  obtain ⟨val,hv⟩ := C.wait w hr row
  have atA : ownAt c.runs t i 2 0 = some (arrival (.bar cta b) n u) := by
    rw [ownAt,hr,Option.bind_some,row.own]; rfl
  obtain ⟨a,ha,eva⟩ := c.prior pause pos (.inr ⟨rfl,by decide⟩) atA
  have atZ : ownAt c.runs t i 3 0 = some (pass (.bar cta b) u.phase val) := by
    rw [ownAt,hr,Option.bind_some,hv]; rfl
  have evz := Prog.ev_own c.index.atName pos atZ
  let T := ledger cta b seats n c.runs c.label I.inj
  have P : T.Projects c.H := projects I C c.admitted
  have post : T.Post () (turn c.runs cta b t i) t a := ⟨C.member (C.only w),i,C.only w,rfl,ha⟩
  obtain ⟨o,O,start,_⟩ := P.object () ⟨a,.inl ⟨_,_,post⟩⟩
  have fpa : c.H.fp a = [.bar cta b] := by rw [Exec.fp,eva]; rfl
  have phase : u.phase = turn c.runs cta b t i := by
    obtain ⟨paid,_,_,rv,_⟩ := (P.matched c.admitted).atPost post
    have : c.H.rv a = u := by simp [Exec.rv,Exec.acc?,eva,arrival,Op.mapR,Op.rv?]
    rw [← this,rv]
    simp [T,Batch.state,ledger,Val.phase,BarState.phase]
  obtain ⟨k,lt,s,mem,no⟩ := P.missing c.admitted O start (b := z) (n := turn c.runs cta b t i+1)
    (strength := .strong .acquire .cta) (v := val) (c := .past u.phase) (fun l => by
      rw [← O.exactBytes a ⟨_,_,post⟩ l,Exec.In,Exec.In,fpa,Exec.fp,evz]; rfl)
    (by rw [Exec.acc?,evz]; rfl) (.inr ⟨_,_,rfl,rfl,by rw [phase]⟩) (c.denied z pause)
  refine ⟨s,mem,k,by omega,?_⟩
  rintro ⟨j,e,hit,eq,at_⟩
  exact no ⟨e,mem,j,hit,eq,at_⟩

/-- Barrier uses are letters of the word of meetings. -/
theorem turn_word {stop : Nat} {w : List Nat} {on : Nat → Bool} (cut : c.Cursor t stop)
    (actual : x.st = (c.tape t).st) (ok : plainly d.body) (path : x.Score p q w)
    (sites : ∀ j < stop, Hit c.runs cta b t j ↔ on (x.st j).pc)
    (inside : ∀ j < stop, on (x.st j).pc → Trace.meeting d.body (x.st j).pc)
    (lo : p ≤ i) (hi : i ≤ q) (le : i ≤ stop) :
    c.clock t p ≤ c.clock t i ∧
      turn c.runs cta b t i = turn c.runs cta b t p + (w.take (c.place t p i)).countP on := by
  unfold place
  induction i,lo using Nat.le_induction with
  | base => simp
  | succ i lo ih =>
    obtain ⟨up,eq⟩ := ih (by omega) (by omega)
    have ticks := cut.ticks actual ok p
    have tick := ticks lo (show i < stop from le)
    have clocks : c.clock t (i+1) = c.clock t i + (Trace.meeting d.body (x.st i).pc).toNat := by
      have := tick.1; rw [actual] at this ⊢; exact this
    have step : turn c.runs cta b t (i+1) = turn c.runs cta b t i + (on (x.st i).pc).toNat := by
      classical
      have := sites i le
      rw [turn,tally]
      congr 2
      by_cases h : on (x.st i).pc = true
      · simp [h,this]
      · simp [h,this]
    refine ⟨by omega,?_⟩
    rw [step,eq]
    cases hit : Trace.meeting d.body (x.st i).pc with
    | false =>
      have : on (x.st i).pc = false := by
        by_contra h
        have := inside i le (by simpa using h)
        rw [hit] at this; cases this
      rw [clocks,hit,this]; rfl
    | true =>
      obtain ⟨n,number,letter⟩ := path.predict lo hi (lt_of_lt_of_le le cut.bound) (fun j a b => ticks a (b.trans le)) hit
      rw [actual] at number
      change c.clock t i = c.clock t p + n at number
      rw [clocks,hit,show c.clock t i + true.toNat - c.clock t p = n+1 by simp; omega,
        show c.clock t i - c.clock t p = n by omega,List.take_add_one,letter]
      simp only [Option.toList_some,List.countP_append,List.countP_singleton]
      cases on (x.st i).pc <;> simp [Nat.add_assoc]

end Named
end Lachesis.Project

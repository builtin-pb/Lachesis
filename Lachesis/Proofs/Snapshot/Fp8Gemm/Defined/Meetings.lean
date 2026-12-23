import Proofs.Snapshot.Shared.Project.Broadcast
import Proofs.Snapshot.Shared.Project.Offer
import Proofs.Snapshot.Shared.Project.Agreed

/-! # No meeting before a common frontier fails

A warp whose lanes are all heading to the same line passes its meeting there: the lanes offer that line, and the
operand the model compares is the same for all. Nothing is asked of a lane that never arrives, except of a shuffle's
source, whose offer an admitted execution's wait supplies. A line can be left only through its successors, so a lane
seen at the line again would have to have passed it. -/
namespace Lachesis.Project
open Warp Flow Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {x : ∀ t, Trace ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {p m c u w i j : Nat} {o : Instr Nat}

/-- A state reached by a failed meeting is still at the meeting's line. -/
theorem Trace.fault_line {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)} {x : Trace e rs} (lt : i < rs.length)
    (bad : (x.st (i+1)).fault = true) :
    (x.st (i+1)).pc = (x.st i).pc ∧ Trace.meeting e.code (x.st i).pc = true := by
  rcases x.step (List.getElem?_eq_getElem lt) with v|⟨_,_,past⟩
  · obtain ⟨g,o,_,_,site,mask,_⟩ := step_fault v bad
    exact ⟨by rw [fault_state v bad],by simp [Trace.meeting,site,mask]⟩
  rw [past.1] at bad
  contradiction

/-- A lane heading to a masked line makes its next offer there. -/
theorem Together.nextOffer {k : Nat} {r : StepOut Loc} {v : Offer} {ins : Offers}
    (site : d.body[p]? = some (none,o)) (mask : o.mask.isSome)
    (f : Frontier (x t) i p m c) (ready : i < (runs t).length → Ready ((ℓ.prog d).env t) ((x t).st i))
    (row : (runs t)[k]? = some r) (lo : m ≤ ((x t).st k).meets)
    (offer : MeetR r (((ℓ.prog d).env t).meet ((x t).st k).meets) v ins) (first : ((x t).st k).meets - m = 0) :
    k = i := by
  obtain ⟨ge,clean,_⟩ := Trace.frontier_offer f row lo offer
  have live := (List.getElem?_eq_some_iff.mp row).choose
  rcases ge.eq_or_lt with eq|lt
  · exact eq.symm
  obtain ⟨pc,clock⟩ := f.active (lt.trans live)
  have valid := (ready (lt.trans live)).valid ((x t).step (List.getElem?_eq_getElem (lt.trans live)))
  obtain ⟨_,g,z,here,facts⟩ := stepFacts valid
  rw [pc] at here
  cases here.symm.trans site
  obtain ⟨_,_,msg⟩ := facts.fires rfl mask
  have up := ((valid_meets valid).2 _ _ _ msg).2
  have := Trace.counts (x := x t) (i := i+1) lt live.le
  simp only [Trace.issuedCount,clean,Bool.toNat_false,Nat.add_zero] at this
  have := clock.word
  omega

theorem Together.sound {arg : Nat} (f : Together x u w p m c) (met : (ℓ.prog d).Met runs)
    (site : d.body[p]? = some (none,o)) (simple : Trace.simpleMeeting o)
    (ready : ∀ y : Fin ℓ.nctas × Fin ℓ.nthreads, y.1.val = u → y.2.val/32 = w → ∀ j, Frontier (x y) j p m c →
      j < (runs y).length → Ready ((ℓ.prog d).env y) ((x y).st j) ∧
        (checkedI o → argOf ((ℓ.prog d).env y) ((x y).st j) o = some arg))
    (ht : t.1.val = u) (hw : t.2.val/32 = w) (b : Frontier (x t) i p m c) (lt : i < (runs t).length) :
    ((x t).st (i+1)).fault = false := by
  have mask : o.mask.isSome := by
    simp only [Trace.simpleMeeting,Bool.and_eq_true] at simple; exact simple.1.1
  refine Trace.alignedAt (A := fun _ v => v.site = p ∧ (checkedI o → v.arg = arg)) (required := (· = 0)) (m := m)
    (by omega) met ?_ ht hw lt (b.active lt).2.word.ge (by simp [(b.active lt).2.word])
  intro y hy yw k r v ins row lo _ offer first
  obtain ⟨j,g⟩ := f y hy yw
  have live := (List.getElem?_eq_some_iff.mp row).choose
  obtain rfl := nextOffer site mask g (fun l => (ready y hy yw j g l).1) row lo offer first
  obtain ⟨can,val⟩ := ready y hy yw k g live
  exact (Trace.responds (P := fun v => v.site = p ∧ (checkedI o → v.arg = arg)) live (g.active live).1 site simple can
    (fun v h => ⟨rfl,fun ck => Option.some.inj ((h ck).symm.trans (val ck))⟩)
    (fun msg h => ⟨h.1,fun ck => by rw [h.2 ck]; exact val ck⟩)).answer row offer

/-- The source's offer is in the instance whenever the execution answers the wait of the shuffle. -/
theorem Together.shuffled {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {dst pred' val : Nat}
    {a : Src Nat} (f : Together x u w p m c) (whole : ℓ.nthreads % 32 = 0)
    (issued : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)) (met : (ℓ.prog d).Met runs)
    (events : (ℓ.prog d).Executes runs G) (adm : G.Admitted)
    (site : d.body[p]? = some (none,.shfl .idx dst pred' a (.imm 0) (.imm 31) (.imm full)))
    (apart : dst ≠ pred') (fits : val < 2^32)
    (read : ∀ y : Fin ℓ.nctas × Fin ℓ.nthreads, y.1.val = u → y.2.val / 32 = w →
      ∀ j, j < (runs y).length → ((x y).st j).pc = p → ((x y).st j).val ((ℓ.prog d).env y) a = some val)
    (ht : t.1.val = u) (hw : t.2.val/32 = w) (b : Frontier (x t) i p m c) (lt : i < (runs t).length) :
    ((x t).st (i+1)).fault = false :=
  ((f.shuffle met (fun _ _ => True) (fun _ _ _ => trivial) (fun y _ _ _ _ _ ev wait _ => by
    rw [Warp.peers whole] at wait
    obtain ⟨_,hb⟩ := events.own_event wait
    exact Option.isSome_iff_exists.mp (instance_full whole issued met events.upTo (covered events) adm ev hb 0))
    site apart fits read ht hw b lt).2 trivial).1

/-- A lane back at the frontier's line without having passed it is at the frontier. -/
theorem Frontier.here {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)} {x : Trace e rs} (f : Frontier x i p m c)
    (once : Interval.check ⟨0,p,[]⟩ e.code) (next : i+1 < rs.length → p < (x.st (i+1)).pc)
    (live : j < rs.length) (pc : (x.st j).pc = p) : j = i := by
  rcases lt_trichotomy j i with lt|eq|gt
  · exact ((f.before lt live.le).ne pc).elim
  · exact eq
  exact ((x.past_head once (next (by omega)) gt live.le).ne pc.symm).elim

end Lachesis.Project

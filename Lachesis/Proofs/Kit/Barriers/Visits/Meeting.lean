import Proofs.Kit.Barriers.Visits.Agreement
import Proofs.Kit.Barriers.Wait.Rendezvous
import Proofs.Kit.Warp.Participants

/-!
# Convergent visits through a stall

Every member of a warp with a pending wait either has a pending
event or exits. Use agreement only up to that event or exit. The
suffix after a stop need not agree about control flow.
-/

namespace Lachesis.Flow.Barriers

open Prog Front Warp

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {D : E → Prop}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {C : Cert} {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}

section

variable {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j k : Nat} {x : Ev Loc} {b : E}

def positions (C : Cert) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (t : Fin ℓ.nctas × Fin ℓ.nthreads) := C.position (tape t)

theorem ordered (C : Cert) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) t i j
    (_ : j < (runs t).length) (lt : i < j) :
    positions C tape t i < positions C tape t j :=
  C.monotone (tape t) lt

structure Aligned (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (D : E → Prop) (C : Cert) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat) : Prop where
  unpaired : d.paired = false
  runs_ok : (ℓ.prog d).Runs runs
  full : (ℓ.prog d).Executes runs G
  hang : G.HangAt D
  match_ : Common C tape stop
  ends : Ends G D runs stop
  exit : ∀ t, (∀ u i, ¬(ℓ.prog d).Cancels runs u i ((ℓ.prog d).clu ((ℓ.prog d).cta t))) →
    (∀ e, G.thOf e = some t → D e) → Exited ((ℓ.prog d).env t) ((tape t).st (runs t).length)

namespace Aligned
variable (A : Aligned G D C tape stop)
include A

theorem before (hb : G.WaitsAt D b) (ev : G.ev b = .own t (t,i) k x) :
    i < stop t := by
  rcases A.ends t with eq | ⟨a,j,l,y,atA,ha,eq⟩
  · rw [eq]; exact A.full.upTo.own_lt ev
  rw [eq]
  exact Nat.lt_succ_of_le (le_of_not_gt fun lt =>
    ha.1 (hb.2.2 a (A.full.upTo.order atA ev (.inl lt))))

theorem finished (ev : G.ev b = .own t (t,i) k x) (cta : u.1 = t.1)
    (done : ∀ e, G.thOf e = some u → D e) :
    Exited ((ℓ.prog d).env u) ((tape u).st (runs u).length) := by
  apply A.exit _ _ done
  have eq : (ℓ.prog d).cta u = t.1.val := congrArg Fin.val cta
  rw [eq]
  exact fun _ _ => A.runs_ok.2.2.live (A.full.started ev)

theorem endAt (ev : G.ev b = .own t (t,i) k x) (cta : u.1 = t.1)
    (done : ∀ e, G.thOf e = some u → D e) :
    ∃ z, Run ((ℓ.prog d).env u) ((ℓ.prog d).env u).start (runs u) z ∧
      Exited ((ℓ.prog d).env u) z :=
  ⟨_,by simpa using (tape u).prior le_rfl,A.finished ev cta done⟩

theorem reaches (hb : G.WaitsAt D b) (ev : G.ev b = .own t (t,i) k x)
    (early : Earliest G D (positions C tape) (InWarp (ℓ := ℓ) t.1 (t.2.val/32)) (positions C tape t i) k)
    (cv : C.cv ((tape t).st i).pc) (cta : u.1 = t.1) (warp : u.2.val/32 = t.2.val/32) :
    ∃ j, j < stop u ∧ positions C tape u j = positions C tape t i := by
  by_cases h : ∃ b, G.WaitsAt D b ∧ G.thOf b = some u
  · obtain ⟨b,wait,th⟩ := h
    obtain ⟨a,q,l,z,hit⟩ := wait.thread
    simp [Exec.thOf,hit] at th
    subst a
    obtain ⟨j,_,_,rfl,_⟩ := A.full.upTo.own_at hit
    have bound := A.before wait hit
    rcases lt_trichotomy (positions C tape u j) (positions C tape t i) with lt|eq|lt
    · exact (early wait hit ⟨cta,warp⟩ (.inl lt)).elim
    · exact ⟨_,bound,eq⟩
    obtain ⟨l,hl,eq⟩ := Cert.previous cv lt
    exact ⟨_,hl.trans bound,eq⟩
  have done := A.hang.done_if_no_wait (t := u) (fun _ hb ht => h ⟨_,hb,ht⟩)
  exact A.match_.exits cta.symm warp.symm (A.before hb ev) cv
    (A.ends.quiet u done) (A.finished ev cta done)

omit A in
theorem required (lt : j < (runs u).length) (eq : positions C tape u j = positions C tape t i) :
    Required (ℓ.prog d) runs (positions C tape) u (positions C tape t i) :=
  ⟨fun _ h => ⟨_,(C.monotone (tape u)).lt_iff_lt.mp (lt_of_eq_of_lt eq h),eq⟩,fun _ _ => ⟨_,lt,eq⟩⟩

end Aligned

end

/-!
## Warp meetings at convergent visits

Full and partial schedules need only the positions of the two
instructions through the stop. In particular, no claim about
the presence or absence of a vote in a hypothetical suffix.
-/

section

variable {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j k m : Nat} {x : Ev Loc} {b : E}

def Meetings (C : Cert) (d : KDecoded) :=
  ∀ {p g z}, d.body[p]? = some (g,z) → z.mask.isSome → C.cv p ∧ C.guardU g

theorem regular_meeting {special : Flow.Line → Bool} (checked : C.covers special d)
    (extra : ∀ g z, special (g,z) → z.mask = none) {p g z}
    (line : d.body[p]? = some (g,z)) (mask : z.mask.isSome) :
    C.line true d.body.length p g z := by
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Cert.localCheck checked line)).1 with std|h
  · exact std
  have notMask := extra _ _ (Bool.and_eq_true_iff.mp h).2
  simp [notMask] at mask

theorem meetings {special : Flow.Line → Bool} (checked : C.covers special d)
    (extra : ∀ g z, special (g,z) → z.mask = none) : Meetings C d := by
  intro p g z line mask
  have std := regular_meeting checked extra line mask
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp mask
  cases conv : C.cv p <;> simp [Cert.line,hm,conv] at std
  exact ⟨rfl,std.1.1.1.1⟩

variable {g : Guard Nat} {z : Instr Nat}

theorem step_at {L : Type} [DecidableEq L] {e : Env Nat L} {rs}
    (x : Tape e rs) (lt : i < rs.length) (line : e.code[(x.st i).pc]? = some (g,z)) :
    StepFacts e (x.st i) g z rs[i] (x.st (i+1)) := by
  obtain ⟨_,_,_,l,h⟩ := stepFacts (x.step (List.getElem?_eq_getElem lt))
  rw [line] at l
  cases l
  exact h

namespace Aligned

variable (A : Aligned G D C tape stop) (checked : Meetings C d)
include A checked

omit A in
theorem meetingAt (h : Visit (runs t) i (.meet t.1 (t.2.val/32) m)) :
    C.cv ((tape t).st i).pc ∧ ((tape t).st i).meets = m := by
  obtain ⟨r,hr,o,ins,offer⟩ := h
  obtain ⟨_,_,_,line,fact⟩ := stepFacts ((tape t).step hr)
  obtain ⟨mask,_,eq,_⟩ := fact.meet _ _ _ offer
  exact ⟨(checked line mask).1,by simpa [env_meet] using eq.symm⟩

omit A in
theorem together (common : Common C tape stop) (lt : i < stop t) (lu : j < stop u)
    (cta : u.1 = t.1) (warp : u.2.val/32 = t.2.val/32)
    (same : positions C tape u j = positions C tape t i)
    (h : Visit (runs t) i (.meet t.1 (t.2.val/32) m)) :
    Visit (runs u) j (.meet t.1 (t.2.val/32) m) := by
  obtain ⟨r,hr,o,ins,offer⟩ := h
  obtain ⟨_,g,z,line,fact⟩ := stepFacts ((tape t).step hr)
  obtain ⟨mask,open_,eq,_⟩ := fact.meet _ _ _ offer
  obtain ⟨conv,guard⟩ := checked line mask
  obtain ⟨pc,meets,bits⟩ := common.matched cta.symm warp.symm lt lu conv same
  have lt' := lu.trans_le (common.bound u)
  have other := step_at (tape u) lt' (g := g) (z := z) (by rw [←pc]; exact line)
  obtain ⟨a,b,meet⟩ := other.fires ((guard_eq bits guard).symm.trans open_) mask
  refine ⟨_,List.getElem?_eq_getElem lt',a,b,?_⟩
  rw [eq,env_meet,meets,←cta,←warp]
  simpa only [env_meet] using meet

theorem peer (hb : G.WaitsAt D b) (ev : G.ev b = .own t (t,i) k x)
    (early : Earliest G D (positions C tape) (InWarp (ℓ := ℓ) t.1 (t.2.val/32)) (positions C tape t i) k)
    (h : Visit (runs t) i (.meet t.1 (t.2.val/32) m))
    (cta : u.1 = t.1) (warp : u.2.val/32 = t.2.val/32) :
    Required (ℓ.prog d) runs (positions C tape) u (positions C tape t i) ∧
      ∀ j, j < (runs u).length → positions C tape u j = positions C tape t i →
        Visit (runs u) j (.meet t.1 (t.2.val/32) m) := by
  obtain ⟨j,lt,same⟩ := A.reaches hb ev early (meetingAt (tape := tape) checked h).1 cta warp
  refine ⟨required (lt.trans_le (A.match_.bound u)) same,?_⟩
  intro l _ hl
  have eq : l = j := (C.monotone (tape u)).injective (hl.trans same.symm)
  subst l
  exact together checked A.match_ (A.before hb ev) lt cta warp same h

end Aligned

end

end Lachesis.Flow.Barriers

/-!
## A successful visit to a warp meeting

Read its first rendezvous wait from the instruction even at a site
which can subsequently wait again. The meeting count on a tape is
a lower bound on any later meeting.
-/

namespace Lachesis.Flow

open Front Warp Prog

theorem Tape.count_le {L : Type} [DecidableEq L] {e : Env Nat L} {rs} (x : Tape e rs) {i j}
    (le : i ≤ j) (lt : j < rs.length) : (x.st i).meets ≤ (x.st j).meets := by
  induction le with
  | refl => exact le_rfl
  | @step j _ ih =>
    have hj := Nat.lt_of_succ_lt lt
    obtain ⟨_,_,_,_,facts⟩ := stepFacts (x.step (List.getElem?_eq_getElem hj))
    rw [facts.meets (x.fault_free lt)]
    exact (ih hj).trans (Nat.le_add_right _ _)

namespace Barriers

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i j : Nat} {z : Instr Nat}
  (x : Tape ((ℓ.prog d).env t) (runs t))

theorem count_after (bound : j < (runs t).length)
    (none : ∀ {g v}, d.body[(x.st j).pc]? = some (g,v) → v.mask.isSome → False)
    {m c w} (met : Visit (runs t) i (.meet c w m)) (ge : (x.st j).meets ≤ m) : j < i := by
  obtain ⟨r,hr,l,o,h⟩ := met
  obtain ⟨_,_,_,line,fact⟩ := stepFacts (x.step hr)
  obtain ⟨mask,guard,eq,_⟩ := fact.meet _ _ _ h
  rw [env_meet] at eq
  cases eq
  rcases lt_trichotomy i j with lt|rfl|lt
  · have live := x.fault_free (lt_of_le_of_lt lt bound)
    have le := x.count_le lt bound
    rw [fact.meets live,ite_eq_left (And.intro guard mask)] at le
    omega
  · exact (none line mask).elim
  exact lt

theorem rendezvous_wait (unpaired : d.paired = false) (hw : ℓ.nthreads % 32 = 0)
    (lt : i+1 < (runs t).length)
    (line : d.body[(x.st i).pc]? = some (none,z)) (mask : z.mask.isSome) :
    ∃ k sem v, ownAt runs t i k 0 = some (.acc ⟨[.meet t.1 (t.2.val/32) (x.st i).meets],
      .read sem (.wait (.reached 32)) v⟩) := by
  have hi := Nat.lt_of_succ_lt lt
  have here := List.getElem?_eq_getElem hi
  obtain ⟨o,a,met⟩ := (step_at x hi line).fires rfl mask
  rcases arrival_or_fault (x.step here) met with ⟨k,_,sm,v,hit⟩ | ⟨fault,_⟩
  swap
  · exact (Bool.false_ne_true ((x.fault_free lt).symm.trans fault)).elim
  rw [env_meet] at hit
  obtain ⟨pre,y,ord,mt,post,shape,_⟩ := meet_word unpaired (x.step here) hit (List.mem_singleton_self _)
  refine ⟨pre.length+1,if ord then .strong .acquire .cta else .weak,mt.2.2,?_⟩
  rw [ownAt,here,Option.bind_some,shape,List.append_assoc]
  simp [syncEvs,env_meet,peers (d := d) hw t]

end Barriers

end Lachesis.Flow

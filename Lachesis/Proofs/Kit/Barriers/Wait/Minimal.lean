import Proofs.Kit.Shape
import Proofs.Kit.Warp.Idle
import Proofs.Kit.Warp.LaneStep
import Proofs.Kit.Flow.Tape
import Proofs.Kit.Flow.Silent
import Proofs.Kit.Warp.Frame
import Proofs.Kit.Warp.Answer

/-!
# The first pending event within a group

Use the common positions of the control proof. Only records of the
same group need comparable positions. Compare stages only within
one position. There is no order between groups here.
-/

namespace Lachesis.Flow

open Prog

variable {A Th Cta Clu L R E : Type} [LT A]
  [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {D : E → Prop}
  {pos : Th → Nat → A} {group : Th → Prop} {p : A} {k : Nat}

def Earliest (G : Exec (ids Th Cta Clu L) E) (D : E → Prop)
    (pos : Th → Nat → A) (group : Th → Prop) (p : A) (k : Nat) :=
  ∀ {a u n j x}, G.WaitsAt D a → G.ev a = .own u (u,n) j x → group u →
    (pos u n < p ∨ pos u n = p ∧ j < k) → False

/-- A position that was not bypassed on the way to another position or
to exit. A record at this position need not have happened yet. -/
def Required [DecidableEq R] (P : Prog Th Cta Clu L R) (runs : Th → List (StepOut L)) (pos : Th → Nat → A)
    (t : Th) (p : A) :=
  (∀ {i}, i < (runs t).length → p < pos t i → ∃ j, j < i ∧ pos t j = p) ∧
    (∀ {s}, Run (P.env t) (P.env t).start (runs t) s → Exited (P.env t) s →
      ∃ i, i < (runs t).length ∧ pos t i = p)

namespace Earliest

variable (he : P.Executes runs G) (hang : G.HangAt D)
  (early : Earliest G D pos group p k)
  (mono : ∀ t i j, j < (runs t).length → i < j → pos t i < pos t j)
  {t : Th} {n j : Nat}

include he in
theorem exists_of (wf : WellFounded ((· < ·) : A → A → Prop)) (pos : Th → Nat → A)
    (waiting : ∃ b u, group u ∧ G.WaitsAt D b ∧ G.thOf b = some u) :
    ∃ b u n k x, group u ∧ G.WaitsAt D b ∧ G.ev b = .own u (u,n) k x ∧
      Earliest G D pos group (pos u n) k := by
  classical
  let atStage (p : A) (k : Nat) :=
    ∃ b u n x, group u ∧ G.WaitsAt D b ∧ G.ev b = .own u (u,n) k x ∧ pos u n = p
  obtain ⟨b,u,gu,hb,ht⟩ := waiting
  obtain ⟨v,q,k,x,ev⟩ := hb.thread
  simp [Exec.thOf,ev] at ht
  subst v
  obtain ⟨n,_,_,rfl,_,_⟩ := he.upTo.own_at ev
  have init : ∃ l, atStage (pos u n) l := ⟨_,b,u,n,x,gu,hb,ev,rfl⟩
  suffices first : ∃ p, (∃ l, atStage p l) ∧ ∀ z, z < p → ¬∃ l, atStage z l by
    obtain ⟨p,hp,low⟩ := first
    obtain ⟨b,t,i,y,atT,blocked,ev,rfl⟩ := Nat.find_spec hp
    refine ⟨b,t,i,_,y,atT,blocked,ev,?_⟩
    intro a v j l z wait eq member before
    rcases before with lt | ⟨e,lt⟩
    · exact low _ lt ⟨l,a,v,j,z,member,wait,eq,rfl⟩
    exact lt.not_ge (Nat.find_min' hp ⟨a,v,j,z,member,wait,eq,e⟩)
  generalize pos u n = p at init
  induction p using wf.induction with
  | h p ih =>
    by_cases earlier : ∃ z, z < p ∧ ∃ l, atStage z l
    · obtain ⟨z,lt,hz⟩ := earlier
      exact ih z lt hz
    exact ⟨p,init,fun z lt hz => earlier ⟨z,lt,hz⟩⟩

include he hang early

theorem reaches [DecidableEq R] (tri : ∀ x y : A, x < y ∨ x = y ∨ y < x)
    (member : group t)
    (endAt : (∀ e, G.thOf e = some t → D e) →
      ∃ s, Run (P.env t) (P.env t).start (runs t) s ∧ Exited (P.env t) s)
    (need : Required P runs pos t p) :
    ∃ i, i < (runs t).length ∧ pos t i = p ∧
      ((∀ e, G.thOf e = some t → D e) ∨ i+1 < (runs t).length ∨
        ∃ a j x, G.WaitsAt D a ∧ G.ev a = .own t (t,i) j x) := by
  by_cases w : ∃ b, G.WaitsAt D b ∧ G.thOf b = some t
  · obtain ⟨b,hb,th⟩ := w
    obtain ⟨u,_,j,x,ev⟩ := hb.thread
    simp [Exec.thOf,ev] at th
    subst u
    obtain ⟨i,_,_,rfl,_,_⟩ := he.upTo.own_at ev
    have hi := he.upTo.own_lt ev
    rcases tri (pos t i) p with lt | eq | gt
    · exact (early hb ev member (.inl lt)).elim
    · exact ⟨i,hi,eq,.inr (.inr ⟨b,j,x,hb,ev⟩)⟩
    obtain ⟨l,lt,atP⟩ := need.1 hi gt
    exact ⟨l,lt.trans hi,atP,.inr (.inl (by omega))⟩
  have done := hang.done_if_no_wait (t := t) (fun _ hb ht => w ⟨_,hb,ht⟩)
  obtain ⟨s,run,exit⟩ := endAt done
  obtain ⟨i,hi,eq⟩ := need.2 run exit
  exact ⟨i,hi,eq,.inl done⟩

include mono in
theorem before {b x} (member : group t)
    (ev : G.ev b = .own t (t,n) j x) (eq : pos t n = p) (le : j ≤ k) :
    ∀ a, G.po a b → D a := by
  intro a po
  have earlier {q} (hq : G.WaitsAt D q) (pre : G.po q b) : False := by
    obtain ⟨u,r,l,o,hit⟩ := hq.thread
    obtain ⟨i,_,_,rfl,_,_⟩ := he.upTo.own_at hit
    obtain ⟨rfl,order⟩ := he.upTo.po_at pre hit ev
    apply early hq hit member
    rcases order with lt | ⟨rfl,lt⟩
    · exact .inl (eq ▸ mono _ i n (he.upTo.own_lt ev) lt)
    exact .inr ⟨eq,lt.trans_le le⟩
  by_contra nd
  obtain ⟨q,hq,rfl | lt⟩ := hang.2.2.2.1 a (by obtain ⟨_,_,_,_,_,_,_,h,_⟩ := po; exact ⟨_,_,_,_,h⟩) nd
  · exact earlier hq po
  exact earlier hq (he.upTo.po_trans lt po)

include mono in
theorem done {a x} (member : group t)
    (ev : G.ev a = .own t (t,n) j x) (eq : pos t n = p) (le : j ≤ k) (free : ¬G.blocks a) : D a := by
  by_contra nd
  obtain ⟨q,hq,rfl | lt⟩ := hang.2.2.2.1 a ⟨_,_,_,_,ev⟩ nd
  · exact free hq.2.1
  exact hq.1 (before he hang early mono member ev eq le q lt)

end Earliest

end Lachesis.Flow

/-! ## A failed rendezvous is never an exit -/

namespace Lachesis.Flow

variable {L : Type} {e : Env Nat L} {s s' : State} {r : StepOut L}

private theorem meet_here {i x ord mt rest ok} {out : Option State}
    (h : meetStep e s i x ord mt rest out ok = some (r,s'))
    (live : ∀ u ∈ out, u.fault = false) (fault : s'.fault = true) : s'.pc = s.pc := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> obtain ⟨_,rfl⟩ := Prod.mk.inj h
  · cases out with
    | none => rfl
    | some st =>
      exact (Bool.false_ne_true ((live st rfl).symm.trans fault)).elim
  · rfl

private theorem issued_here {i x mt op u st}
    (h : tcIssue e s i x mt op u st = some (r,s')) (ok : st.fault = false)
    (fault : s'.fault = true) : s'.pc = s.pc := by
  rcases tcIssue_cases h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · exact (Bool.false_ne_true (ok.symm.trans fault)).elim
  · rfl

private theorem alloc_here {i x mt rest after}
    (h : tcStep e s i x mt rest after = some (r,s')) (ok : s.fault = false)
    (fault : s'.fault = true) : s'.pc = s.pc := by
  obtain ⟨_,_,⟨_,_,rfl⟩ | ⟨_,_,rfl⟩⟩ := tcStep_cases h
  · exact (Bool.false_ne_true (ok.symm.trans fault)).elim
  · rfl

variable [DecidableEq L]

set_option maxHeartbeats 1200000 in
theorem exit_live (hv : Valid e s r s') (exit : Exited e s') : s'.fault = false := by
  by_contra! h
  have fault : s'.fault = true := by simpa using h
  obtain ⟨g,i,x,ins,hi,mask,hm,_⟩ := Warp.step_fault hv fault
  obtain ⟨live,g',i',hi',facts⟩ := Warp.stepFacts hv
  rw [hi] at hi'
  cases hi'
  obtain ⟨z,ht⟩ := took hi (facts.meet _ _ _ hm).2.1 live hv
  suffices pc : s'.pc = s.pc by simp [Exited,pc,hi] at exit
  cases i <;> try contradiction
  case cpFenceProxy =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at ht
    obtain ⟨_,_,_,_,⟨r0,s0⟩,hm',_,_,ht⟩ := ht
    obtain rfl : s0 = s' := by
      split at ht
      · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ht
        obtain ⟨_,_,_,_,_,_,_,h⟩ := ht
        exact h
      · simp only [Option.pure_def,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at ht
        exact ht.2
    exact meet_here hm' (by simp [live]) fault
  case' bar => cases ‹BarForm _› <;> simp only [Instr.step,Option.bind_eq_bind,Option.pure_def,Option.bind_some] at ht
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at ht
    try cases_type* And Exists
    first
      | exact alloc_here ‹_› live fault
      | refine issued_here ‹_› ?_ fault
      | refine meet_here ‹_› ?_ fault
  all_goals try split
  all_goals simp [live]

theorem Tape.until_exit {rs : List (StepOut L)} (x : Tape e rs) (h : Exited e (x.st rs.length)) :
    (x.st rs.length).fault = false := by
  cases he : rs.length with
  | zero => rw [x.start]; rfl
  | succ k =>
    rw [he] at h
    exact exit_live (x.step (List.getElem?_eq_getElem (show k < rs.length by omega))) h

omit [DecidableEq L] in
/-- An execution chooses records. For the same records choose an exiting
tape whenever one exists. No determinacy of final registers is needed. -/
theorem prefer_exit {rs : List (StepOut L)}
    (run : ∃ s, Run e e.start rs s) :
    ∃ x : Tape e rs, (∃ s, Run e e.start rs s ∧ Exited e s) → Exited e (x.st rs.length) := by
  by_cases done : ∃ s, Run e e.start rs s ∧ Exited e s
  · obtain ⟨s,hr,hx⟩ := done
    obtain ⟨x,e⟩ := of_run hr
    exact ⟨x,fun _ => e.symm ▸ hx⟩
  obtain ⟨_,hr⟩ := run
  obtain ⟨x,_⟩ := of_run hr
  exact ⟨x,fun h => (done h).elim⟩

end Lachesis.Flow

/-!
## The warp's initial arrivals

The first pending visit to a meeting brings every participant. If
the record failed before it could arrive, it would be the last record,
with no pending event in it and no exit.
-/

namespace Lachesis.Flow.Earliest

open Front Warp Prog

variable {A E : Type} [LT A] {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {D : E → Prop} {p : A} {k : Nat}
  {pos : Fin ℓ.nctas × Fin ℓ.nthreads → Nat → A}
  {group : Fin ℓ.nctas × Fin ℓ.nthreads → Prop}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {word : Loc}

theorem arrived (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (hang : G.HangAt D)
    (unfenced : ∀ g a b, (g, Instr.cpFenceProxy a b) ∉ d.body) (early : Earliest G D pos group p k)
    (mono : ∀ t i j, j < (runs t).length → i < j → pos t i < pos t j)
    (tri : ∀ x y : A, x < y ∨ x = y ∨ y < x)
    (member : group t) (stage : 0 < k)
    (endAt : (∀ e, G.thOf e = some t → D e) →
      ∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s ∧ Exited ((ℓ.prog d).env t) s)
    (need : Required (ℓ.prog d) runs pos t p)
    (visit : ∀ i, i < (runs t).length → pos t i = p → Visit (runs t) i word) :
    (∃ i, i < (runs t).length ∧ pos t i = p) ∧ Early G D t word := by
  obtain ⟨i,hi,atP,last⟩ := early.reaches he hang tri member endAt need
  refine ⟨⟨i,hi,atP⟩,?_⟩
  obtain ⟨x,prefer⟩ := prefer_exit (hr.1 t)
  obtain ⟨r,rec,o,ins,met⟩ := visit i hi atP
  have plain : ¬∃ g a b, ((ℓ.prog d).env t).code[(x.st i).pc]? = some (g,.cpFenceProxy a b) :=
    fun ⟨_,_,_,h⟩ => unfenced _ _ _ (List.mem_of_getElem? h)
  rcases arrival_or_fault (x.step rec) met with ⟨l,le,sm,v,arr⟩ | ⟨fault,ne,empty⟩
  · replace le := le.resolve_right plain
    obtain ⟨a,ev⟩ := he.own_event (show ownAt runs t i l 1 =
      some (.acc ⟨[word],.rmw sm .rendezvousArrive none v⟩) by simpa [ownAt,rec] using arr)
    exact ⟨_,_,_,_,_,early.done he hang mono member ev atP (by omega)
      (by simp [Exec.blocks,Exec.acc?,ev,Op.blocks]),le,ev⟩
  replace empty := empty.resolve_left plain
  rcases last with done | lt | ⟨b,j,y,hb,ev⟩
  · rw [x.fault_last (by omega) fault] at ne
    exact (ne (prefer (endAt done))).elim
  · exact (Bool.false_ne_true ((x.fault_free lt).symm.trans fault)).elim
  have blocks := hb.2.1
  cases y <;> try simp [Exec.blocks,Exec.acc?,ev] at blocks
  obtain ⟨_,n,r',eq,rec',acc⟩ := he.upTo.own_at ev
  cases eq
  rw [rec] at rec'
  cases rec'
  exact (empty j n _ acc).elim

end Lachesis.Flow.Earliest

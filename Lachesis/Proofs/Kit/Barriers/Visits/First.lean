import Proofs.Kit.Barriers.Visits.Meeting

/-! # Which executed steps can report a wait, and where their guards agree -/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

variable {L : Type} {e f : Env Nat L} {s t : State} {inp inp' : Inputs}
  {g : Guard Nat} {z : Instr Nat} {ps : List Pulse} {w : LocalWord} {b : Option Bool}

theorem waiting_line (h : reports e inp s z = some ps) (hit : .wait w b ∈ ps) :
    (∃ d a q hint, z = .waitLoop .acquire .cta d a .parity q [] d false hint ∧ ∃ n, w = .mb n) ∨
    (∃ a n, z = .bar a n .sync ∧ ∃ id, w = .bar id) := by
  obtain ⟨u,hu,he⟩ := Option.bind_eq_some_iff.mp h
  have hr : u.report ≠ none := by
    intro eq
    simp [Uses.observe,eq] at he
    subst ps
    contradiction
  revert h
  apply cases_report hu hr (goal := fun z => reports e inp s z = some ps →
    (∃ d a q hint, z = .waitLoop .acquire .cta d a .parity q [] d false hint ∧ ∃ n, w = .mb n) ∨
    (∃ a n, z = .bar a n .sync ∧ ∃ id, w = .bar id))
  · intro a mb run
    simp only [reports,uses,Option.bind_eq_bind,Option.bind_some,Uses.observe,
      onAddress,Option.bind_eq_some_iff] at run
    obtain ⟨ns,hn,h⟩ := run
    obtain ⟨v,_,rfl⟩ := Warp.mapM_one hn
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h; cases eq
    simp at hit
  · rintro _ d a k tx (rfl|rfl) run <;>
      simp only [reports,uses,port,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Uses.observe,
        arrival,onAddress,Option.bind_eq_some_iff] at run
    all_goals
      obtain ⟨ns,hn,h⟩ := run
      obtain ⟨x,y,t,_,_,_,rfl⟩ := Warp.mapM_three hn
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h; cases eq
      simp at hit
  · intro a n run
    simp only [reports,uses,port,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Uses.observe,
      onAddress,Option.bind_eq_some_iff] at run
    obtain ⟨ns,hn,h⟩ := run
    obtain ⟨x,y,_,_,rfl⟩ := Warp.mapM_two hn
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h; cases eq
    simp at hit
  · intro d a q hint run
    simp only [reports,uses,port,ite_true,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Uses.observe,onAddress] at run
    obtain ⟨ns,hn,h⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨x,y,_,_,rfl⟩ := Warp.mapM_two hn
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨_,_,_,_,rfl⟩ := h
    simp at hit
    exact .inl ⟨d,a,q,hint,rfl,_,hit.1⟩
  · intro a n wait run
    cases wait <;> simp only [reports,uses,port,Option.bind_eq_bind,Option.bind_some,Option.bind_none,
      Option.pure_def,Uses.observe] at run
    all_goals try contradiction
    all_goals
      obtain ⟨ns,hn,h⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨x,y,_,_,rfl⟩ := Warp.mapM_two hn
      cases h
      simp at hit
    exact .inr ⟨a,n,rfl,_,hit.1⟩
  · intro a run
    simp only [reports,uses,port,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Uses.observe,
      onAddress,Option.bind_eq_some_iff] at run
    obtain ⟨ns,hn,h⟩ := run
    obtain ⟨x,_,rfl⟩ := Warp.mapM_one hn
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h; cases eq
    simp at hit
  intro dst a cs mb run
  simp only [reports,uses,port,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Uses.observe,onAddress,List.getElem?_cons_succ,List.getElem?_cons_zero] at run
  obtain ⟨ns,hn,h⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨x,y,_,_,rfl⟩ := Warp.mapM_two hn
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨_,_,_,_,rfl⟩ := h
  simp at hit

theorem signal_of_observe {p : Pulse} (h : observe e inp s = some ps) (hit : p ∈ ps)
    (line : e.code[s.pc]? = some (g,z)) :
    g.eval e s = some true ∧ reports e inp s z = some ps := by
  simp only [observe,line,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
  obtain ⟨v,hv,h⟩ := h
  cases v with
  | false => cases h; contradiction
  | true =>
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨hv,Option.bind_eq_some_iff.mpr ⟨u,hu,Option.eq_some_of_filter_eq_some h⟩⟩

def Mailbox.consistent (C : Warp.Cert) (p : Nat) : Line → Bool
  | (g,.waitLoop _ _ _ a _ q ..) => C.cv p && C.guardU g && C.srcU a && C.srcU q
  | _ => true

end Lachesis.Flow.Barriers

/-!
## Two sorts of phase waits

Identify a wait and its stage in a real step. A fault with no
accesses counts as neither. At a successful meeting the named
barrier comes after its own rendezvous.
-/

namespace Lachesis.Flow.Barriers

open Prog Front Warp

inductive ReadsPhase : Instr Nat → Nat → Prop where
  | parity {d a q hint} : ReadsPhase (.waitLoop .acquire .cta d a .parity q [] d false hint) 1
  | sync {a n} : ReadsPhase (.bar a n .sync) 3

def AccessOrLive {L : Type} (r : StepOut L) (s : State) :=
  s.fault = false ∨ ∃ k j : Nat, ∃ a, (r.own[k]?).bind (·[j]?) = some (.acc a)

structure ReadSlot {L : Type} (r : StepOut L) (k : Nat) : Prop where
  hit : ∃ l s c y, (r.own[k]?).bind (·[0]?) = some (.acc ⟨l,.read s (.wait c) y⟩) ∧ phaseTest c
  unique : ∀ {a j : Nat} {l s c y},
    (r.own[a]?).bind (·[j]?) = some (.acc ⟨l,.read s (.wait c) y⟩) → phaseTest c →
    a = k ∧ (∀ bit, c = .parity bit → k = 1)

theorem ReadsPhase.slot {L : Type} {e : Env Nat L} {r : StepOut L}
    {s s' : State} {z : Instr Nat} {k : Nat}
    (read : ReadsPhase z k) (ht : Took e s z r s') (ok : AccessOrLive r s') :
    ReadSlot r k := by
  cases read with
  | parity =>
    obtain ⟨⟨v,w⟩,hm⟩ := ht
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hm
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := hm
    refine ⟨⟨_,_,_,_,rfl,trivial⟩,?_⟩
    rintro (_|_|k) (_|j) fp sem c y hit test <;> simp at hit ⊢
  | sync =>
    obtain ⟨⟨mt,u,v⟩,hm⟩ := ht
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.bind_some] at hm
    obtain ⟨id,_,n,_,c,_,hm⟩ := hm
    simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hm
    obtain ⟨_,_,_,_,_,_,hm⟩ := hm
    split at hm <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm
    case isFalse =>
      rcases ok with h | ⟨(_|k),(_|j),a,hit⟩ <;> simp_all [meetEv]
    refine ⟨⟨_,_,_,_,rfl,trivial⟩,?_⟩
    rintro (_|_|_|_|k) (_|_|j) fp sem c y hit test <;>
      simp [syncEvs,meetEv,barEvs] at hit ⊢
    all_goals obtain ⟨_,_,rfl,_⟩ := hit; simp [phaseTest] at test ⊢

end Lachesis.Flow.Barriers

/-!
## Recover the guard, PC and stage at a real wait

Every phase test inside the cut occurs among the contacts of
the actual tape. The two guard checks cover the two possible
instructions. The word and phase will come from the schedule.
-/

namespace Lachesis.Flow.Barriers

open Prog Front Warp

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {D : E → Prop}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {C : Cert} {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j k m : Nat} {x : Ev Loc} {b : E}

def WaitGuards (C : Cert) (d : KDecoded) :=
  ∀ {p g z k}, d.body[p]? = some (g,z) → ReadsPhase z k → C.cv p ∧ C.guardU g

theorem waitGuards (checked : Meetings C d)
    (loops : d.body.zipIdx.all fun (z,p) => Mailbox.consistent C p z) : WaitGuards C d := by
  intro p g z k line read
  cases read with
  | parity =>
    have good := List.all_eq_true.mp loops _ (List.mk_mem_zipIdx_iff_getElem?.mpr line)
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).1
      |> Bool.and_eq_true_iff.mp
  | sync => exact checked line rfl

theorem reading {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
    {x : Tape e rs} {inp : Barriers.Inputs} {word bit m} {g : Guard Nat} {z : Instr Nat}
    (rec : (i,.wait word bit) ∈ contacts x inp 0 m)
    (line : e.code[(x.st i).pc]? = some (g,z)) :
    Guard.eval e (x.st i) g = some true ∧ ∃ k, ReadsPhase z k := by
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp rec
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have wait := (List.mem_filter.mp hp).1
  cases obs : observe e inp (x.st j) with
  | none => simp [obs] at wait
  | some ps =>
    rw [obs,Option.getD_some] at wait
    obtain ⟨guard,run⟩ := signal_of_observe obs wait line
    refine ⟨guard,?_⟩
    rcases waiting_line run wait with ⟨_,_,_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩
    · exact ⟨_,.parity⟩
    exact ⟨_,.sync⟩

def LocatedWait (C : Cert) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (t : Fin ℓ.nctas × Fin ℓ.nthreads) (i k : Nat) (o : Cond) :=
  C.cv ((tape t).st i).pc ∧ (∀ bit, o = .parity bit → k = 1) ∧
    ∃ g z, d.body[((tape t).st i).pc]? = some (g,z) ∧
      Guard.eval ((ℓ.prog d).env t) ((tape t).st i) g = some true ∧ C.guardU g ∧ ReadsPhase z k

def WaitSites (C : Cert) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat) :=
  ∀ {t i k b fp s o y}, i < stop t → G.ev b = .own t (t,i) k (.acc ⟨fp,.read s (.wait o) y⟩) →
    phaseTest o → LocatedWait C tape t i k o

theorem Report.locations {E' : Type} {f : Report (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
    {name : E' → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
    {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E'}
    (he : (ℓ.prog d).Executes runs G) (hf : f.Valid runs name H)
    (same : f.limit = stop) (checked : WaitGuards C d)
    (marks : ∀ t, ∃ inp n, f.marks t = contacts (tape t) inp 0 n) :
    WaitSites C tape G stop := by
  intro t i k b fp s o y bound ev test
  obtain ⟨_,j,r,eq,atI,hit⟩ := he.upTo.own_at ev
  cases eq
  rw [←same] at bound
  have lt := bound.trans_le (hf.bound t)
  obtain ⟨_,_,_,w,u,mark⟩ := (hf.emits _ _ _ atI bound).waits hit test
  have mem : (i,.wait w u) ∈ f.marks t := Report.mem.mpr ⟨bound,List.mem_filter.mpr ⟨mark,rfl⟩⟩
  obtain ⟨inp,n,eq⟩ := marks t
  rw [eq] at mem
  have valid := (tape t).step atI
  obtain ⟨live,g,z,line,_⟩ := stepFacts valid
  obtain ⟨on_,l,kind⟩ := reading mem line
  have slot := kind.slot (took line on_ live valid) (.inr ⟨_,_,_,hit⟩)
  obtain ⟨rfl,parity⟩ := slot.unique hit test
  obtain ⟨cv,guard⟩ := checked line kind
  exact ⟨cv,parity,_,_,line,on_,guard,kind⟩

end Lachesis.Flow.Barriers

/-!
## Matching phase waits through the earliest blocked position

When both steps have a successor, the peer cannot fault. At the
earliest pending position use the warp's progress condition on the
full execution. The peer exits, continues or has a real pending
access in that very record.
-/

namespace Lachesis.Flow.Barriers

open Prog Front Warp

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {D : E → Prop}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {C : Cert} {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j k m : Nat} {x : Ev Loc} {b : E}

def PairsAt (C : Cert) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat)
    (t u : Fin ℓ.nctas × Fin ℓ.nthreads) (i j : Nat) :=
  i < stop t ∧ j < stop u ∧ positions C tape t i = positions C tape u j

namespace Aligned
variable (A : Aligned G D C tape stop)
include A

theorem access (ev : G.ev b = .own t (t,i) k x)
    (early : Earliest G D (positions C tape) (InWarp (ℓ := ℓ) t.1 (t.2.val/32)) (positions C tape t i) k)
    (cta : u.1 = t.1) (warp : u.2.val/32 = t.2.val/32)
    (lt : j < (runs u).length) (eq : positions C tape u j = positions C tape t i) :
    AccessOrLive (runs u)[j] ((tape u).st (j+1)) := by
  have need := required lt eq
  have exit := A.endAt ev cta
  obtain ⟨l,_,other,last⟩ := early.reaches A.full A.hang lt_trichotomy ⟨cta,warp⟩ exit need
  have same : l = j := (C.monotone (tape u)).injective (other.trans eq.symm)
  subst l
  by_cases continues : j+1 < (runs u).length
  · exact .inl ((tape u).fault_free continues)
  rcases last with done|later|⟨a,r,y,wait,hit⟩
  · left
    have final := (tape u).until_exit (A.finished ev cta done)
    rwa [show j+1 = (runs u).length by omega]
  · contradiction
  have block := wait.2.1
  cases y <;> try simp [Exec.blocks,Exec.acc?,hit] at block
  obtain ⟨_,n,rec,eq',atJ,stage⟩ := A.full.upTo.own_at hit
  cases eq'
  rw [List.getElem?_eq_getElem lt] at atJ
  cases atJ
  exact .inr ⟨_,_,_,stage⟩

theorem atWait {o} (site : LocatedWait C tape t i k o)
    (cta : u.1 = t.1) (warp : u.2.val/32 = t.2.val/32)
    (same : PairsAt C tape stop t u i j)
    (ok : AccessOrLive ((runs u).get ⟨j,same.2.1.trans_le (A.match_.bound u)⟩) ((tape u).st (j+1))) :
    ∃ a y, AtPhase G u j a ∧ G.ev a = .own u (u,j) k y := by
  obtain ⟨cv,_,g,z,line,on_,guard,kind⟩ := site
  obtain ⟨hi,hj,eq⟩ := same
  obtain ⟨pc,_,bits⟩ := A.match_.matched cta.symm warp.symm hi hj cv eq.symm
  have lt := hj.trans_le (A.match_.bound u)
  have atJ := List.getElem?_eq_getElem lt
  rw [pc] at line
  have run := took (e := (ℓ.prog d).env u) line ((guard_eq bits guard).symm.trans on_)
    ((tape u).fault_free lt) ((tape u).step atJ)
  obtain ⟨l,s,c,y,hit,test⟩ := (kind.slot run ok).hit
  obtain ⟨a,h⟩ := A.full.own_event (show ownAt runs u j k 0 =
    some (.acc ⟨l,.read s (.wait c) y⟩) by rw [ownAt,atJ,Option.bind_some]; exact hit)
  exact ⟨_,_,⟨_,_,_,_,_,h,test⟩,h⟩

variable (sites : WaitSites C tape G stop)
include sites

theorem matching (cta : u.1 = t.1) (warp : u.2.val/32 = t.2.val/32) :
    Matches G t u (PairsAt C tape stop t u) := by
  rintro i j k b ⟨hi,hj,same⟩ before ⟨_,_,_,_,_,ev,phase⟩
  have atI := sites (before.trans hi) ev phase
  obtain ⟨l,hl,eq⟩ := Cert.previous (y := tape u) (j := j) atI.1
    ((C.monotone (tape t) before).trans_eq same)
  have pair : PairsAt C tape stop t u k l := ⟨before.trans hi,hl.trans hj,eq.symm⟩
  obtain ⟨a,_,atA,_⟩ := A.atWait atI cta warp pair
    (.inl ((tape u).fault_free (lt_of_le_of_lt hl (hj.trans_le (A.match_.bound u)))))
  exact ⟨_,a,hl,atA,pair⟩

theorem backward (cta : u.1 = t.1) (warp : u.2.val/32 = t.2.val/32) :
    Matches G u t (flip (PairsAt C tape stop t u)) := by
  rintro i j k b ⟨hj,hi,same⟩ before ev
  obtain ⟨l,a,hl,atA,hk,hl',eq⟩ :=
    A.matching sites cta.symm warp.symm ⟨hi,hj,same.symm⟩ before ev
  exact ⟨l,a,hl,atA,hl',hk,eq.symm⟩

end Aligned

end Lachesis.Flow.Barriers

/-!
## Earliest phase wait at a convergent position

The progress proof can now consume the locally recovered waits.
Only an elected post which can be the final contribution needs a
link to a later rendezvous.
-/

namespace Lachesis.Flow.Barriers

open Prog Front Warp

variable {ℓ : KLaunch} {d : KDecoded} {E : Type}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {D : E → Prop}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {C : Cert} {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j k m : Nat} {x : Ev Loc} {b : E}

variable {Q : Type} {s : Description Q} {v : String} {finish : Q}
  {h : Blocks s d ℓ v finish} {win : Nat → Nat → Fin 32}
  {code : Fin ℓ.nctas → EventList}
  {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {e // D e}}
  {c : Fin ℓ.nctas} {r n : Nat}

open Exec.Protocol

theorem Aligned.first (A : Aligned G D C tape stop) (sites : WaitSites C tape G stop)
    (hr : r < s.crew.roles) (hi : i < s.crew.size r) (hb : G.WaitsAt D b)
    (phase : AtPhase G (h.thread c r i) n b)
    (ev : G.ev b = .own (h.thread c r i) (h.thread c r i,n) k x)
    (early : Earliest G D (positions C tape) (InWarp (ℓ := ℓ) c r) (positions C tape (h.thread c r i) n) k)
    (held : ∀ j, j < s.crew.size r → ∀ m, PairsAt C tape stop (h.thread c r i) (h.thread c r j) n m →
      Held G H s.crew (code c) (Blocks.wins (ℓ := ℓ) win c) (LocalWord.fp v c) r i b (h.thread c r j) m) :
    First G H (h.thread c) s.crew (code c) (Blocks.wins (ℓ := ℓ) win c) (LocalWord.fp v c) r := by
  refine ⟨i,n,b,hi,hb,phase,?_⟩
  intro j hj
  let t := h.thread c r i
  let u := h.thread c r j
  have cta : u.1 = t.1 := rfl
  have ai : t.2.val/32 = r := (h.coords c hr hi).1
  have bj : u.2.val/32 = r := (h.coords c hr hj).1
  have warp := bj.trans ai.symm
  have edge : Earliest G D (positions C tape) (InWarp (ℓ := ℓ) t.1 (t.2.val/32))
      (positions C tape t n) k := by rw [ai]; exact early
  have lt := A.before hb ev
  obtain ⟨l,fp,s,o,y,hit,test⟩ := phase
  cases ev.symm.trans hit
  have loc := sites lt hit test
  obtain ⟨m,hm,eq⟩ := A.reaches hb hit edge loc.1 cta warp
  have pair : PairsAt C tape stop t u n m := ⟨lt,hm,eq.symm⟩
  obtain ⟨a,y,atA,ey⟩ := A.atWait loc cta warp pair
    (A.access hit edge cta warp (hm.trans_le (A.match_.bound u)) eq)
  exact ⟨m,a,atA,early.before A.full A.hang (ordered C tape) ⟨rfl,bj⟩ ey eq le_rfl,
    held _ hj _ pair,_,A.matching sites cta warp,A.backward sites cta warp,pair⟩

end Lachesis.Flow.Barriers

import Proofs.Router.Trace
import Proofs.Router.Waits
import Proofs.Kit.Flow.Tape

/-!
# Following an actual run to a disputed record

The path proof rules out three possible counterexamples, with the same
argument on the decoded instructions. A run could stop without a valid
continuation or the required memory records. A lane in a proposed stall
could fail to reach its next wait. Or a lane could be the first to send
a bad operand at a warp meeting. The last case uses induction on the
meeting number across the lanes of a warp.

`active i m` means the dispute has not been settled at record i after m
meetings. At such a cut a verified continuation forces another step.
Verifying an operand settles a dispute there, so if we continue past
the meeting we have all its suppliers, even on the done part of a stall.
The constructors of these counterexamples are proved separately from
the path proof.
-/

namespace Lachesis.Router

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded}

def Ordinary (r : StepOut Loc) : Prop :=
  (∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → a.op.blocks = false) ∧
  ∀ st ∈ r.own, ∀ l o ins, Ev.meet l o ins ∉ st

def Progress (e : Env Reg Loc) (s : State) : Prop :=
  (∃ r z, Valid e s r z) ∨ (Exited e s ∧ s.meets = rounds e.tid)

/-- The disputed prefix. The meeting argument and private index are
related to actual records. Neither is assumed to be in range at the
point where it is calculated. -/
structure Challenge (ℓ : KLaunch) (d : KDecoded) where
  hc : Launch ℓ d
  hd : decodeKernelText text = .ok d
  t : Fin ℓ.nctas × Fin ℓ.nthreads
  rs : List (StepOut Loc)
  u : Nat → Offers
  tape : Tape ((ℓ.prog d).env t) rs
  active : Nat → Nat → Prop
  initial : active 0 0
  more : ∀ {i k}, active i (tape.st i).meets → i ≤ rs.length → i ≤ 800 →
    Trace t u rs i k → (∃ r z, Valid ((ℓ.prog d).env t) (tape.st i) r z) → i < rs.length
  next : ∀ {i m r}, active i m → rs[i]? = some r → Ordinary r → active (i+1) m
  param : ∀ {i m r}, active i m → rs[i]? = some r →
    Warp.ParamOk (Warp.paramVal d ℓ) ((ℓ.prog d).env t) (tape.st i) r
  privateRead : ∀ {i m p v}, active i m → Trace t u rs i 14 → p < 8 →
    rs[i]? = some ⟨[[.acc ⟨localWord t p,.read .weak .ret v⟩]],[]⟩ →
    ∃ n ≤ 287, v = .num n ∧ Stored rs i (localWord t p) n
  instanceAt : ∀ {i m : Nat} {r : StepOut Loc} {o ins}, rs[i]? = some r →
    Warp.MeetR r (Loc.meet t.1 (t.2.val/32) m) o ins →
    ins = u m ∧ u m (((ℓ.prog d).env t).lane) = some o
  failed : ∀ {i m r x ins}, active i m → rs[i]? = some r →
    r.own = [[meetEv ((ℓ.prog d).env t) (tape.st i) x ins]] →
    (tape.st i).meets = m → (tape.st (i+1)).fault = true →
    (tape.st (i+1)).pc = (tape.st i).pc →
    Sent u (t.2.val/32) m (((ℓ.prog d).env t).lane) ⟨(tape.st i).pc,x⟩ →
    MeetOk (tape.st i) ins ∧ (m = 6 → ArgOk 0 ins)
  returned : ∀ {i m r x mt}, active i m → rs[i]? = some r →
    (tape.st i).meets = m → m < rounds t.2.val →
    ((m ≠ 6 ∧ r.own = syncEvs ((ℓ.prog d).env t) (tape.st i) x false mt) ∨
     (m = 6 ∧ ∃ v w, r.own = syncEvs ((ℓ.prog d).env t) (tape.st i) x false mt ++
       barEvs (Loc.bar t.1 0) (0, none) 0 256 1 true v w)) →
    Sent u (t.2.val/32) m (((ℓ.prog d).env t).lane) ⟨(tape.st i).pc,x⟩ →
    Gathered u (t.2.val/32) m ∧ active (i+1) (m+1)

namespace Challenge

variable (y : Challenge ℓ d)

abbrev env := (ℓ.prog d).env y.t

/-- If an active lane can take every step it needs, it reaches the
actual end of its tape with all meetings and a certified memory trace.
For a disputed prefix this is a contradiction. For a complete run it
lets us reuse the very same path lemmas to determine the values. -/
def Finished : Prop :=
  y.active y.rs.length (y.tape.st y.rs.length).meets ∧
  y.rs.length ≤ 800 ∧ (∃ k, Trace y.t y.u y.rs y.rs.length k) ∧
  Exited y.env (y.tape.st y.rs.length) ∧ (y.tape.st y.rs.length).meets = rounds y.t.2.val

include y in
theorem decoded : Decoded d := Decoded.of y.hd
theorem threads : y.t.2.val < 256 := by rw [← y.hc.nthreads]; exact y.t.2.isLt
theorem cta : y.t.1.val < ℓ.grid.1 := by rw [← y.hc.nctas]; exact y.t.1.isLt
theorem window : y.env.window = 0 := by
  change (ℓ.clusters).rank y.t.1.val * PTX.ctaSharedWindow = 0
  rw [KLaunch.clusters, y.hc.cluster, Clusters.rank_one, Nat.zero_mul]

end Challenge

variable {y : Challenge ℓ d} {pc m k δ i : Nat} {s : State}

/-- A cut at a specific decoded PC, meeting number and next write number.
The last index bounds the extra steps due to back edges. -/
structure At (y : Challenge ℓ d) (pc m k δ : Nat) (s : State) : Prop where
  place : s.pc = pc
  count : s.meets = m
  clear : s.fault = false
  vote : m ≤ 5 → s.elected = none
  position : ∃ i, y.tape.st i = s ∧ i ≤ y.rs.length ∧ i ≤ pc + δ ∧ y.active i m ∧
    Trace y.t y.u y.rs i k ∧ (7 ≤ m → Passed y.t y.rs i)

theorem At.skip (h : At y pc m k δ s) {n : Nat} (hle : k ≤ n)
    (hn : ∀ j, k ≤ j → j < n → ¬Needed y.t y.u j) : At y pc m n δ s := by
  obtain ⟨a,b,c,d,i,hs,hi,hb,hx,ht,hp⟩ := h
  exact ⟨a,b,c,d,i,hs,hi,hb,hx,ht.skip hle hn,hp⟩

theorem At.relax (h : At y pc m k δ s) {ε : Nat} (hle : δ ≤ ε) : At y pc m k ε s := by
  obtain ⟨a,b,c,d,i,hs,hi,hb,hx,ht,hp⟩ := h
  exact ⟨a,b,c,d,i,hs,hi,by omega,hx,ht,hp⟩

theorem Passed.later (h : Passed y.t y.rs i) : Passed y.t y.rs (i+1) := by
  obtain ⟨j,hj,x⟩ := h
  exact ⟨j,by omega,x⟩

/-- At an active position progress implies that there is a record here.
This quantifies over every tape of the run, including silent choices. -/
theorem At.step (h : At y pc m k δ s) (hb : pc + δ ≤ 800)
    (hp : ∃ r z, Valid y.env s r z) :
    ∃ i r, y.tape.st i = s ∧ i ≤ pc + δ ∧ y.active i m ∧ Trace y.t y.u y.rs i k ∧
      (7 ≤ m → Passed y.t y.rs i) ∧ y.rs[i]? = some r ∧ Valid y.env s r (y.tape.st (i+1)) := by
  obtain ⟨i,hs,hi,hb',ha,ht,hw⟩ := h.position
  have hl := y.more (by rwa [hs,h.count]) hi (hb'.trans hb) ht (by rwa [hs])
  have he := List.getElem?_eq_getElem hl
  exact ⟨i,_,hs,hb',ha,ht,hw,he,hs ▸ y.tape.step he⟩

theorem At.start (y : Challenge ℓ d) : At y 0 0 0 0 y.env.start :=
  ⟨rfl,rfl,rfl,fun _ => rfl,0,y.tape.start,Nat.zero_le _,le_rfl,y.initial,.start,by omega⟩

end Lachesis.Router

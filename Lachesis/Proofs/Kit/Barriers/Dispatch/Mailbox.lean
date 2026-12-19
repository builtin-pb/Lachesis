import Proofs.Kit.Barriers.Program.Reach
import Proofs.Kit.Barriers.Program.Parameters
import Proofs.Kit.Barriers.Visits.Agreement

/-!
# Classify the transfers of a cancellation response

One constant response area and one ready word. The selector below
claims all plain two-element shared loads of this width as readers.
A body with other such loads needs a narrower selector and an alias
argument. It can use the individual instruction lemmas separately.
-/

namespace Lachesis.Flow.Barriers

open Front Exec.Protocol

structure Mailbox where
  offset : Nat
  full : Nat

namespace Mailbox

def targets (body : List Line) : List (Src Nat) :=
  body.filterMap fun line => match line.2 with
    | .tryCancel _ a _ => some a
    | _ => none

def questions (z : Mailbox) (base : Nat) (body : List Line) : Queries
  | .tryCancel x a _ => [(x,base+z.offset),(a,base+z.full)]
  | .ld .weak (.sp .shared) 8 [_,_] a => [(a,base+z.offset)]
  | .waitLoop _ _ _ a .. => if a ∈ targets body then [(a,base+z.full)] else []
  | _ => []

def reader (line : Line) := line.2 matches .ld .weak (.sp .shared) 8 [_,_] _

def prior (body : List Line) : Line → Bool
  | (none,.waitLoop .acquire .cta _ a ..) => (targets body).contains a
  | _ => false

def crossing : Between where
  source := reader
  via p := p matches (none,.fence (.proxy (.sp .shared)))
  dest p := p.2 matches .arrive ..

def span (v : String) (c offset len : Nat) :=
  (List.range len).map fun i => Loc.byte v (some (c,none)) (offset+i)

theorem split (v : String) (c offset : Nat) :
    span v c offset 16 = span v c offset 8 ++ span v c (offset+8) 8 := by rfl

variable {Q : Type} {s : Description Q} {d : KDecoded} {ℓ : KLaunch} {finish : Q}
  {v : String} {z : Mailbox}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {rs : List (StepOut Loc)}
  {x : Tape ((ℓ.prog d).env t) rs} {i : Nat} {a mb : Src Nat}
  {win : Nat → Nat → Fin 32}

structure Scanned (z : Mailbox) (base : Nat) {e : Env Nat Loc} {rs} (x : Tape e rs) : Prop where
  values : Observes (z.questions base e.code) x
  wait : adjacent e.code e.start.pc reader (prior e.code)
  fence : crossing.check e.code

variable (h : Blocks s d ℓ v finish)
  (ok : z.Scanned (s.crew.memberAt (ℓ := ℓ) win t).inp.base x)
include ok h

theorem issue (lt : i < rs.length)
    (line : ((ℓ.prog d).env t).code[(x.st i).pc]? =
      some (none,.tryCancel a mb true)) :
    ∃ response y, rs[i]? = some ⟨[[.issue (.tryCancel response)]],
      [[⟨span v t.1 z.offset 16,.write .weak response⟩,
        .signal (LocalWord.fp v t.1 (.mb z.full)) (.mb 0 (-16)) y]]⟩ := by
  let l := s.crew.memberAt (ℓ := ℓ) win t
  have addr := ok.values lt line a (l.inp.base+z.offset) (by simp [questions,l])
  have ready := ok.values lt line mb (l.inp.base+z.full) (by simp [questions,l])
  have take := took line rfl (x.fault_free lt) (x.step (List.getElem?_eq_getElem lt))
  have atT := h.addressed win t
  obtain ⟨y,out,fp,response,u,hy,bytes,word,rec⟩ := atT.cancellation ready take
  obtain rfl := Option.some.inj (addr.symm.trans hy)
  obtain ⟨_,_,_,⟨_,_,_,single⟩,_⟩ := h.entry win t
  have eq := (shared_bytes (c := t.1) (t := t.2) h.single single (.inr rfl) (Nat.le_add_right ..) bytes).2
  rw [eq,atT.bytes (.inr rfl) (Nat.le_add_right ..) word,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at rec
  exact ⟨response,u,(List.getElem?_eq_getElem lt).trans (congrArg some rec)⟩

theorem load {g d₁ d₂}
    (lt : i < rs.length)
    (line : ((ℓ.prog d).env t).code[(x.st i).pc]? =
      some (g,.ld .weak (.sp .shared) 8 [d₁,d₂] a))
    (takes : g.eval ((ℓ.prog d).env t) (x.st i) = some true) :
    ∃ l u lo hi, Loaded 8 l lo ∧ Loaded 8 u hi ∧
      rs[i]? = some ⟨[[.acc ⟨span v t.1 z.offset 8,.read .weak .ret l⟩,
        .acc ⟨span v t.1 (z.offset+8) 8,.read .weak .ret u⟩]],[]⟩ ∧
      x.st (i+1) = (((x.st i).set d₁ lo).set d₂ hi).adv := by
  let lane := s.crew.memberAt (ℓ := ℓ) win t
  have addr := ok.values lt line a (lane.inp.base+z.offset) (by simp [questions,lane])
  obtain ⟨cs,step⟩ := took line takes (x.fault_free lt) (x.step (List.getElem?_eq_getElem lt))
  simp only [Instr.step,loadStep,addr,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨ls,atL,⟨⟩,guard,rec,regs⟩ := step
  obtain ⟨len,values⟩ := (Option.guard_eq_some' _).mp guard
  obtain ⟨⟨l,lo⟩,⟨u,hi⟩,rfl⟩ := List.length_eq_two.mp (show cs.length = 2 from len)
  obtain ⟨_,_,_,⟨_,_,_,single⟩,_⟩ := h.entry win t
  rw [shared_elems (c := t.1) (t := t.2) h.single single (.inl rfl) (Nat.le_add_right ..) atL,
    Nat.add_sub_cancel_left] at rec
  refine ⟨l,u,lo,hi,values _ List.mem_cons_self,values _ (by exact List.mem_cons_of_mem _ List.mem_cons_self),?_,?_⟩
  · rw [List.getElem?_eq_getElem lt,← rec]
    rfl
  exact regs.symm

end Mailbox

end Lachesis.Flow.Barriers

/-! ## The acquire immediately before the read, and the fence on release -/

namespace Lachesis.Flow.Barriers.Mailbox

open Front Exec.Protocol Prog

variable {Q : Type} {s : Description Q} {d : KDecoded} {ℓ : KLaunch} {finish : Q}
  {v : String} {z : Mailbox} {g : Guard Nat}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {rs : List (StepOut Loc)}
  {x : Tape ((ℓ.prog d).env t) rs} {i j : Nat} {a : Src Nat} {d₁ d₂ : Nat}
  {win : Nat → Nat → Fin 32}

private theorem parity {L : Type} {e : Env Nat L} {s s' : State} {r : StepOut L}
    {place : LocalWord → List L} {inp : Inputs} {u d ph q body p pos hint}
    (A : Addressed e inp place)
    (addr : s.val e a = some (inp.base+u))
    (taken : Took e s (.waitLoop .acquire .cta d a ph q body p pos hint) r s') :
    ∃ bit y, (r.own[1]?).bind (·[0]?) = some
      (.acc ⟨place (.mb u),.read (.strong .acquire .cta) (.wait (.parity bit)) y⟩) := by
  obtain ⟨⟨_,y⟩,h⟩ := taken
  simp only [Instr.step,addr,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨fp,hf,_,_,_,_,_,_,_,_,rfl,_⟩ := h
  rw [A.bytes (.inl rfl) (Nat.le_add_right ..) hf,Nat.add_sub_cancel_left]
  exact ⟨_,y,rfl⟩

theorem Scanned.preceding {base : Nat} {e : Env Nat Loc} {x : Tape e rs}
    (ok : z.Scanned base x) (lt : i < rs.length)
    (line : e.code[(x.st i).pc]? = some (g,.ld .weak (.sp .shared) 8 [d₁,d₂] a)) :
    ∃ m, i = m+1 ∧ ∃ dst x0 ph q body p pos hint,
      e.code[(x.st m).pc]? = some (none,.waitLoop .acquire .cta dst x0 ph q body p pos hint) ∧
      (x.st m).val e x0 = some (base+z.full) := by
  obtain ⟨m,rfl,b,r,op,look⟩ := previous (x := x) ok.wait lt line rfl
  have kind : ∃ d a ph q body p pos hint,
      (b,r) = (none,Instr.waitLoop .acquire .cta d a ph q body p pos hint) ∧ a ∈ targets e.code := by
    simp only [prior] at look
    split at look
    · exact ⟨_,_,_,_,_,_,_,_,by assumption,List.contains_iff_mem.mp look⟩
    contradiction
  obtain ⟨dst,x0,ph,q,body,p,pos,hint,eq,src⟩ := kind
  cases eq
  exact ⟨m,rfl,_,_,_,_,_,_,_,_,op,
    ok.values (Nat.lt_of_succ_lt lt) op x0 (base+z.full) (by simp [questions,src])⟩

theorem before (h : Blocks s d ℓ v finish)
    (ok : z.Scanned (s.crew.memberAt (ℓ := ℓ) win t).inp.base x)
    (lt : i < rs.length)
    (line : ((ℓ.prog d).env t).code[(x.st i).pc]? = some (g,.ld .weak (.sp .shared) 8 [d₁,d₂] a)) :
    ∃ m bit y, i = m+1 ∧ ((rs[m]?).bind fun r => (r.own[1]?).bind (·[0]?)) =
      some (.acc ⟨LocalWord.fp v t.1 (.mb z.full),.read (.strong .acquire .cta) (.wait (.parity bit)) y⟩) := by
  obtain ⟨m,rfl,_,_,_,_,_,_,_,_,op,val⟩ := ok.preceding lt line
  have bound := Nat.lt_of_succ_lt lt
  obtain ⟨bit,y,hit⟩ := parity (h.addressed win t) val
    (took op rfl (x.fault_free bound) (x.step (List.getElem?_eq_getElem bound)))
  exact ⟨m,bit,y,rfl,by rw [List.getElem?_eq_getElem bound,Option.bind_some]; exact hit⟩

theorem after {base : Nat} (ok : z.Scanned base x)
    (line : ((ℓ.prog d).env t).code[(x.st i).pc]? = some (g,.ld .weak (.sp .shared) 8 [d₁,d₂] a))
    {b sem sp u addr k tx}
    (post : ((ℓ.prog d).env t).code[(x.st j).pc]? = some (b,.arrive sem sp u addr k tx))
    (lt : i < j) (len : j < rs.length) :
    ∃ m, i < m ∧ m < j ∧ rs[m]? = some ⟨[[.fence (.proxy (.sp .shared))]],[]⟩ := by
  obtain ⟨m,h₁,h₂,o,lookup,via⟩ := Between.sound (x := x) ok.fence line rfl post rfl lt len
  have eq : o = (none,.fence (.proxy (.sp .shared))) := by
    simp only [crossing] at via
    split at via <;> first | rfl | contradiction
  subst o
  have hm := h₂.trans len
  obtain ⟨⟨⟩,step⟩ := took lookup rfl (x.fault_free hm) (x.step (List.getElem?_eq_getElem hm))
  simp only [Instr.step,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  exact ⟨_,h₁,h₂,(List.getElem?_eq_getElem hm).trans (congrArg some step.1.symm)⟩

end Lachesis.Flow.Barriers.Mailbox

/-!
## The Boolean tested by a response reader

The nearby instructions assemble the two loaded values and test the
handle. Use the actual ALU operation and success bit from the front end.
A prefix ending before the query makes no claim about its result.
-/

namespace Lachesis.Flow.Barriers.Mailbox

open Front

def result (code : Array Line) (pc : Nat) : Nat :=
  match code[pc]? with
  | some (_,.alu _ d _) | some (_,.clcQuery d ..) => d
  | _ => 0

def asking (line : Line) := line.2 matches .tryCancel ..

def continuation : Between where
  source := asking
  via x := x matches (none,.ld .weak (.sp .shared) 8 [_,_] _)
  dest x := asking x || (x.2 matches .exit)

/-- Falling off the code must be an actual exit, so the execution
contains the event ending the thread's lifetime. -/
def exits (body : List Line) :=
  body.zipIdx.all fun (line,pc) =>
    line == (none,.exit) || Warp.Cert.bounded body.length pc line.1 line.2

def failed (code : Array Line) (pc : Nat) : Exclusion :=
  ⟨result code (pc+2),pc+3,asking⟩

def tests (body : List Line) : Bool :=
  let code := body.toArray
  continuation.check body && exits body && body.zipIdx.all fun (line,pc) =>
    match line.2 with
    | .ld .weak (.sp .shared) 8 [a,b] _ =>
      let d := result code (pc+1)
      let q := result code (pc+2)
      decide (a ≠ b) &&
        code[pc+1]? == some (none,.alu (.pack 64) d [.reg a,.reg b]) &&
        code[pc+2]? == some (none,.clcQuery q (.reg d) clcSuccess none) &&
        (failed code pc).check body
    | .tryCancel _ _ all => line.1.isNone && all
    | _ => true

variable {L : Type} {e : Env Nat L} {s s' : State} {a b d lo hi : Nat}
  {r : StepOut L}

private theorem assemble (ne : a ≠ b)
    (step : Took e ((s.set a lo).set b hi).adv (.alu (.pack 64) d [.reg a,.reg b]) r s') :
    s'.pc = s.pc+2 ∧ s'.regs d = some ((AluOp.pack 64).apply [lo,hi]) := by
  obtain ⟨n,h⟩ := step
  simp only [Instr.step,TState.val,TState.set,TState.adv,ite_eq_right ne,ite_true,
    List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,guard,_,rfl⟩ := h
  have eq : n = (AluOp.pack 64).apply [lo,hi] :=
    beq_iff_eq.mp ((Option.guard_eq_some' _).mp guard).2
  exact ⟨rfl,by simp [eq]⟩

private theorem bit {n q : Nat} (hr : s.regs d = some n)
    (step : Took e s (.clcQuery q (.reg d) clcSuccess none) r s') :
    s'.pc = s.pc+1 ∧ s'.regs q = some (n.testBit clcSuccess).toNat := by
  obtain ⟨⟨⟩,h⟩ := step
  simp only [Instr.step,TState.val,hr,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at h
  rw [← h.2]
  simp [TState.adv,TState.set]

theorem tested [DecidableEq L] {rs} {x : Tape e rs} {i j : Nat} {g src z}
    (checks : tests e.code)
    (line : e.code[(x.st i).pc]? = some (g,.ld .weak (.sp .shared) 8 [a,b] src))
    (loaded : x.st (i+1) = (((x.st i).set a lo).set b hi).adv)
    (again : e.code[(x.st j).pc]? = some z) (request : asking z) (lt : i < j) (endJ : j < rs.length) :
    ((AluOp.pack 64).apply [lo,hi]).testBit clcSuccess := by
  have atI := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checks).2 _ (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  have good : a ≠ b ∧
      e.code[(x.st i).pc+1]? = some (none,.alu (.pack 64)
        (result e.code.toArray ((x.st i).pc+1)) [.reg a,.reg b]) ∧
      e.code[(x.st i).pc+2]? = some (none,.clcQuery
        (result e.code.toArray ((x.st i).pc+2))
        (.reg (result e.code.toArray ((x.st i).pc+1))) clcSuccess none) ∧
      (failed e.code.toArray (x.st i).pc).check e.code := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq,List.getElem?_toArray,beq_iff_eq,and_assoc] using atI
  obtain ⟨ne,pack,query,no⟩ := good
  have hi₁ : i+1 < rs.length := by omega
  have pc : (x.st (i+1)).pc = (x.st i).pc+1 := by rw [loaded]; rfl
  rw [← pc] at pack
  have h1 : j ≠ i+1 := by
    rintro rfl
    cases again.symm.trans pack
    contradiction
  have run := took pack rfl (x.fault_free hi₁) (x.step (List.getElem?_eq_getElem hi₁))
  rw [pc,loaded] at run
  obtain ⟨at₂,val⟩ := assemble ne run
  have hi₂ : i+2 < rs.length := by omega
  rw [← at₂] at query
  have h2 : j ≠ i+2 := by
    rintro rfl
    cases again.symm.trans query
    contradiction
  obtain ⟨next,ok⟩ := bit val
    (took query rfl (x.fault_free hi₂) (x.step (List.getElem?_eq_getElem hi₂)))
  rw [at₂] at next ok
  cases pass : ((AluOp.pack 64).apply [lo,hi]).testBit clcSuccess with
  | true => rfl
  | false =>
    rw [pass] at ok
    exact False.elim <| Exclusion.safe (t := x) no next ok again request (by omega) endJ

/-- Every path from a request to a retry or exit reads the response. -/
theorem read_after [DecidableEq L] {rs} {x : Tape e rs} {i j : Nat} {g g' a b c z}
    (checks : tests e.code)
    (first : e.code[(x.st i).pc]? = some (g,.tryCancel a b c))
    (last : e.code[(x.st j).pc]? = some (g',z)) (dest : continuation.dest (g',z))
    (lt : i < j) (endJ : j < rs.length) :
    ∃ n l h src, i < n ∧ n < j ∧
      e.code[(x.st n).pc]? = some (none,.ld .weak (.sp .shared) 8 [l,h] src) := by
  obtain ⟨n,le,less,z,op,yes⟩ := Between.sound (x := x) (b := continuation)
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1).1 first rfl last dest lt endJ
  have kind : ∃ a b src, z = (none,.ld .weak (.sp .shared) 8 [a,b] src) := by
    simp only [continuation] at yes
    split at yes
    · exact ⟨_,_,_,rfl⟩
    contradiction
  obtain ⟨u,v,src,rfl⟩ := kind
  exact ⟨_,u,v,src,le,less,op⟩

end Lachesis.Flow.Barriers.Mailbox

/-!
## Check both winner classes without knowing the launch

All checked statements about the code refer to the single decoded
array used by the phase check. No fixed lane or election is assumed.
-/

namespace Lachesis.Flow.Barriers.Mailbox

open Front

variable {Q : Type} {s : Description Q} {ℓ : KLaunch} {d : KDecoded} {v : String} {finish : Q}
  {p : Program} {z : Mailbox} {win : Nat → Nat → Fin 32} {inp : Bool → Inputs}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads}

def check (z : Mailbox) (inp : Bool → Inputs) (d : KDecoded) (p : Program) :=
  adjacent d.body 0 reader (prior d.body) && crossing.check d.body && tests d.body &&
    [false,true].all fun w => asks (z.questions (inp w).base d.body) p (inp w) 0

def Accepted (z : Mailbox) (inp : Bool → Inputs) (d : KDecoded) : Prop :=
  ∃ p, p.code = d.body.toArray ∧ broadcasts d p ∧ z.check inp d p

theorem Accepted.tests (ok : z.Accepted inp d) : Mailbox.tests d.body := by
  obtain ⟨_,_,_,cert⟩ := ok
  simp only [check,Bool.and_eq_true] at cert
  exact cert.1.2

theorem Accepted.atLane (ok : z.Accepted inp d) (h : Blocks s d ℓ v finish)
    (hr : (ℓ.prog d).Runs runs)
    (tape : ∀ u, Tape ((ℓ.prog d).env u) (runs u))
    (el : Warp.Elections ℓ d runs (fun t => t.2.val%32 == (win t.1 (t.2.val/32)).val))
    {w} (eq : (s.crew.memberAt (ℓ := ℓ) win t).inp = inp w) :
    z.Scanned (s.crew.memberAt (ℓ := ℓ) win t).inp.base (tape t) := by
  obtain ⟨p,code,bc,cert⟩ := ok
  simp only [check,Bool.and_eq_true,List.all_eq_true] at cert
  refine ⟨h.observes hr tape el code bc ?_,cert.1.1.1,cert.1.1.2⟩
  rw [eq]
  exact cert.2 w (by cases w <;> simp)

end Lachesis.Flow.Barriers.Mailbox

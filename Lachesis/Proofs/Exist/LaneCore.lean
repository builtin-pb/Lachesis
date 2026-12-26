import Proofs.Exist.SingleLine
import Proofs.Exist.Stalls
import Proofs.Exist.Address

/-!
# A lane at a warp instruction

A lane can issue its Tensor Memory work before it meets. The instance
and the read answers of the common stages come from the schedule. After
the warp has arrived, most tails can be run without further waiting.
CTA arrivals, cluster waits and grants share words with other participants.
-/

namespace Lachesis.Exist.Lane

open Front
open Realizable.Batch (target)

variable {Th Cta Clu L R : Type} [DecidableEq L] [DecidableEq R]
  {P : Prog Th Cta Clu L R}

inductive Duty
  | immediate
  | cta (b : Fin 16) (k : Nat) (wait : Bool)
  | cluster
  | grant (k : Nat)
  deriving DecidableEq

def duty (env : Env R L) (s : TState R) (x : Nat) : Instr R → Duty
  | .bar _ n f => .cta ⟨x % 16,Nat.mod_lt _ (by decide)⟩ (((s.val env n).getD 0) % 2^32) (f != .arrive)
  | .cluWait => .cluster
  | .alloc .. => .grant ((nUnits x.unpair.1).getD 0)
  | _ => .immediate

def tick : Instr R → Nat
  | .cluWait | .cluArrive _ => 1
  | _ => 0

def check (env : Env R L) (x : Nat) (ins : Offers) : Instr R → Bool
  | .bar .. | .alloc .. | .dealloc .. | .relinquish | .tcLd .. | .tcSt .. => ArgOk x ins
  | .ldmatrix _ ds _ => env.matrixOk ds.length ins
  | .stmatrix _ _ _ xs => env.matrixOk xs.length ins
  | _ => true

def legal (env : Env R L) (s : TState R) (x : Nat) : Instr R → Prop
  | .bar _ n f => ∃ a, s.val env n = some a ∧ (env.barCount (a % 2^32) (f != .arrive)).isSome
  | .alloc .. => (nUnits x.unpair.1).isSome
  | _ => True

def rows (ys : List (List (Ev L))) := ys.map (·.filterMap ownStep)

structure Made (env : Env R L) (s : TState R) (x : Nat) (ins : Offers)
    (pre : List (List (Effect L))) (ys : List (List (Ev L))) (r : StepOut L) (z : TState R) : Prop where
  valid : Valid env s r z
  meets : ∀ l o y, Ev.meet l o y ∈ r.own.flatten ↔
    l = slotAt env s ∧ o = ⟨s.pc,x⟩ ∧ y = ins
  failed : ∀ n, Ev.issue (.tryCancel n) ∈ r.own.flatten → False
  called : Ev.launchDependents false ∉ r.own.flatten
  stages_eq : stages r = pre ++ rows ys
  own_eq : ∃ xs, xs.length = pre.length ∧ r.own = xs ++ ys

/-- What a lane is told at a meeting: its offers, the values `a` and `w` of its arrival and wait, and `f` of its own later
reads, its unit's too. -/
def answer (ins : Offers) (a w : Val) (f : Nat → Val := fun _ => .num 0) : Told :=
  ⟨fun | 0 => a | 1 => w | j + 2 => f j,fun _ => f,ins⟩

theorem answer_ins {ins a w f} : (answer ins a w f).ins = ins := rfl

theorem answer_unit {ins a w f} (h : Nat) : (answer ins a w f).unit h = f := rfl

theorem answer_own {ins a w f} (j : Nat) : (answer ins a w f).own (2 + j) = f j := by rw [Nat.add_comm]; rfl

/-- A record that meets and then has the stages `tail`: its line failed, or the thread is one meeting on. -/
def Accept (env : Env R L) (s : TState R) (i : Instr R) (x : Nat) (ins : Offers)
    (pre : List (List (Effect L))) (ord : Bool) (a w : Val) (tail : List (List (Ev L))) : Prop :=
  ∃ r z, Made env s x ins pre (syncEvs env s (lineMask env s) x ord (answer ins a w) ++ tail) r z ∧
    (r.fails = true ∨ (z.meets = s.meets + 1 ∧ z.clu = s.clu + tick i))

/-- The last read by every participant in an allocation. -/
def last (env : Env R L) (s : TState R) (v : Val) : List (Ev L) :=
  [.acc ⟨[slotAt env s], .read .weak (.wait (.reached (env.peers (lineMask env s) + 1))) v⟩]

def announce (env : Env R L) (s : TState R) (v : Val) : List (Ev L) :=
  [.acc ⟨[slotAt env s], .rmw .weak .rendezvousArrive none v⟩]

def test (l : L) (c : Cmp) (v : Val) : List (Ev L) :=
  [.acc ⟨[l], .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) v⟩]

def put (l : L) (n : Nat) : List (Ev L) :=
  [.acc ⟨[l], .write (.strong .relaxed .cluster) n⟩]

def publish (ld : List L) (b : Nat) : List (Ev L) :=
  [.acc ⟨ld, .write .weak (unitCols * b)⟩]

def mark (cs : List L) (b k : Nat) (v : Val) : List (Ev L) :=
  [.acc ⟨cs, .rmw .weak (.alloc b k) none v⟩]

/-- The grant's update of the allocators' word. The base and the value are the record's. -/
def grantWord (l : L) (b k : Nat) (v : Val) : Ev L :=
  .acc ⟨[l],.rmw .weak (.alloc b k) (some (.wait (.room k))) v⟩

/-- The even CTA's lane hands its base over: it waits until the pair's byte is empty and fills it. -/
def handed (env : Env R L) (h : Val) (n : Nat) : List (List (Ev L)) :=
  env.pair.toList.flatMap fun p => [test p.hand .eq h, put p.hand n]

/-- What the leader can pick. For each base in range that fits the state read, where one does, the address
and cells are those of the step. A pair's odd CTA is told the base. The other lanes have only the last read. -/
inductive Lead (P : Prog Th Cta Clu L R) (env : Env R L) (k : Nat)
    (use : List (List (Ev L)) → Prop) : Prop where
  | take {la ld} (alloc : env.alloc = some la) (even : env.side ≠ 1)
      (data : ∀ l ∈ ld, P.space l ≠ .res)
      (choose : ∀ b, b + k ≤ allocUnits → ∃ cs, (∀ l ∈ cs, Cell P l) ∧
        ∀ v u h : Val, ((Cond.room k).eval v = some true → v.fits b k) →
          use ([[grantWord la b k v], mark cs b k u] ++ handed env h (b+1) ++ [publish ld b]))
  | told {p ld} (pair : env.pair = some p) (odd : env.side = 1)
      (dest : ∀ l ∈ ld, P.space l ≠ .res)
      (choose : ∀ h : Val, use [test p.hand .ne h, publish ld (h.loaded 1 0 - 1), put p.hand 0])

/-- The state, including credit from previous warps, survives any
update other than a CTA arrival. The last writer may change. -/
def PreservesBar (P : Prog Th Cta Clu L R) (M N : Mem L) : Prop :=
  ∀ t b s, (M ((P.env t).bar b)).2 = .bar s → (N ((P.env t).bar b)).2 = .bar s

def Tail (P : Prog Th Cta Clu L R) (env : Env R L) (s : TState R)
    (accept : List (List (Ev L)) → Prop) : Duty → Prop
  | .immediate =>
    ∀ N : Mem L, ∃ ys, accept ys ∧ Scan P.space N (rows ys).flatten ∧
      PreservesBar P N ((rows ys).flatten.foldl Effect.advance N)
  | .cta b k wait =>
    ∀ u v, accept (barEvs (env.bar b) (k, none) 0 (target env.ctaSize k) (weight env) wait u v)
  | .cluster =>
    ∀ v, accept [[.acc ⟨[env.round (s.clu / 2)], .read (.strong .acquire .cluster)
      (.wait (.reached env.cluSize)) v⟩]]
  | .grant k =>
    if env.leads then
      (0 < k ∧ k ≤ allocUnits) ∧
      Lead P env k (fun ys => ∀ w w', accept (ys ++ [announce env s w,last env s w']))
    else ∀ w', accept [last env s w']

def Prepared (P : Prog Th Cta Clu L R) (env : Env R L) (s : TState R) (i : Instr R) (x : Nat)
    (ins : Offers) (M : Mem L) : Prop :=
  ∃ pre : List (List (Effect L)), Scan P.space M pre.flatten ∧
    (∀ l, ¬Cell P l → pre.flatten.foldl Effect.advance M l = M l) ∧
    if MeetOk s ins && check env x ins i then
      ∃ ord, ∀ a w, Tail P env s (Accept env s i x ins pre ord a w) (duty env s x i)
    else
      ∃ r z, Made env s x ins pre [[meetEv env s (lineMask env s) x ins],[.fail]] r z ∧ r.fails = true

variable {env : Env R L} {i : Instr R} {s : TState R}
  {x : Nat} {ins : Offers} {ord : Bool} {a w : Val} {ys : List (List (Ev L))} {M : Mem L}

omit [DecidableEq R] in
/-- Every tail has some stages to accept, a failed meeting's too. -/
theorem Tail.some {A : List (List (Ev L)) → Prop} {j : Duty}
    (h : Tail P env s A j) : ∃ ys, A ys := by
  cases j with
  | immediate =>
    obtain ⟨ys,hy,_⟩ := h (fun _ => ([],.leftover))
    exact ⟨ys,hy⟩
  | cta => exact ⟨_,h .leftover .leftover⟩
  | cluster => exact ⟨_,h .leftover⟩
  | grant k =>
    simp only [Tail] at h
    split at h
    · obtain ⟨⟨_,size⟩,lead⟩ := h
      cases lead with
      | take _ _ _ choose =>
        obtain ⟨_,_,make⟩ := choose 0 (by omega)
        exact ⟨_,make .leftover .leftover .leftover (by simp [Cond.eval]) .leftover .leftover⟩
      | told _ _ _ make => exact ⟨_,make .leftover .leftover .leftover⟩
    · exact ⟨_,h .leftover⟩

/-- The outcome of a rendezvous with no issue of its own. -/
def Response (env : Env R L) (s : TState R) (i : Instr R) (x : Nat)
    (ins : Offers) (ord : Bool) (a w : Val) (ys : List (List (Ev L))) : Prop :=
  if MeetOk s ins && check env x ins i then
    Accept env s i x ins [] ord a w ys
  else
    ∃ r z, Made env s x ins [] [[meetEv env s (lineMask env s) x ins],[.fail]] r z ∧ r.fails = true

theorem posted (ord : Bool)
    (h : ∀ a w, Tail P env s (Response env s i x ins ord a w) (duty env s x i)) :
    Prepared P env s i x ins M := by
  refine ⟨[],trivial,fun _ _ => rfl,?_⟩
  unfold Response at h
  split
  · rename_i yes
    simp only [yes,ite_true] at h
    exact ⟨ord,h⟩
  · rename_i no
    simp only [no] at h
    exact ((h .leftover .leftover).some).choose_spec

/-- Active line and membership-mask guards are independent of the
meeting itself and of the memory answers. -/
def Live (env : Env R L) (s : TState R) (i : Instr R) : Prop :=
  lineMask env s = i.maskAt env s ∧ ∀ told pick {r z}, Instr.step env s told pick i = some (r,z) → Valid env s r z

/-- The line's membermask has a value, which names the lane. -/
def Mask (env : Env R L) (s : TState R) (i : Instr R) : Prop :=
  ∃ m n, i.mask = some m ∧ s.val env m = some n ∧ (n % 2 ^ 32).testBit env.lane

omit [DecidableEq L] in
theorem mask_of_meet {told : Told} {pick : Pick} {s' ok r z}
    (h : meetStep env s i x ord told pick ys s' ok = some (r,z)) : Mask env s i := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
  obtain ⟨m,hm,n,hn,_,hf,_⟩ := h
  exact ⟨m,n,hm,hn,hf⟩

omit [DecidableEq L] in
/-- A thread that steps at a line which meets is one of the lanes its membermask names. -/
theorem valid_named {g : Guard R} {r z} (line : env.code[s.pc]? = some (g,i)) (on_ : g.eval env s = some true)
    (meets : i.mask ≠ none) (hv : Valid env s r z) : (lineMask env s).testBit env.lane := by
  rw [lineMask_eq line]
  unfold Valid at hv
  rw [line] at hv
  obtain ⟨told,pick,h⟩ := hv
  simp only [step,on_,Option.bind_eq_bind,Option.bind_some,ite_true] at h
  cases i <;> first
    | exact (meets rfl).elim
    | exact names_full rfl
    | (simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
       cases_type* And Exists
       exact (meetStep_read ‹_›).1)

omit [DecidableEq L] [DecidableEq R] in
theorem fullMask (h : i.mask = some (.imm full)) : Mask env s i :=
  ⟨_,full,h,rfl,full_names _⟩

def Quiet (ys : List (List (Ev L))) : Prop :=
  (∀ l o y, Ev.meet l o y ∉ ys.flatten) ∧
  (∀ n, Ev.issue (.tryCancel n) ∉ ys.flatten) ∧ Ev.launchDependents false ∉ ys.flatten

variable {f : Nat → Val} {pick : Pick}

omit [DecidableEq L] in
/-- A step that meets, read as a response: the state `s'` one meeting on, or, where there is none, the failure. -/
private theorem respond (line : Live env s i) (mask : Mask env s i) {s' : Option (TState R)}
    (eq : Instr.step env s (answer ins a w f) pick i =
      meetStep env s i x ord (answer ins a w f) pick ys s' (check env x ins i))
    (quiet : Quiet ys) (time : ∀ z, s' = some z → z.clu = s.clu + tick i) :
    Response env s i x ins ord a w (ys ++ if s'.isSome then [] else [[.fail]]) := by
  obtain ⟨m,n,hm,hn,hf⟩ := mask
  obtain ⟨here,line⟩ := line
  have e : n % 2 ^ 32 = lineMask env s := by simp [here,Instr.maskAt,hm,hn]
  rw [e] at hf
  simp only [meetStep,hm,hn,e,hf,answer_ins,Option.bind_eq_bind,Option.bind_some,guard_true,Option.pure_def] at eq
  have quiet' : Quiet (ys ++ if s'.isSome then [] else [[.fail]]) := by
    cases s' <;> simpa [Quiet] using quiet
  unfold Response
  split
  · rename_i yes
    simp only [yes,ite_true] at eq
    cases s' with
    | none =>
      refine ⟨_,_,⟨line _ _ eq,?_,?_,?_,rfl,⟨[],rfl,by simp [StepOut.fail,List.append_assoc]; rfl⟩⟩,.inl (StepOut.fail_fails _)⟩
      · intro l o y; simp [StepOut.fail,syncEvs,meetEv,slotAt,answer_ins,quiet.1]
      · intro n; simp [StepOut.fail,syncEvs,meetEv,quiet.2.1]
      · simp [StepOut.fail,syncEvs,meetEv,quiet.2.2]
    | some z =>
      simp only [Option.isSome_some,ite_true,List.append_nil,Option.getD_some] at eq ⊢
      refine ⟨_,_,⟨line _ _ eq,?_,?_,?_,rfl,⟨[],rfl,rfl⟩⟩,.inr ⟨rfl,time z rfl⟩⟩
      · intro l o y; simp [syncEvs,meetEv,slotAt,answer_ins,quiet.1]
      · intro n; simp [syncEvs,meetEv,quiet.2.1]
      · simp [syncEvs,meetEv,quiet.2.2]
  · rename_i no
    simp only [Bool.eq_false_iff.2 no,Bool.false_eq_true,ite_false] at eq
    refine ⟨_,_,⟨line _ _ eq,?_,?_,?_,rfl,⟨[],rfl,rfl⟩⟩,rfl⟩
    · simp [StepOut.fail,meetEv,slotAt]
    · simp [StepOut.fail,meetEv]
    · simp [StepOut.fail,meetEv]

omit [DecidableEq L] in
theorem reply (line : Live env s i) (mask : Mask env s i) {z : TState R}
    (eq : Instr.step env s (answer ins a w f) pick i =
      meetStep env s i x ord (answer ins a w f) pick ys (some z) (check env x ins i))
    (quiet : Quiet ys) (time : z.clu = s.clu + tick i) :
    Response env s i x ins ord a w ys := by
  simpa using respond line mask eq quiet (by rintro _ ⟨⟩; exact time)

omit [DecidableEq R] in
theorem instant {A : List (List (Ev L)) → Prop} (h : A []) :
    Tail P env s A .immediate := by
  exact fun _ => ⟨[],h,trivial,fun _ _ _ h => h⟩

/-- A lane with no stage of its own after the meeting, which may fail there. -/
theorem answered (line : Live env s i) (mask : Mask env s i) {s' : Option (TState R)}
    (eq : Instr.step env s (answer ins a w f) pick i =
      meetStep env s i x ord (answer ins a w f) pick [] s' (check env x ins i))
    (time : ∀ z, s' = some z → z.clu = s.clu + tick i) :
    Tail P env s (Response env s i x ins ord a w) .immediate := by
  have h := respond line mask eq (by simp [Quiet]) time
  cases s' with
  | none => exact fun _ => ⟨_,h,trivial,fun _ _ _ h => h⟩
  | some => exact instant h

omit [DecidableEq R] in
theorem update (A : List (List (Ev L)) → Prop) (l : L) (sem : Strength (Rd × Wr))
    (u : Upd) (no : ∀ v, u.eval (.bar v) = none)
    (use : ∀ v, A [[.acc ⟨[l],.rmw sem u none v⟩]]) : Tail P env s A .immediate := by
  intro N
  obtain ⟨v,hv,exactValue⟩ : ∃ v, Mem.Read P.space N [l] v ∧
      ∀ z, (N l).2 = .bar z → v = .bar z := by
    by_cases obj : (N l).2.obj
    · exact ⟨_,Mem.read_obj (List.mem_singleton_self _) obj,fun _ h => h⟩
    obtain ⟨v,read⟩ := Mem.read_exists P.space N [l]
    exact ⟨v,read,fun z e => (obj (by rw [e]; rfl)).elim⟩
  refine ⟨_,use v,⟨Single.okRead hv rfl rfl,trivial⟩,?_⟩
  intro t b z value
  change (N.put [l] ((u.eval v).getD v) ((P.env t).bar b)).2 = _
  by_cases eq : (P.env t).bar b = l
  · subst l
    simp [Mem.put,exactValue _ value,no]
  · simpa only [Mem.put,List.mem_singleton,ite_eq_right eq] using value

theorem writeList {d : L → Space} {V : Type} {p : Perf} {bs : List (Access L V p)} (src : V → Val)
    (h : ∀ a ∈ bs, a.op.rv? = none ∧ a.op.blocks = false) :
    Scan d M (bs.map (effect src)) := by
  induction bs generalizing M with
  | nil => trivial
  | cons a bs ih =>
    obtain ⟨rd,nb⟩ := h a (by simp)
    exact ⟨Single.okWrite rd nb,ih (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩

end Lachesis.Exist.Lane

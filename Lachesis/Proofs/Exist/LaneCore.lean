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
    l = env.meet s.meets ∧ o = ⟨s.pc,x⟩ ∧ y = ins
  failed : ∀ n, Ev.issue (.tryCancel n) ∈ r.own.flatten → False
  stages_eq : stages r = pre ++ rows ys
  own_eq : ∃ xs, xs.length = pre.length ∧ Clean xs ∧ r.own = xs ++ ys

def Accept (env : Env R L) (s : TState R) (i : Instr R) (x : Nat) (ins : Offers)
    (pre : List (List (Effect L))) (ord : Bool) (a w : Val) (tail : List (List (Ev L))) : Prop :=
  ∃ r z, Made env s x ins pre (syncEvs env s x ord (ins,a,w) ++ tail) r z ∧
    ((z.fault ∧ z.pc = s.pc) ∨ (z.meets = s.meets + 1 ∧ z.clu = s.clu + tick i))

/-- The last read by every participant in an allocation. -/
def last (env : Env R L) (s : TState R) (v : Val) : List (Ev L) :=
  [.acc ⟨[env.meet s.meets], .read .weak (.wait (.reached (env.peers + 1))) v⟩]

def announce (env : Env R L) (s : TState R) (v : Val) : List (Ev L) :=
  [.acc ⟨[env.meet s.meets], .rmw .weak .rendezvousArrive none v⟩]

def test (l : L) (c : Cmp) (n : Nat) : List (Ev L) :=
  [.acc ⟨[l], .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) (.num n)⟩]

def put (l : L) (n : Nat) : List (Ev L) :=
  [.acc ⟨[l], .write (.strong .relaxed .cluster) n⟩]

def publish (ld : List L) (b : Nat) : List (Ev L) :=
  [.acc ⟨ld, .write .weak (unitCols * b)⟩]

def mark (cs : List L) (b k : Nat) (v : Val) : List (Ev L) :=
  [.acc ⟨cs, .rmw .weak (.alloc b k) none v⟩]

/-- Which choices the leader can make. For each fitting base the address
and cells are those of the step. The other lanes have only the last read. -/
inductive Lead (P : Prog Th Cta Clu L R) (env : Env R L) (k : Nat)
    (use : List (List (Ev L)) → Prop) : Prop where
  | single {la ld} (alloc : env.alloc = some la) (pair : env.pair = none)
      (data : ∀ l ∈ ld, P.space l ≠ .res)
      (choose : ∀ b, b + k ≤ allocUnits → ∃ cs, (∀ l ∈ cs, Cell P l) ∧
        ∀ v u : Val, v.fits b k → use [[grantWord la b k v], mark cs b k u, publish ld b])
  | even {la la' ld p} (alloc : env.alloc = some la) (pair : env.pair = some p)
      (even : (env.rank env.window).any (· % 2 == 1) = false)
      (peer : p.peer la = some la') (data : ∀ l ∈ ld, P.space l ≠ .res)
      (choose : ∀ b, b + k ≤ allocUnits → ∃ cs, (∀ l ∈ cs, Cell P l) ∧
        ∀ v v' u : Val, v.fits b k → v'.fits b k →
          use [[grantWord la b k v], [grantWord la' b k v'], mark cs b k u,
            test p.hand .eq 0, put p.hand (b+1), publish ld b])
  | odd {p ld} (pair : env.pair = some p)
      (odd : (env.rank env.window).any (· % 2 == 1))
      (dest : ∀ l ∈ ld, P.space l ≠ .res)
      (choose : ∀ b, use [test p.hand .ne (b+1), publish ld b, put p.hand 0])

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
      ∃ r z, Made env s x ins pre [[meetEv env s x ins]] r z ∧ z.fault ∧ z.pc = s.pc

variable {env : Env R L} {i : Instr R} {s : TState R}
  {x : Nat} {ins : Offers} {ord : Bool} {a w : Val} {ys : List (List (Ev L))} {M : Mem L}

omit [DecidableEq R] in
/-- Even where the meeting fails its checks, the choice must pass the
operand guards. Such a choice exists for every tail. -/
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
      | single _ _ _ choose =>
        obtain ⟨_,_,make⟩ := choose 0 (by omega)
        exact ⟨_,make .leftover .leftover rfl .leftover .leftover⟩
      | even _ _ _ _ _ choose =>
        obtain ⟨_,_,make⟩ := choose 0 (by omega)
        exact ⟨_,make .leftover .leftover .leftover rfl rfl .leftover .leftover⟩
      | odd _ _ _ make => exact ⟨_,make 0 .leftover .leftover⟩
    · exact ⟨_,h .leftover⟩

/-- The outcome of a rendezvous with no issue of its own. -/
def Response (env : Env R L) (s : TState R) (i : Instr R) (x : Nat)
    (ins : Offers) (ord : Bool) (a w : Val) (ys : List (List (Ev L))) : Prop :=
  if MeetOk s ins && check env x ins i then
    Accept env s i x ins [] ord a w ys
  else
    ∃ r z, Made env s x ins [] [[meetEv env s x ins]] r z ∧ z.fault ∧ z.pc = s.pc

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
  ∀ (q : Choice i) {r z}, Instr.step env s i q = some (r,z) → Valid env s r z

def Mask (env : Env R L) (s : TState R) (i : Instr R) : Prop :=
  ∃ m n, i.mask = some m ∧ s.val env m = some n ∧ n % 2 ^ 32 = full

omit [DecidableEq L] [DecidableEq R] in
theorem mask_of_meet {mt : Meet} {s' ok r z}
    (h : meetStep env s i x ord mt ys s' ok = some (r,z)) : Mask env s i := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
  obtain ⟨m,hm,n,hn,_,hf,_⟩ := h
  exact ⟨m,n,hm,hn,hf⟩

omit [DecidableEq L] [DecidableEq R] in
theorem fullMask (h : i.mask = some (.imm full)) : Mask env s i :=
  ⟨_,full,h,rfl,by decide⟩

def Quiet (ys : List (List (Ev L))) : Prop :=
  (∀ l o y, Ev.meet l o y ∉ ys.flatten) ∧
  (∀ n, Ev.issue (.tryCancel n) ∉ ys.flatten)

omit [DecidableEq L] in
theorem reply (line : Live env s i) (mask : Mask env s i)
    (q : Choice i) {s' : Option (TState R)}
    (eq : Instr.step env s i q = meetStep env s i x ord (ins,a,w) ys s' (check env x ins i))
    (quiet : Quiet ys) (time : ∀ z, s' = some z → z.meets = s.meets ∧ z.clu = s.clu + tick i) :
    Response env s i x ins ord a w ys := by
  obtain ⟨m,n,hm,hn,hf⟩ := mask
  simp only [meetStep,hm,hn,hf,Option.bind_eq_bind,Option.bind_some,guard_true,Option.pure_def] at eq
  unfold Response
  split
  · rename_i yes
    rw [ite_eq_left yes] at eq
    refine ⟨_,_,⟨line q eq,?_,?_,rfl,⟨[],rfl,clean_nil,rfl⟩⟩,?_⟩
    · intro l o y
      simp [syncEvs,meetEv,quiet.1]
    · intro n
      simp [syncEvs,meetEv,quiet.2]
    · cases s' with
      | none => exact .inl ⟨rfl,rfl⟩
      | some z =>
        obtain ⟨hc,ht⟩ := time z rfl
        exact .inr ⟨congrArg (· + 1) hc,ht⟩
  · rename_i no
    rw [ite_eq_right no] at eq
    refine ⟨_,_,⟨line q eq,?_,?_,rfl,⟨[],rfl,clean_nil,rfl⟩⟩,rfl,rfl⟩
    · simp [meetEv]
    · simp [meetEv]

omit [DecidableEq R] in
theorem instant {A : List (List (Ev L)) → Prop} (h : A []) :
    Tail P env s A .immediate := by
  exact fun _ => ⟨[],h,trivial,fun _ _ _ h => h⟩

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

theorem elements {d : L → Space} (k : Nat) {A : Type} {xs : List A}
    (fp : A → List L) :
    ∃ ys : List (Val × Nat), ys.length = xs.length ∧ (∀ y ∈ ys, Loaded k y.1 y.2) ∧
      ∀ p ∈ xs.zip ys, Mem.Read d M (fp p.1) p.2.1 := by
  apply Single.series (xs := xs) (P := fun x (y : Val × Nat) => Mem.Read d M (fp x) y.1)
    (Q := fun y => Loaded k y.1 y.2)
  intro x _
  obtain ⟨v,hv⟩ := Mem.read_exists d M (fp x)
  obtain ⟨n,hn⟩ := Loaded.exists k v
  exact ⟨(v,n),hv,hn⟩

theorem writeList {d : L → Space} {V : Type} {p : Perf} {bs : List (Access L V p)} (src : V → Val)
    (h : ∀ a ∈ bs, a.op.rv? = none ∧ a.op.blocks = false) :
    Scan d M (bs.map (effect src)) := by
  induction bs generalizing M with
  | nil => trivial
  | cons a bs ih =>
    obtain ⟨rd,nb⟩ := h a (by simp)
    exact ⟨Single.okWrite rd nb,ih (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩

end Lachesis.Exist.Lane

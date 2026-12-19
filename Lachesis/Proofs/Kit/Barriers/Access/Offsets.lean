import Proofs.Kit.Barriers.Program.Watch
import Proofs.Kit.Barriers.Access.Physical
import Proofs.Kit.Launch

/-!
# Reserving a shared interval independently of loop decisions

Check several intervals with the same traversal. A register is needed
only where the instruction's purpose does not itself suffice. Tensor
operations must begin on a row strictly beyond the interval.
-/

namespace Lachesis.Flow.Barriers

inductive Owner | counter | response | unassigned
  deriving DecidableEq

structure Band where
  first : Nat
  stop : Nat
  owner : Owner

namespace Band

variable (z : Band)

def outside (a n : Nat) := a+n ≤ z.first || z.stop ≤ a

def permitted (k : Owner) (a n : Nat) := z.owner == k || z.outside a n

def above (a : Nat) := decide (z.stop ≤ a/128*128)

def descriptor (x : Nat) := (Desc.of x).any fun dc => z.above dc.start

def allow : Line → List Nat → Bool
  | (_, .mbInit ..),[a] | (_, .arrive ..),[a] | (_, .waitLoop ..),[a] | (_, .commit ..),[a] =>
    z.permitted .counter a 8
  | (_, .tryCancel ..),[a,b] => z.permitted .response a 16 && z.permitted .counter b 8
  | (g, .ld sem (.sp .shared) k ds a),[n] =>
    z.outside n (k*ds.length) ||
      (z.owner == .response && ((g,Instr.ld sem (.sp .shared) k ds a) matches
        (none,.ld .weak _ 8 [_,_] _)))
  | (_, .st _ (.sp .shared) k _ xs),[a] => z.outside a (k*xs.length)
  | (_, .alloc ..),[a] => z.outside a 4
  | (_, .cpBulk (.sp .shared) _ ..),[a,b] => z.above a && z.permitted .counter b 8
  | (_, .cpBulk _ (.sp .shared) ..),[a] => z.above a
  | (_, .mma _ _ _ _ none ..),[b,a] => z.descriptor b && z.descriptor a
  | (_, .mma _ _ _ _ (some _) ..),[b] => z.descriptor b
  | (_, .shfl ..),_ | _,[] => true
  | _,_ => false

def audit (zones : List Band) : Watch where
  sources i := match Watch.shared i with
    | [] => none
    | xs => some xs
  allow _ _ i xs := zones.all fun b => b.allow i xs

end Band

end Lachesis.Flow.Barriers

/-!
## Check one shared byte against the actual record

A shared address in a checked band must be used for the nominated
purpose. Initialization, parity queries and updates share a byte.
An ordinary mailbox reader must be recognizable from its instruction.
-/

namespace Lachesis.Flow.Barriers

open Front

structure Marked (ℓ : KLaunch) (d : KDecoded) (c t : Nat) where
  band : Band
  region : String
  base : Nat
  shape : d.cluster = (1,1,1)
  unpaired : d.paired = false
  single : ∃ bytes align init, (d.vars ℓ.dyn).vars.filter (·.space == .shared) =
    [⟨region,.shared,base,bytes,align,init⟩]
  home : Nat
  byte : Nat
  inside : band.first ≤ base + byte ∧ base + byte < band.stop

namespace Marked

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} (p : Marked ℓ d c t)
  {w : Win} {a b n al k : Nat} {fp : List Loc} {ls : List (List Loc)}

def loc := Loc.byte p.region (some (p.home,none)) p.byte

def counter (op : Op Empty .thread) :=
  (∃ n, op = .fresh n) ∨ (∃ s k tx ret v, op = .rmw s (.mb k tx) ret v) ∨ op.query

def Own (line : Line) (a : Access Loc Empty .thread) :=
  p.loc ∈ a.fp →
    (p.band.owner = .counter ∧ counter a.op) ∨
    (p.band.owner = .response ∧ c = p.home ∧ ∃ x y u, line = (none,.ld .weak (.sp .shared) 8 [x,y] u))

def UnitAccess (r : StepOut Loc) (a : Access Loc Nat .unit) :=
  p.loc ∈ a.fp →
    (p.band.owner = .counter ∧ ∃ k tx x, a = .signal a.fp (.mb k tx) x) ∨
    (p.band.owner = .response ∧ c = p.home ∧ ∃ x, a.op = .write .weak x ∧
      r.own = [[.issue (.tryCancel x)]])

def Fits (line : Line) (r : StepOut Loc) : Prop :=
  (∀ st ∈ r.own, ∀ b, .acc b ∈ st → p.Own line b) ∧
    ∀ u ∈ r.unit, ∀ b ∈ u, p.UnitAccess r b

variable {p}

theorem hit (hw : w = .sp .shared ∨ w = .cluster)
    (l : (ℓ.env d c t).locate w al a = some p.loc) :
    c = p.home ∧ p.band.first ≤ a ∧ a < p.band.stop := by
  obtain ⟨_,_,_,one⟩ := p.single
  obtain ⟨ge,_,eq⟩ := resolved p.shape one hw l
  simp only [loc,Loc.byte.injEq,Option.some.injEq,Prod.mk.injEq] at eq
  have := p.inside
  exact ⟨eq.2.1.1.symm,by omega,by omega⟩

theorem bytes (hw : w = .sp .shared ∨ w = .cluster)
    (found : (ℓ.env d c t).bytes w al n a = some fp) (mem : p.loc ∈ fp) :
    c = p.home ∧ ¬p.band.outside a n := by
  obtain ⟨_,_,find⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨j,hj,atJ⟩ := mapM_mem find _ mem
  obtain ⟨hc,lo,hi⟩ := hit hw atJ
  rw [List.mem_range] at hj
  exact ⟨hc,by simp [Band.outside]; omega⟩

theorem allowed {o} (permit : p.band.permitted o a n)
    (hw : w = .sp .shared ∨ w = .cluster)
    (found : (ℓ.env d c t).bytes w al n a = some fp) (mem : p.loc ∈ fp) :
    p.band.owner = o ∧ c = p.home := by
  obtain ⟨home,over⟩ := bytes hw found mem
  exact ⟨beq_iff_eq.mp ((Bool.or_eq_true _ _).mp permit |>.resolve_right over),home⟩

theorem elems (found : (ℓ.env d c t).elems (.sp .shared) k n a = some ls)
    (part : fp ∈ ls) (mem : p.loc ∈ fp) :
    c = p.home ∧ ¬p.band.outside a (k*n) := by
  obtain ⟨_,_,find⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨i,hi,atI⟩ := mapM_mem find _ part
  obtain ⟨j,hj,atJ⟩ := mapM_mem atI _ mem
  obtain ⟨hc,lo,hi'⟩ := hit (.inl rfl) atJ
  rw [List.mem_range] at hi hj
  have lt := Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul,Nat.mul_comm n] at lt
  exact ⟨hc,by simp [Band.outside]; omega⟩

theorem high (bound : p.band.above b) (le : b/128 ≤ a/128)
    (found : (ℓ.env d c t).locate (.sp .shared) al a = some p.loc) : False := by
  have := (hit (.inl rfl) found).2.2
  have : p.band.stop ≤ b/128*128 := of_decide_eq_true bound
  omega

end Marked

end Lachesis.Flow.Barriers

/-!
## Out of reach of a nonshared instruction

Replay in an environment with the entire shared space absent whenever
that leaves the instruction unchanged. Use the general step footprint
theorem in that environment. No simulation between kernels is needed.
-/

namespace Lachesis.Flow.Barriers.Marked

open Front Warp

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {p : Marked ℓ d c t}
  {al a : Nat} {sp : Space} {s s' : State} {i : Instr Nat} {r : StepOut Loc} {g : Guard Nat}

private theorem off (v : Vars) (ne : sp ≠ .shared) :
    v.locate c t sp al a ≠ some p.loc := by
  intro hit
  obtain ⟨x,hx,e⟩ := List.exists_of_findSome?_eq_some hit
  have space := beq_iff_eq.mp (List.mem_filter.mp hx).2
  split at e
  · rw [space] at e
    cases sp <;> simp [loc] at e ne
  cases e

theorem nonshared (ne : sp ≠ .shared) :
    (ℓ.env d c t).locate (.sp sp) al a ≠ some p.loc := by
  intro hit
  change ℓ.locate d c t (.sp sp) al a = some p.loc at hit
  have alloc : ℓ.allocLoc al a ≠ some p.loc := by
    intro h
    obtain ⟨_, _, _, _, _, he⟩ := allocLoc_byte h
    cases he
  have miss := off (c := c) (t := t) (al := al) (a := a) (p := p) (d.vars ℓ.dyn) ne
  cases sp
  case global =>
    simp only [KLaunch.locate] at hit
    split at hit
    · cases hit; exact miss ‹_›
    exact alloc hit
  case tmem =>
    simp only [KLaunch.locate,Vars.locateIn] at hit
    split at hit <;> cases hit
  case shared => contradiction
  all_goals exact miss hit

def hidden (e : Env Nat Loc) := { e with locate := fun w =>
    match w with
    | .sp .shared | .generic | .cluster => fun _ _ => none
    | _ => e.locate w }

theorem unchanged (same : ∀ x : Lachesis.Choice i,
    Instr.step (hidden (ℓ.env d c t)) s i x = Instr.step (ℓ.env d c t) s i x)
    (ht : Took (ℓ.env d c t) s i r s') : p.Fits (g,i) r := by
  obtain ⟨x,step⟩ := ht
  have fp := instr_fp (by simp [hidden,KLaunch.env,threadEnv,p.unpaired]) ((same x).trans step)
  have miss : ∀ wr, ¬Placed (hidden (ℓ.env d c t)) i wr p.loc := by
    rintro wr (⟨w,k,n,loc,_⟩|⟨_,he⟩|⟨_,he⟩|he|he)
    · cases w with
      | sp sp =>
        by_cases eq : sp = .shared
        · subst sp; cases loc
        apply nonshared (p := p) (al := k) (a := n) eq
        cases sp <;> first | contradiction | exact loc
      | _ => cases loc
    all_goals cases he
  constructor
  · intro st hs a ha hl
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨_,_,_,_,_,_,eq,_⟩ := fp.meetAt miss (k := k) (j := j) (by rw [hk]; exact hj) hl
    cases eq
  intro u hu a ha hl
  exact (miss _ (fp.1 _ hu _ ha _ hl)).elim

end Lachesis.Flow.Barriers.Marked

/-! ## The address test justifies the footprint tag of each direct operation -/

namespace Lachesis.Flow.Barriers.Marked

open Front Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} (p : Marked ℓ d c t)
  {s s' : State} {i : Instr Nat} {r : StepOut Loc} {g : Guard Nat}

local notation "e" => ℓ.env d c t

def Inspected (g : Guard Nat) (i : Instr Nat) (s : State) :=
  let w := Band.audit [p.band]
  (w.request i).isNone = false →
    ∃ args, (w.inputs i).mapM (s.val e) = some args ∧ p.band.allow (g,i) args

variable {p} {a b m k n : Src Nat}

theorem init (h : p.Inspected g (.mbInit a n) s)
    (ht : Took e s (.mbInit a n) r s') : p.Fits (g,.mbInit a n) r := by
  obtain ⟨args,v,test⟩ := h rfl
  obtain ⟨x,hx,rfl⟩ := Warp.mapM_one v
  obtain ⟨⟨⟩,step⟩ := ht
  simp only [Instr.step,hx,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨fp,hit,_,_,_,_,rfl,_⟩ := step
  simp [Fits]
  intro mem
  exact .inl ⟨(allowed (o := .counter) test (.inl rfl) hit mem).1,.inl ⟨_,rfl⟩⟩

theorem arrive {w dst} (hw : w = .sp .shared ∨ w = .cluster)
    (h : p.Inspected g (.arrive (.strong (.relaxed,.release) .cta) w dst a k n) s)
    (ht : Took e s (.arrive (.strong (.relaxed,.release) .cta) w dst a k n) r s') :
    p.Fits (g,.arrive (.strong (.relaxed,.release) .cta) w dst a k n) r := by
  obtain ⟨args,v,test⟩ := h rfl
  obtain ⟨x,hx,rfl⟩ := Warp.mapM_one v
  obtain ⟨⟨_,_⟩,step⟩ := ht
  simp only [Instr.step,hx,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨fp,hit,_,_,_,_,_,_,rfl,_⟩ := step
  simp [Fits]
  intro mem
  exact .inl ⟨(allowed (o := .counter) test hw hit mem).1,.inr (.inl ⟨_,_,_,_,_,rfl⟩)⟩

theorem parity {dst hint}
    (h : p.Inspected g (.waitLoop .acquire .cta dst a .parity n [] dst false hint) s)
    (ht : Took e s (.waitLoop .acquire .cta dst a .parity n [] dst false hint) r s') :
    p.Fits (g,.waitLoop .acquire .cta dst a .parity n [] dst false hint) r := by
  obtain ⟨args,v,test⟩ := h rfl
  obtain ⟨x,hx,rfl⟩ := Warp.mapM_one v
  obtain ⟨⟨_,_⟩,step⟩ := ht
  simp only [Instr.step,hx,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨fp,hit,_,_,_,_,_,_,_,_,rfl,_⟩ := step
  simp [Fits]
  constructor <;> intro mem <;>
    exact .inl ⟨(allowed (o := .counter) test (.inl rfl) hit mem).1,.inr (.inr rfl)⟩

theorem commit (h : p.Inspected g (.commit a none) s)
    (ht : Took e s (.commit a none) r s') : p.Fits (g,.commit a none) r := by
  obtain ⟨args,v,test⟩ := h rfl
  obtain ⟨x,hx,rfl⟩ := Warp.mapM_one v
  obtain ⟨ws,hm⟩ := ht
  simp only [Instr.step,hx,Option.bind_eq_bind,Option.mapM_none,Option.bind_some,Option.pure_def,
    Env.dests_none,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at hm
  obtain ⟨⟨⟩,hw,us,hu,rfl,_⟩ := hm
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (show ws.length = 1 from (Option.guard_eq_some' _).mp hw)
  simp only [List.zip_cons_cons,List.zip_nil_left,List.mapM_cons,List.mapM_nil,Option.bind_some,
    Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hu
  obtain ⟨_,⟨fp,hf,rfl⟩,_,rfl,rfl⟩ := hu
  simp [Fits]
  intro mem
  exact .inl ⟨(allowed (o := .counter) test (.inr rfl) hf mem).1,_,_,_,rfl⟩

theorem cancel {inp place} (A : Addressed e inp place)
    (h : p.Inspected g (.tryCancel a m (some (.imm 1))) s)
    (ht : Took e s (.tryCancel a m (some (.imm 1))) r s') :
    p.Fits (g,.tryCancel a m (some (.imm 1))) r := by
  obtain ⟨args,v,test⟩ := h rfl
  obtain ⟨x,y,hx,hy,rfl⟩ := Warp.mapM_two v
  obtain ⟨d,out,fp,response,v,eq,output,signal,rfl⟩ := A.cancellation hy ht
  cases hx.symm.trans eq
  obtain ⟨reply,ctrl⟩ := Bool.and_eq_true_iff.mp test
  simp [Fits]
  constructor
  · intro mem
    obtain ⟨tag,home⟩ := allowed (o := .response) reply (.inr rfl) output mem
    exact .inr ⟨tag,home,response,rfl,rfl⟩
  · intro mem
    exact .inl ⟨(allowed (o := .counter) ctrl (.inr rfl) signal mem).1,_,_,_,rfl⟩

end Lachesis.Flow.Barriers.Marked

/-! ## Ordinary shared accesses in the address audit -/

namespace Lachesis.Flow.Barriers.Marked

open Front

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {p : Marked ℓ d c t}
  {s s' : State} {r : StepOut Loc} {g : Guard Nat}
  {a n : Src Nat} {k : Nat} {ds : List Nat} {xs : List (Src Nat)}

local notation "e" => ℓ.env d c t

theorem load (h : p.Inspected g (.ld .weak (.sp .shared) k ds a) s)
    (ht : Took e s (.ld .weak (.sp .shared) k ds a) r s') :
    p.Fits (g,.ld .weak (.sp .shared) k ds a) r := by
  obtain ⟨args,v,test⟩ := h rfl
  obtain ⟨x,hx,rfl⟩ := Warp.mapM_one v
  obtain ⟨cs,step⟩ := ht
  simp only [Instr.step,loadStep,hx,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨ls,hit,_,_,rfl,_⟩ := step
  refine ⟨?_,by simp⟩
  intro st hs b hb mem
  cases List.mem_singleton.mp hs
  obtain ⟨⟨fp,val,_⟩,part,eq⟩ := List.mem_map.mp hb
  cases eq
  obtain ⟨home,over⟩ := elems hit (List.of_mem_zip part).1 mem
  obtain ⟨tag,shape⟩ := Bool.and_eq_true_iff.mp (((Bool.or_eq_true _ _).mp test).resolve_left over)
  refine .inr ⟨beq_iff_eq.mp tag,home,?_⟩
  split at shape
  · rename_i eq
    cases eq
    exact ⟨_,_,_,rfl⟩
  contradiction

theorem store (h : p.Inspected g (.st .weak (.sp .shared) k a xs) s)
    (ht : Took e s (.st .weak (.sp .shared) k a xs) r s') :
    p.Fits (g,.st .weak (.sp .shared) k a xs) r := by
  obtain ⟨args,v,test⟩ := h rfl
  obtain ⟨x,hx,rfl⟩ := Warp.mapM_one v
  obtain ⟨⟨⟩,step⟩ := ht
  simp only [Instr.step,hx,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨ls,hit,_,_,rfl,_⟩ := step
  refine ⟨?_,by simp⟩
  intro st hs b hb mem
  cases List.mem_singleton.mp hs
  obtain ⟨⟨fp,val⟩,part,eq⟩ := List.mem_map.mp hb
  cases eq
  exact ((elems hit (List.of_mem_zip part).1 mem).2 test).elim

end Lachesis.Flow.Barriers.Marked

/-! ## Allocation touches shared only at its returned base -/

namespace Lachesis.Flow.Barriers.Marked

open Front

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {p : Marked ℓ d c t}
  {s s' : State} {r : StepOut Loc} {g : Guard Nat} {i : Instr Nat}
  {a n : Src Nat}

local notation "e" => ℓ.env d c t

theorem cells {x m k cs} (h : (e).span x m k = some cs) :
    p.loc ∉ cs := by
  intro mem
  obtain ⟨_,_,loc⟩ := mapM_mem h _ mem
  exact nonshared (by decide) loc

private theorem through {x : Nat} {mt : Meet} {rest : Unit → Option (List (List (Ev Loc)))}
    {after : List (List (Ev Loc))}
    (step : tcStep e s i x mt rest after = some (r,s'))
    (post : ∀ st ∈ after, ∀ b, Ev.acc b ∈ st → p.loc ∉ b.fp)
    (pre : ∀ rs, rest () = some rs → ∀ st ∈ rs, ∀ b, Ev.acc b ∈ st → p.loc ∉ b.fp) :
    p.Fits (g,i) r := by
  have ok : ∀ rs, meetStep e s i x false mt rs (some s) (ArgOk x mt.1) = some (r,s') →
      (∀ st ∈ rs, ∀ b, Ev.acc b ∈ st → p.loc ∉ b.fp) → p.Fits (g,i) r := by
    intro rs h fresh
    simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    split at h <;> obtain ⟨rfl,_⟩ := Prod.mk.inj h
    · have ne : p.loc ≠ (e).meet s.meets := by intro eq; cases eq
      simp [Fits,syncEvs,meetEv,Own,ne]
      intro st hs b hb mem
      exact (fresh _ hs _ hb mem).elim
    · simp [Fits,meetEv]
  unfold tcStep at step
  split at step
  · obtain ⟨rs,hrs,step⟩ := Option.bind_eq_some_iff.mp step
    exact ok _ step fun st hs => (List.mem_append.mp hs).elim (pre rs hrs st) (post st)
  exact ok _ step post

theorem grant (h : p.Inspected g (.alloc a n) s)
    (ht : Took e s (.alloc a n) r s') :
    p.Fits (g,.alloc a n) r := by
  obtain ⟨args,v,test⟩ := h rfl
  obtain ⟨x,hx,rfl⟩ := Warp.mapM_one v
  obtain ⟨⟨mt,u,b,w,y,z,pv,blk⟩,step⟩ := ht
  have hp : (e).pair = none := by simp [KLaunch.env,threadEnv,p.unpaired]
  have sides : (e).sides = some [.own] := by simp [Env.sides,hp]
  simp only [Instr.step,hx,sides,show (e).alloc = some (.alloc c) from rfl,hp,
    Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at step
  obtain ⟨_,_,k,_,fp,hf,step⟩ := step
  have miss : p.loc ∉ fp := fun mem => (bytes (.inl rfl) hf mem).2 test
  refine through step (by simp [loc]; exact fun h => by cases h) ?_
  intro rs hrs
  simp [Side.own,Option.bind_eq_some_iff] at hrs
  obtain ⟨_,cs,hc,rfl⟩ := hrs
  have disjoint := cells (p := p) hc
  simp [loc] at disjoint miss ⊢
  exact ⟨disjoint,miss,fun eq => by cases eq⟩

end Lachesis.Flow.Barriers.Marked

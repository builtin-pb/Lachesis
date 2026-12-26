import Kernels.GemmFp4.Units
import Kernels.GemmFp4.Synchron

/-! # The footprints of accesses issued directly by a thread -/
namespace Lachesis.GemmFp4
open Front Static Warp Flow
set_option maxRecDepth 1800
set_option maxHeartbeats 400000

def Counter : Loc → Prop
  | .meet .. | .bar .. | .cround .. => True
  | _ => False

/-- An operation at an allocator word or handoff byte that reads without updating it must be a wait. -/
def Awaits (op : Op Empty .thread) : Prop :=
  op.writes = false → ∃ s c v, op = .read s (.wait c) v

/-- A thread accesses shared data only in its own CTA, and outside data only for reading. -/
def Direct (pc owner : Nat) (wr : Bool) (l : Loc) : Prop :=
  (Outside l ∧ wr = false ∧ (∀ i j, l = .heap i j → pc = 157)) ∨ ∃ o, l = octet owner o ∧
    (104 ≤ o ∧ o < 108 ∧ (if wr then pc = 643 else pc = 379 ∨ pc = 645) ∨
      1024 ≤ o ∧ wr ∧ pc ∈ Stage.rows)

theorem Direct.soft {pc owner : Nat} {wr : Bool} {l : Loc} (where_ : Direct pc owner wr l) : Soft l := by
  rcases where_ with ⟨outer,_⟩|⟨_,rfl,lo⟩
  · exact outer.soft
  exact buffer_soft (by omega)

inductive Own (pc owner : Nat) : List Loc → Op Empty .thread → Prop
  | data {fp : List Loc} {op : Op Empty .thread} (where_ : ∀ l ∈ fp, Direct pc owner op.writes l) (kind : moves op) : Own pc owner fp op
  | word {u o : Nat} {op : Op Empty .thread} (hi : o + 8 ≤ 104) (kind : op.obj ∨ ∃ c, op = Op.fresh c) :
      Own pc owner (bytes u o 8) op
  | sync {l : Loc} {op : Op Empty .thread} (count : Counter l) : Own pc owner [l] op
  | hand {u : Nat} {op : Op Empty .thread} (kind : Awaits op) : Own pc owner [.hand u] op
  | pool {u : Nat} {op : Op Empty .thread} (obj : op.obj) (kind : Awaits op) : Own pc owner [.alloc u 2] op
  | cells {fp : List Loc} {op : Op Empty .thread} (where_ : ∀ l ∈ fp, Cell l) (has : fp ≠ [])
      (edit : (∃ b y, op = Op.rmw .weak (.alloc b 16) none y) ∨ ∃ i y, op = Op.rmw .weak (.dealloc i 0 16) none y)
      (site : pc ∈ Stall.tensorLines) : Own pc owner fp op

def Owned (pc owner : Nat) (r : StepOut Loc) : Prop :=
  ∀ st ∈ r.own, ∀ b : Access Loc Empty .thread, Ev.acc b ∈ st → Own pc owner b.fp b.op

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc}
  {env : Env Reg Loc} {i : Instr Nat} {p : Spot}
local notation "Eₜ" => Prog.env (ℓ.prog text.program) t

variable {owner pc : Nat}

theorem hand_direct {u : Nat} {wr : Bool} (line : if wr then pc = 643 else pc = 379 ∨ pc = 645) :
    ∀ l ∈ bytes u hand 4, Direct pc u wr l := by
  intro l mem
  obtain ⟨j,hj,rfl⟩ := mem_bytes.mp mem
  exact .inr ⟨_,rfl,.inl ⟨by unfold hand;omega,by unfold hand;omega,line⟩⟩

theorem loads_owned {o : Strength Rd} {sp : Win} {k a : Nat} {ds : List Nat}
    (soft : ∀ ls, env.elems sp k ds.length a = some ls → ∀ fp ∈ ls, ∀ l ∈ fp, Direct pc owner false l)
    (run : Took env s (.ld o sp k ds (.imm a)) r z) : Owned pc owner r := by
  obtain ⟨told,pick,step⟩ := run
  simp only [Instr.step,loadStep,TState.val,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.bind_some,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨ls,eq,rfl,_⟩ := step
  intro st hs b hb
  cases List.mem_singleton.mp hs
  obtain ⟨⟨fp,j⟩,m,eq'⟩ := List.mem_map.mp hb
  cases eq'
  exact .data (soft ls eq fp (List.fst_mem_of_mem_zipIdx m)) rfl

theorem heap_param {pc : Nat} {ℓ : KLaunch} {t : Thread ℓ} {al n i j : Nat}
    (h : ((ℓ.prog text.program).env t).locate (.sp .param) al n = some (.heap i j)) : pc = 157 := by
  change (text.program.vars ℓ.dyn).locate t.1 t.2 .param al n = some (.heap i j) at h
  obtain ⟨v,_,hv⟩ := List.exists_of_findSome?_eq_some h
  split at hv <;> cases hv

theorem outside_owned {o : Strength Rd} {sp : Win} {k a : Nat} {ds : List Nat}
    (soft : ∀ {al n l}, env.locate sp al n = some l → Outside l)
    (only : ∀ {al n i j}, env.locate sp al n = some (.heap i j) → pc = 157)
    (run : Took env s (.ld o sp k ds (.imm a)) r z) : Owned pc owner r := by
  refine loads_owned (fun ls at_ fp hf l hl => ?_) run
  simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at at_
  obtain ⟨_,_,at_⟩ := at_
  obtain ⟨_,_,at_⟩ := mapM_mem at_ _ hf
  obtain ⟨_,_,at_⟩ := mapM_mem at_ _ hl
  exact .inl ⟨soft at_,rfl,fun _ _ e => only (e ▸ at_)⟩

theorem base_owned (h : Contract ℓ text.program) (line : pc = 379 ∨ pc = 645) {d : Nat}
    (run : Took Eₜ s (.ld .weak (.sp .shared) 4 [d] (.imm (place (rank t) hand))) r z) : Owned pc t.1.val r := by
  refine loads_owned (fun ls eq => ?_) run
  cases Option.some.inj ((h.elems (t := t) (w := 4) (m := 1) (o := hand) .own
    (by decide) (by decide) (by decide) (by decide)).symm.trans eq)
  simpa using (hand_direct (wr := false) (u := t.1) (pc := pc) line)

end Lachesis.GemmFp4

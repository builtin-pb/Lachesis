import Kernels.DeepSeekRouter.Cluster.Load
import Kernels.DeepSeekRouter.Producer.Walk

/-! # Which replies the continuation needs

Only three kinds of replies beyond a prefix constrain where a thread can
access memory. Use the host's two-field argument values, the first shuffle's
source warp number and a bounded private index. The reduction replies are
unconstrained here. The four reads of group members have explicit guards.
Use the private read bound for the later sigmoid address. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {S : Launches}

/-- The slot of the per-thread eight-word temporary. -/
def depot (d : KDecoded) : Var := ((d.V.vars.filter (·.space == .local))[0]?).getD default

def localWord (t : S.Thread) (j : Nat) : List Location :=
  (List.range 4).map fun b =>
    (some t.1.val, .byte (depot S.launches[t.1].d).name
      (some (t.2.1.val,some t.2.2.val)) (4*j+b))

def read (fp : List Location) (v : Val) : Record :=
  ⟨[[.acc ⟨fp, .read .weak .ret v⟩]],[]⟩

def write (fp : List Location) (v : Nat) : Record :=
  ⟨[[.acc ⟨fp, .write .weak v⟩]],[]⟩

structure Allow (t : S.Thread) (r : Record) : Prop where
  fields : PairSupplied (S := S) t.1 r
  group : ∀ x ins more rest,
    r.own = (.meet ((S.prog.env t).meet full 0) x ins :: more) :: rest →
      ∃ o, ins 0 = some o ∧ o.arg = t.2.2.val/32
  index : ∀ j < 8, ∀ v, r = read (localWord (S := S) t j) v → ∃ x < 288, v = .num x
  available : ∀ l x ins more rest, r.own = (.meet l x ins :: more) :: rest → r.fails = false

abbrev LaneTrack (t : S.Thread) :=
  Track (S.prog.env t) (Follows (S := S) t.1 (Allow (S := S) t))

theorem Allow.argument (t : S.Thread) (p : Var) (o n v : Nat) :
    Allow (S := S) t (argumentRead (S := S) t.1 p o n (.num v)) := by
  constructor
  · intro j q a b u w _ _ h
    simp [argumentRead,pairRead] at h
  · intro _ _ _ _ h
    cases h
  · intro i _ u h
    have hl : Dispatch.paramBytes (S := S) t.1 p o n = localWord (S := S) t i := by
      simp only [argumentRead, read, StepOut.mk.injEq, List.cons.injEq, Ev.acc.injEq,
        Access.mk.injEq, Op.read.injEq, and_true] at h
      exact h.1
    have hi := congrArg (fun xs => xs[0]?) hl
    cases n <;> simp [Dispatch.paramBytes, localWord] at hi
  · intro _ _ _ _ _ h
    cases h

theorem Allow.pair (t : S.Thread) (p : Var) (o n v w : Nat)
    (h : PairSupplied (S := S) t.1 (pairRead (S := S) t.1 p o n (.num v) (.num w))) :
    Allow (S := S) t (pairRead (S := S) t.1 p o n (.num v) (.num w)) := by
  refine ⟨h, ?_, ?_, ?_⟩
  · intro _ _ _ _ eq
    cases eq
  · intro i _ u eq
    simp [pairRead,read] at eq
  · intro _ _ _ _ _ eq
    cases eq

theorem Allow.empty {t : S.Thread} {r : Record} (h : ((r.own[0]?).bind (·[0]?)) = none) :
    Allow (S := S) t r := by
  constructor
  · intro _ _ _ _ _ _ _ _ he
    rw [he] at h
    cases h
  · intro _ _ _ _ he
    rw [he] at h
    cases h
  · intro _ _ _ he
    rw [he] at h
    cases h
  · intro _ _ _ _ _ he
    rw [he] at h
    cases h

end Lachesis.Router.Producer

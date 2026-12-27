import Kernels.SparseAttention.HangStall
import Kernels.SparseAttention.NamedProgress

/-! # Local evidence for the order in which a CTA can advance

A checkpoint records a warp rendezvous or one mbarrier operation.
The ranks order these within a CTA. The first warp wait belongs to
the checkpoint even when a named barrier or allocation follows it.
A failed warp offer without a wait cannot be the point of a stall. -/

namespace Lachesis.SparseAttention.Progress
open Front Named

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {m i p j : Nat} {r : Rec} {q : Tree} {a : Action}

inductive Kind
  | warp
  | reserve
  | named (b : Bar)
  | tick (op : MbOp)
  deriving DecidableEq

structure Point where
  rank : Nat
  kind : Kind
  deriving DecidableEq

def Kind.meets : Kind → Bool
  | .tick _ => false
  | _ => true

def Kind.bar : Kind → Option Bar
  | .named b => some b
  | _ => none

def Kind.op : Kind → Option MbOp
  | .tick w => some w
  | _ => none

def Dry (r : Rec) : Prop :=
  r.own.length ≤ 3 ∧ ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → a.op.blocks = false

def Blocks (r : Rec) (p j : Nat) (a : Access Loc Empty .thread) : Prop :=
  (r.own[p]?).bind (·[j]?) = some (.acc a) ∧ a.op.blocks = true

def Visible (r : Rec) : Prop := r.fails = false ∨ ∃ p j a, Blocks r p j a

/-- A transfer issues before its rendezvous, shifting both stages by
one. Only the first warp wait can block at an ordinary meeting. -/
structure Ordinary (t : Thread k) (m : Nat) (r : Rec) : Prop where
  short : r.own.length ≤ 3
  arrives : ∃ q ≤ 1, ∃ s v,
    (r.own[q]?).bind (·[1]?) = some (.acc
      ⟨[.meet t.1 (wp t) full m],.rmw s .rendezvousArrive none v⟩) ∧
    ∀ p j a, Blocks r p j a → q < p ∧ ∃ strength w, a =
      ⟨[.meet t.1 (wp t) full m],.read strength (.wait (.reached 32)) w⟩

def Emission (t : Thread k) (m : Nat) (r : Rec) : Option Kind → Prop
  | none | some (.tick (.arrive ..)) => Dry r
  | some (.tick (.wait o n)) => ∃ u v, r = Shield.waitRec t.1 o n u v
  | some .warp => Ordinary t m r
  | some (.named b) => ∃ pc u, r = Named.record t m pc b u
  | some .reserve => ∃ u v, r =
      ⟨Tree.met t m 118 (Nat.pair 512 (adr 229648)) false u ++
        Tree.allocTail t m u v (rectangle t.1 0 128 512),[]⟩

structure Rule (t : Thread k) (m : Nat) (a : Action) (pt : Option Point) : Prop where
  tick : a.tick = (pt.map Point.kind).bind Kind.op
  meets : a.meets = ((pt.map Point.kind).any Kind.meets).toNat
  effect : ∀ u v r, a.effect m u v r → Visible r → Emission t m r (pt.map Point.kind)

/-- A row may branch on a warp vote. Only the ballot at this meeting
can determine its continuation. -/
inductive Course (H : History k d) (t : Thread k) : Nat → List Point → Tree → Prop
  | done {m : Nat} : Course H t m [] .done
  | step {m : Nat} {ps : List Point} {a : Action} {next : Told → Pick → Tree}
      (pt : Option Point) (rule : Rule t m a pt)
      (tail : ∀ (i : Nat) (x : Tree.Item), (H.runs t)[i]? = some x.recd →
        x.AtNode m a x.recd → x.Good → Course H t (m+a.meets) ps (next x.told x.pick)) :
      Course H t m (pt.toList ++ ps) (.ask a next)

theorem Blocks.mem {y : Access Loc Empty .thread} (h : Blocks r p j y) :
    ∃ st ∈ r.own, Ev.acc y ∈ st := by
  obtain ⟨st,hs,hy⟩ := Option.bind_eq_some_iff.mp h.1
  exact ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hy⟩

theorem Dry.off {y : Access Loc Empty .thread} (h : Dry r) (b : Blocks r p j y) : False := by
  obtain ⟨st,hs,hy⟩ := b.mem
  exact Bool.false_ne_true ((h.2 _ hs y hy).symm.trans b.2)

theorem Visible.no (h : Visible r) (dry : Dry r) (fail : r.fails = true) : False := by
  rcases h with e|⟨_,_,_,b⟩
  · cases e.symm.trans fail
  · exact dry.off b

theorem Rule.solo {pt : Option Point}
    (tick : a.tick = (pt.map Point.kind).bind Kind.op)
    (meets : a.meets = ((pt.map Point.kind).any Kind.meets).toNat)
    (effect : ∀ u v r, a.effect m u v r → Emission t m r (pt.map Point.kind)) :
    Rule t m a pt := ⟨tick,meets,fun u v r h _ => effect _ _ _ h⟩

end Lachesis.SparseAttention.Progress

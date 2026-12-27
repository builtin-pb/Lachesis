import Kernels.GatedDelta.Paths
import Kernels.GatedDelta.MeetRows
import Kernels.GatedDelta.HostWalk
import Kernels.GatedDelta.LoaderPage

/-! # Paths whose checks hold in every admitted execution

A walk may assume an answer (`Action.check`). `Fair` lists the answers a
path may assume: the launch's parameters and the host's inputs, the
handle of Tensor Memory, what a warp's lanes offer one another, and the
height of a tensor map. A path keeps one number for this, the count of
tasks whose maps are published. -/

namespace Lachesis.GatedDelta
open Front

variable {k : KLaunch}

/-- The lines at which the lanes of a warp offer one operand. -/
noncomputable def Site.agreed (pc : Nat) : Bool := match (line pc).2 with
  | .shfl .idx _ _ _ (.imm 0) (.imm 31) _ | .bar .. | .alloc .. | .dealloc .. | .relinquish ..
  | .tcLd .. | .tcSt .. => true
  | _ => false

/-- Matrices of a load or store by the warp, one row to each of the first `8 n` lanes. -/
noncomputable def Site.matrices (pc : Nat) : Nat := match (line pc).2 with
  | .ldmatrix _ xs _ => xs.length
  | .stmatrix _ _ _ xs => xs.length
  | _ => 0

/-- What a lane promises of its own operand. -/
def Promise (pc q arg : Nat) : Prop :=
  q < 8 * Site.matrices pc → ∃ x, arg = adr x ∧ x % 16 = 0 ∧ x + 16 ≤ smBytes

/-- What a lane hears of another at a meeting, its own operand being `arg`. -/
def Heard (pc arg : Nat) (q : Fin 32) (o : Offer) : Prop :=
  o.site = pc ∧ (Site.agreed pc = true → o.arg = arg) ∧ Promise pc q o.arg

/-- Four bytes of global memory that the host wrote and no thread writes. -/
def Given (k : KLaunch) (a : Nat) : Prop :=
  ∃ x : Arr, x ∉ [Arr.out, .pool, .work] ∧ x.addr k ≤ a ∧ a + 4 ≤ x.addr k + x.size k

/-- The end of the rows of block `c`'s task `i`. -/
def rowEnd (k : KLaunch) (c i : Nat) : Nat := start k (seqNo k c i + 1)

/-- The record writes to no map of the thread's block. -/
def Unmapped (t : Thread k) (r : Rec) : Prop :=
  ∀ a, Ev.acc a ∈ r.own.flatten → a.op.writes → ∀ j < 4, ∀ l ∈ a.fp, l ∉ gl k (work k t.1 j) 128

namespace Tree

/-- The barrier behind which a task's maps are published, in warps 9 and 11. -/
def published (pc : Nat) : Bool := pc == 5476 || pc == 6532

inductive Fair (t : Thread k) : Nat → Tree → Prop
  | done {i : Nat} : Fair t i .done
  /-- A step that cannot fail, assumes nothing and leaves the maps alone. -/
  | step {i : Nat} {a : Action} {next : Told → Pick → Tree} (alone : a.meets = 0)
      (calm : ∀ m u v r, a.effect m u v r → r.fails = false ∧ a.check u v ∧ Unmapped t r)
      (sub : ∀ u v, Fair t i (next u v)) : Fair t i (.ask a next)
  | arg {i j o w n : Nat} {v : Var} {q : Tree} (hv : pars[j]? = some v) (room : o + w * n ≤ v.size)
      (sub : Fair t i q) : Fair t i (Tree.parameter k j o w n q)
  | given {i a y : Nat} {q : Tree} (ha : Given k a) (hy : y = k.word a)
      (sub : Fair t i q) : Fair t i (Tree.fixed 4 [gl k a 4] (fun _ => y) q)
  | handle {i : Nat} {q : Tree} (sub : Fair t i q) : Fair t i (Tree.handleRead t.1 q)
  | meet {i pc arg : Nat} {ord : Bool} {ok : Offers → Bool} {tail : Told → Pick → List (List (Ev Loc))}
      {present : Told → Pick → Bool} {check : Told → Pick → Prop} {next : Told → Pick → Tree}
      (own : Promise pc (ln t) arg)
      (agree : ∀ ins : Offers, (∀ q o, ins q = some o → Heard pc arg q o) → ok ins = true)
      (ready : ∀ u v, (∀ q, ∃ o, u.ins q = some o ∧ Heard pc arg q o) →
        present u v = true ∧ check u v)
      (safe : ∀ u v, (⟨tail u v, []⟩ : Rec).fails = false)
      (sub : ∀ u v, Fair t (if published pc then i+1 else i) (next u v)) :
      Fair t i (.ask (meeting t pc arg ord ok tail present check) next)
  | transfer {i pc arg : Nat} {op : AsyncOp} {accesses : Told → List (Access Loc Nat .unit)}
      {check : Told → Pick → Prop} {next : Told → Pick → Tree} (site : Site.agreed pc = true)
      (ready : ∀ u v, check u v) (sub : ∀ u v, Fair t i (next u v)) :
      Fair t i (.ask (transfer t pc arg op accesses check) next)
  | grant {i pc : Nat} {q : Tree} (site : Site.agreed pc = true) (sub : Fair t i q) :
      Fair t i (alloc t pc q)
  /-- The first bytes of a map are its parameter's. -/
  | seed {i off : Nat} {j : Fin 4} {q : Tree} (part : off + 32 ≤ 128) (sub : Fair t i q) :
      Fair t i (store 8 (seedVec k t.1 j off) (seedWords k j off) q)
  /-- A map's new height is the end of the task at hand. -/
  | edit {i : Nat} {d : KDecoded} {j : Fin 4} {f : MapField × Nat} {q : Tree} (task : i < tasks k t.1)
      (field : f ∈ GatedDelta.fields k j (rowEnd k t.1 i)) (sub : Fair t i q) :
      Fair t i (.ask (Walk.edit (env k d t) (gl k (work k t.1 j) 128) f.1 f.2) fun _ _ => q)
  /-- A copy into shared memory under the map of the task at hand. -/
  | load {i h y u o phase : Nat} {j : Fin 4} {w : MbWord} {q : Tree} (lt : j.val < 3)
      (task : i < tasks k t.1) (sub : Fair t (i+1) q) :
      Fair t (i+1) (.ask (Walk.loadBox k t.1 j (rowEnd k t.1 i) h y u o w phase) fun _ _ => q)
  | send {i h y u o : Nat} {q : Tree} (task : i < tasks k t.1) (sub : Fair t (i+1) q) :
      Fair t (i+1) (.ask (Walk.storeBox k t.1 (rowEnd k t.1 i) h y u o) fun _ _ => q)

/-- A record that another thread, or the hardware, cannot make fail. -/
theorem Fair.record {t : Thread k} {i : Nat} {a : Option MbOp} {f : Told → Rec} {q : Tree}
    (safe : ∀ u, (f u).fails = false ∧ Unmapped t (f u)) (sub : Fair t i q) : Fair t i (Tree.record a f q) :=
  .step rfl (fun _ u _ r hr => ⟨by rw [show r = f u from hr]; exact (safe u).1,trivial,by rw [show r = f u from hr]; exact (safe u).2⟩) fun _ _ => sub

end Tree

/-- The six walks, each a path whose assumptions hold. -/
structure FairPaths (k : KLaunch) (d : KDecoded) extends Paths k d where
  fair : ∀ t, (toPaths.root t).Fair t 0

end Lachesis.GatedDelta

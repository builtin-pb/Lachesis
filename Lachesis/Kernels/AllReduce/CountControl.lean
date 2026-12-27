import Kernels.AllReduce.Norm.End
import Kernels.AllReduce.Push.Turn
import Kernels.AllReduce.CountSafe

/-! # The control records in a thread's path

Determine the writers before reasoning about any of the slot reads. The second pass, after the turn has its value, excludes those reads from the control bytes too. -/

namespace Lachesis.AllReduce
open Front Exec

def offWords (κ : Nat) (ls : List Location) : Prop :=
  ∀ o a b, (o, Loc.heap a b) ∈ ls → o = some κ ∧ a ≠ 8 ∧ a < 22

/-- In the first pass only writes matter. In the second, any access. -/
def apartWords (κ : Nat) (all : Bool) (r : Record) : Prop :=
  (∀ stage ∈ r.own, ∀ a, Ev.acc a ∈ stage → (all ∨ a.op.writes) → offWords κ a.fp) ∧
  (∀ unit ∈ r.unit, ∀ a ∈ unit, (all ∨ a.op.writes) → offWords κ a.fp)

def countAdd (κ : Nat) (v : Val) : Record :=
  ⟨[[.issue .elem]],[[⟨heapBytes κ 8 32 4,
    .rmw (.strong (.relaxed,.release) .gpu) (.atom (.alu (.add 32)) [1] 4) none v⟩]]⟩

variable {S : Launches} {C : Calls}

def pushRead (C : Calls) (t : S.Thread) : Nat :=
  let n := C.rows.getD (t.1.val / 16) 0
  Push.afterFence (entry t.1.val+12) (t.2.1.val%n) (t.2.1.val/n) + 4

def wordSite (C : Calls) (t : S.Thread) (grid i : Nat) : Prop :=
  if t.1.val % 16 < 8 then i = pushRead (S := S) C t ∨ i = pushRead (S := S) C t + 1
  else i = entry t.1.val + 20 ∨ (t.2.2.val = 0 ∧ i = entry t.1.val + 52) ∨ grid ≤ i

namespace History
variable (H : History S C)

structure Control where
  path : ∀ t, H.Prefix t
  aligned : ∀ t, (path t).Aligned
  released : H.Released
  first : S.Thread → VectorRead
  lengths : S.Thread → VectorRead
  grid : S.Thread → Nat
  reply : S.Thread → Told
  push : ∀ t : S.Thread, t.1.val % 16 < 8 →
    (path t).recd (entry t.1.val + 11) = ⟨[[.asyncWait .grid]],[]⟩ ∧
    (path t).recd (pushRead (S := S) C t) = readVec (heapVec t.1.val 8 0 4 4) .weak (first t).told ∧
    (path t).recd (pushRead (S := S) C t + 1) = readVec (heapVec t.1.val 8 16 4 2) .weak (lengths t).told
  norm : ∀ t : S.Thread, 8 ≤ t.1.val % 16 →
    (path t).recd (entry t.1.val + 20) = readVec (heapVec t.1.val 8 0 4 4) .weak (first t).told ∧
    (t.2.2.val = 0 → entry t.1.val + 52 < grid t ∧ ∃ v, (path t).recd (entry t.1.val+52) = countAdd t.1.val v) ∧
    (∀ i < grid t, ∀ stage ∈ ((path t).recd i).own, Ev.exit ∉ stage) ∧
    ∃ m, (path t).toTrack.Walk (grid t) (Norm.afterGrid (grid t) t.2.1.val t.2.2.val)
      (S.prog.env t).code.length m [] (Norm.tail (S := S) t.1 (grid t) (C.rows.getD (t.1.val/16) 0)
        t.2.1.val t.2.2.val ((first t).get 0) ((first t).get 1) ((first t).get 2) ((first t).get 3) (reply t))
  ordered : ∀ {t u : S.Thread} {x y a k e}, 8 ≤ t.1.val % 16 → t.1.val = u.1.val →
    t.2.1.val = u.2.1.val → u.2.2.val = 0 →
    H.X.ev x = .own t (t,entry t.1.val+20) k e →
    H.X.ev y = .own u (u,entry u.1.val+52) 0 (.issue .elem) →
    H.X.issueOf a = some y → H.X.BasePath x a
  other : ∀ t : S.Thread, ∀ i < (path t).cut,
    ¬wordSite (S := S) C t (grid t) i → apartWords t.1.val false ((path t).recd i)

variable {H : History S C} (A : H.Control)

def Control.located : Prop := ∀ t : S.Thread, ∀ i < (A.path t).cut,
    ¬wordSite (S := S) C t (A.grid t) i → (∃ y k e, H.X.ev y = .own t (t,i) k e) →
      apartWords t.1.val true ((A.path t).recd i)

end History
end Lachesis.AllReduce

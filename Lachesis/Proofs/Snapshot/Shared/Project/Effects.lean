import Proofs.Snapshot.Shared.Project.Replay

/-! # Read records by their logical coordinates in a path

Statements remain conditional on the presence of that record.
In particular looking up a read past the frontier cannot turn
its chosen response into an actual value.
-/

namespace Lachesis.Project.Trace
open Flow

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {p i : Nat} {op : Request Nat} {w : List (Law L)}
  {r : StepOut L}

def Says (x : Trace e rs) (p : Nat) (o : Request Nat) : Prop :=
  ∀ ⦃r⦄, rs[p]? = some r → o.Record e r (x.st (p+1)) ∧ o.Return (x.st (p+1))

theorem Replay.says (h : x.Replay p w) (site : w[i]? = some (op.law e)) :
    x.Says (p+i) op := by
  intro r hr
  exact (h site (List.getElem?_eq_some_iff.mp hr).1.le).2 r hr

theorem Says.load {s : Strength Rd} {a k d v : Nat} {sp : Win} {ls : List L}
    (printed : x.Says p (.load s sp k d a v)) (atP : rs[p]? = some r)
    (whereAt : e.elems sp k 1 a = some [ls]) :
    ∃ u, Loaded k u v ∧ r = ⟨[[.acc ⟨ls,.read s .ret u⟩]],[]⟩ := by
  obtain ⟨⟨_,u,_,eq,read,row,reg⟩,ret⟩ := printed atP
  cases eq.symm.trans whereAt
  cases reg.symm.trans ret
  exact ⟨u,read,row⟩

theorem Says.wait {s : Rd} {a n : Nat} {sc : Scope} {ls : List L}
    (printed : x.Says p (.wait s sc a n)) (atP : rs[p]? = some r)
    (whereAt : e.mbar (.sp .shared) a = some ls) :
    let c := Cond.parity (Phase.parity.odd n)
    ∃ v w, r = ⟨[[.acc ⟨ls,.read (.strong .relaxed sc) (.test c) v⟩],
          [.acc ⟨ls,.read (.strong s sc) (.wait c) w⟩]],[]⟩ := by
  obtain ⟨_,v,w,eq,row⟩ := (printed atP).1
  cases eq.symm.trans whereAt
  exact ⟨v,w,row⟩

theorem Says.arrive {s : Strength (Rd × Wr)} {a n q : Nat} {sp : Win} {ls : List L}
    (printed : x.Says p (.arrive s sp a n q)) (atP : rs[p]? = some r)
    (whereAt : e.mbar sp a = some ls) (lt : n < 2^32) (small : q < 2^32) :
    ∃ v, r = ⟨[[.acc ⟨ls,.rmw s (.mb n q) (some .ret) v⟩]],[]⟩ := by
  obtain ⟨_,c,v,eq,count,row⟩ := (printed atP).1
  cases eq.symm.trans whereAt
  have number : c.val = n := by
    unfold mbCount at count
    split at count <;> cases count
    exact Nat.mod_eq_of_lt lt
  rw [number,Nat.mod_eq_of_lt small] at row
  exact ⟨v,row⟩

end Lachesis.Project.Trace

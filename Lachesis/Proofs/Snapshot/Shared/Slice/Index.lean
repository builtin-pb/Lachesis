import Lean

/-!
# Literal finite maps for proof checking

Lookups must be cheap under kernel reduction. An array literal reduces
via its underlying list. Quote a balanced search tree instead. The
checker requires no ordering, balance or correctness property of the
proposed tree, since the assertion uses exactly the same lookup.
-/

namespace Lachesis.Slice

inductive Index (A : Type)
  | empty
  | node (key : Nat) (val : A) (left right : Index A)
  deriving BEq, Lean.ToExpr

namespace Index

variable {A : Type}

def get (i : Nat) : Index A → A → A
  | .empty, d => d
  | .node k a l r, d => if i < k then l.get i d else if k < i then r.get i d else a

def set (i : Nat) (x : A) : Index A → Index A
  | .empty => .node i x .empty .empty
  | .node k a l r =>
    if i < k then .node k a (l.set i x) r
    else if k < i then .node k a l (r.set i x)
    else .node i x l r

def init (n : Nat) (f : Nat → A) : Index A :=
  go n 0 n
where
  go : Nat → Nat → Nat → Index A
    | 0, _, _ => .empty
    | _+1, _, 0 => .empty
    | fuel+1, lo, n+1 =>
      let k := lo + n/2
      .node k (f k) (go fuel lo (n/2)) (go fuel (k+1) (n-n/2))

end Index
end Lachesis.Slice

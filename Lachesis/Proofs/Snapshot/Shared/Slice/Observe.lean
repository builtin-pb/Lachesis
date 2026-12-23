import Proofs.Snapshot.Shared.Slice.Check

/-!
# Querying operands

Observation and proof of a fact about the operands are separate. One
client can ask for the terms, another can check a finite predicate on
their joint values. The caller can restrict a check to selected sites.
-/

namespace Lachesis.Slice

open Flow

def Table.observes (b : Table) (code : List Line) (obs : Nat → Line → List (Src Nat)) : Bool :=
  code.zipIdx.all fun (l,p) => (obs p l).all (b.available p)

def Table.proves (b : Table) (code : List Line) (obs : Nat → Line → List (Src Nat))
    (check : Nat → Line → List Term → Bool) : Bool :=
  code.zipIdx.all fun (l,p) => check p l ((obs p l).map b.src)

variable {L : Type} {b : Table} {e : Env Nat L} {s : State} {cap ρ : Valuation}
    {obs : Nat → Line → List (Src Nat)} {check : Nat → Line → List Term → Bool} {l : Line}

theorem Table.proves.holds {code : List Line} {p : Nat} (cert : b.proves code obs check)
    (line : code[p]? = some l) : check p l ((obs p l).map b.src) :=
  List.all_eq_true.mp cert (l,p) (List.mk_mem_zipIdx_iff_getElem?.2 line)

theorem Table.observes.reads (ok : b.observes e.code obs)
    (site : e.code[s.pc]? = some l)
    (h : Holds b s ρ) (fix : Fixed e cap ρ) (cfg : Layout e cap) :
    (obs s.pc l).mapM (s.val e) = some (((obs s.pc l).map b.src).map (Term.eval ρ)) :=
  h.reads fix cfg (List.all_eq_true.mp ok (l,s.pc) (List.mk_mem_zipIdx_iff_getElem?.2 site))

end Lachesis.Slice

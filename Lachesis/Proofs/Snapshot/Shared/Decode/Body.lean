import Proofs.Snapshot.Shared.Decode.Prepare

/-!
# The two remaining checks

Keep exactly the body and warning counts consumed by the final
continuation. The candidate body and its assembly to the branch
targets are separate equations. An invalid proposal for any decoded
operand fails before the two results can be composed.
-/

namespace Lachesis.TextProof
open Lean Meta Front

deriving instance ToExpr for Out
deriving instance ToExpr for Body

def selection (s : Except String (State × DState)) : Except String (Body × Warned) :=
  s.map fun (args,st) => (args.1,st.warned)

def proposal (str : String) (inner : Nat := 0) : Elab.Term.TermElabM Expr := do
  let .ok d := decodeKernelText str | throwError "decoder rejected text"
  let some ts := lex str | throwError "lexer rejected text"
  let .ok items := topsOf (ts.drop 4) | throwError "parser rejected text"
  let .ok (b,_) := selection (bodyReader (@readBody) ⟨d,inner⟩ (statements items)) |
    throwError "body reader rejected statements"
  return toExpr b

theorem finish {d : KDecoded} {s b}
    (h : selection s = .ok (b,d.warned))
    (asm : codeOf [b] = .ok (d.body,[0])) : resume d s = .ok d := by
  rcases s with error | ⟨⟨body,ls,k,j,fr⟩,st⟩
  · cases h
  change Except.ok (ε := String) (body,st.warned) = .ok (b,d.warned) at h
  obtain ⟨eq,w⟩ := Prod.mk.inj (Except.ok.inj h)
  subst body
  change (do let (out,_) ← codeOf [b]; pure { d with body := out, warned := st.warned }) = _
  rw [asm,w]
  rfl

set_option maxHeartbeats 1600000 in
run_meta specialize `Digits [`Lachesis.TextProof,`Lachesis.Front] ``resolve #[``required_ok]

theorem resolve_fast : Frame.named = Digits.Lachesis.TextProof.resolve :=
  resolve_ok.trans Digits.Lachesis.TextProof.resolve.correct

set_option maxHeartbeats 2000000 in
run_meta specialize `Indexed [`Lachesis.Front,`Lachesis.PTX] ``readBody #[``parts_ok,``nat_ok,``required_ok,``uniqueNames_ok,``resolve_fast]

end Lachesis.TextProof

import Proofs.Snapshot.Shared.Decode.Quote

/-!
# Lexing the source a page at a time

A page ends outside a comment and between words. Its equation is
polymorphic in both the rest of the source and the tokens already
scanned. This lets the kernel check each reduction independently. The
pages can be joined in a balanced tree. Page boundaries and individual
tokens are proposed by the elaborator and checked by the equations.
-/

namespace Lachesis.TextProof

open Lean Meta Front

deriving instance ToExpr for Tok

structure Page where
  source : List Char
  result : List Tok
  deriving ToExpr

def Page.Scans (p : Page) : Prop :=
  ∀ (rest : List Char) (out : List Tok),
    lexAux (p.source ++ rest) (.code []) out =
    lexAux rest (.code []) (p.result.reverse ++ out)

def Page.join (p q : Page) : Page :=
  ⟨p.source ++ q.source,p.result ++ q.result⟩

theorem Page.Scans.join {p q : Page} (hp : p.Scans) (hq : q.Scans) : (p.join q).Scans := by
  intro rest out
  unfold Page.Scans at hp hq
  simp only [Page.join,List.append_assoc,hp,hq,List.reverse_append]

theorem Page.Scans.lexed {p : Page} (hp : p.Scans) :
    lex (String.ofList p.source) = some p.result := by
  have h := hp [] []
  rw [lex,String.toList_ofList]
  rw [List.append_nil,List.append_nil] at h
  change lexAux p.source (.code []) [] = some p.result.reverse.reverse at h
  rwa [List.reverse_reverse] at h

private def save (name : Lean.Name) (val : Expr) : MetaM Expr := do
  addDecl (.defnDecl {name, levelParams := [], type := mkConst ``Page, value := val, hints := .regular 1, safety := .safe })
  return mkConst name

private def check (p : Expr) (h : Expr) : MetaM Expr := do
  let name := p.constName! ++ `scans
  addDecl (.thmDecl {name, levelParams := [], type := mkApp (mkConst ``Page.Scans) p, value := h})
  return mkConst name

private def leaf (name : Lean.Name) (cs : List Char) : MetaM (Expr × Expr) := do
  let some ts := lex (String.ofList cs) | throwError "could not tokenize {name}"
  let p ← save name (toExpr (Page.mk cs ts))
  let h ← withLocalDeclD `rest (toTypeExpr (List Char)) fun rest =>
    withLocalDeclD `out (toTypeExpr (List Tok)) fun out => do
      let body ← mkAppM ``List.append #[toExpr ts.reverse,out]
      let rhs := mkApp3 (mkConst ``lexAux) rest (mkApp (mkConst ``LexMode.code) (toExpr ([] : List Char))) body
      mkLambdaFVars #[rest,out] (← mkEqRefl rhs)
  return (p, ← check p h)

private def join (name : Lean.Name) (x y : Expr × Expr) : MetaM (Expr × Expr) := do
  let p ← save name (mkApp2 (mkConst ``Page.join) x.1 y.1)
  return (p, ← check p (mkApp4 (mkConst ``Page.Scans.join) x.1 y.1 x.2 y.2))

/-- Nominate a cut just after a line break. When the context does not
allow a cut there, the corresponding theorem fails to check. -/
private def pages (text : String) (limit : Nat) : Array (List Char) := Id.run do
  let mut a := #[]
  let mut line := #[]
  for c in text.toList do
    line := line.push c
    if line.size ≥ limit && c == '\n' then
      a := a.push line.toList
      line := #[]
  if !line.isEmpty || a.isEmpty then a := a.push line.toList
  return a

private def tree (name : Lean.Name) (ps : Array (List Char)) (i n : Nat) :
    Nat → MetaM (Expr × Expr)
  | 0 => throwError "too many levels in page tree"
  | depth+1 => do
    if n ≤ 1 then
      return ← leaf (name ++ `line |>.num i) ps[i]!
    let k := n/2
    let a ← tree name ps i k depth
    let b ← tree name ps (i+k) (n-k) depth
    join (name ++ `joined |>.num depth |>.num i) a b

/-- Save a constant giving the tokens, and its equation for the whole text. -/
def scan (name : Lean.Name) (text : String) (limit := 768) : MetaM Unit := do
  let ps := pages text limit
  let (p,h) ← tree name ps 0 ps.size 32
  let ty := toTypeExpr (List Tok)
  let result := mkApp (mkConst ``Page.result) p
  addDecl (.defnDecl {name, levelParams := [], type := ty, value := result, hints := .regular 1, safety := .safe })
  let type ← mkEq (mkApp (mkConst ``lex) (toExpr text)) (mkApp2 (mkConst ``some [0]) ty (mkConst name))
  addDecl (.thmDecl {name := name ++ `correct, levelParams := [], type, value := mkApp2 (mkConst ``Page.Scans.lexed) p h})

end Lachesis.TextProof

import Tools.Decode.Words
/-!
# Statements and bodies

A body is read backwards from its closing brace: each item is put before what is read already (`Body`).
-/
namespace Lachesis.Text
open Front
open private debugLoc debugNumber from Front.Decl

/-! ## Statements -/

/-- A token of a statement after its opcode, its words known only not to be the sink. -/
inductive Arg
  | word (w : Word) | sink | punct (c : Char)

def Arg.tok : Arg → Tok
  | .word w => .word w.str | .sink => .word "_" | .punct c => .punct c

def toks : List Arg → List Tok := List.map Arg.tok

mutual
/-- `readOpds.opd` and `readOpds.go` on such tokens, which never ask what a word is. -/
def opd : Nat → List Arg → Option (Opd × List Arg)
  | n + 1, .punct '[' :: ts => (opds n ts).bind fun (xs, ts) => match ts with | .punct ']' :: ts => some (.mem xs, ts) | _ => none
  | n + 1, .punct '{' :: ts => (opds n ts).bind fun (xs, ts) => match ts with | .punct '}' :: ts => some (.vec xs, ts) | _ => none
  | n + 1, .punct '(' :: ts => (opds n ts).bind fun (xs, ts) => match ts with | .punct ')' :: ts => some (.paren xs, ts) | _ => none
  | n + 1, .punct '!' :: ts => (opd n ts).map fun (a, ts) => (.neg a, ts)
  | _ + 1, .word a :: .punct '+' :: .word k :: ts => some (.sum a.str k.str, ts)
  | _ + 1, .word _ :: .punct '+' :: _ | _ + 1, .sink :: .punct '+' :: _ => none
  | n + 1, .word a :: .punct '|' :: ts => (opd n ts).map fun (b, ts) => (.pipe (.word a.str) b, ts)
  | n + 1, .sink :: .punct '|' :: ts => (opd n ts).map fun (b, ts) => (.pipe .sink b, ts)
  | _ + 1, .word a :: ts => some (.word a.str, ts)
  | _ + 1, .sink :: ts => some (.sink, ts)
  | _, _ => none
def opds : Nat → List Arg → Option (List Opd × List Arg)
  | 0, _ => none
  | n + 1, ts => (opd n ts).bind fun (a, ts) => match ts with
    | .punct ',' :: ts => (opds n ts).map fun (as, ts) => (a :: as, ts)
    | _ => some ([a], ts)
end

@[simp] theorem toks_nil : toks [] = [] := rfl
@[simp] theorem toks_cons (a ts) : toks (a :: ts) = a.tok :: toks ts := rfl

private theorem opd_word {n a} {ts : List Arg} (h : ∀ r, ts = .punct '+' :: r → False) (h' : ∀ r, ts = .punct '|' :: r → False) :
    readOpds.opd (n + 1) (.word a :: toks ts) = some (if a == "_" then .sink else .word a, toks ts) := by
  rcases ts with _ | ⟨_ | _ | c, ts⟩ <;> try rfl
  have h1 : c ≠ '+' := by rintro rfl; exact h _ rfl
  have h2 : c ≠ '|' := by rintro rfl; exact h' _ rfl
  simp only [toks_cons, Arg.tok]
  unfold readOpds.opd
  split <;> simp_all

theorem opd_ok : ∀ n, (∀ ts o r, opd n ts = some (o, r) → readOpds.opd n (toks ts) = some (o, toks r)) ∧
    ∀ ts o r, opds n ts = some (o, r) → readOpds.go n (toks ts) = some (o, toks r)
  | 0 => by simp [opd, opds]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := opd_ok n
    constructor
    · intro ts o r h
      unfold opd at h
      split at h
      all_goals try obtain rfl := Nat.succ.inj (‹_› : n + 1 = Nat.succ _)
      case h_1 | h_2 | h_3 =>
        obtain ⟨⟨xs, ts'⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
        dsimp only at h
        split at h <;> cases h
        simp [readOpds.opd, Arg.tok, h2 _ _ _ e]
      case h_4 | h_8 | h_9 =>
        obtain ⟨⟨b, ts'⟩, e, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        have := h1 _ _ _ e
        simp_all [readOpds.opd, Arg.tok, Word.str_ne]
      all_goals simp at h
      case h_5 => obtain ⟨rfl, rfl⟩ := h; simp [readOpds.opd, Arg.tok]
      all_goals
        rename_i h' h'' _
        obtain ⟨rfl, rfl⟩ := h
        simp [Arg.tok, opd_word h' h'', Word.str_ne]
    · intro ts o r h
      unfold opds at h
      obtain ⟨⟨a, ts'⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
      have := h1 _ _ _ e
      dsimp only at h
      split at h
      · obtain ⟨⟨b, ts''⟩, e', h⟩ := Option.map_eq_some_iff.1 h
        cases h
        have := h2 _ _ _ e'
        simp_all [readOpds.go, Arg.tok]
      · cases h
        rcases r with _ | ⟨_ | _ | _, _⟩ <;> simp_all [readOpds.go, Arg.tok]

/-- The operands that the tokens after an opcode give. -/
def operands (args : List Arg) : Option (List Opd) :=
  if args.isEmpty then some [] else match opds (args.length + 1) args with | some (os, []) => some os | _ => none

/-- A statement's tokens before its `;`. -/
def stmtToks (g : Option (Word × Bool)) (op : Op) (args : List Arg) : List Tok :=
  (match g with
    | none => [] | some (p, true) => [.punct '@', .word p.str] | some (p, false) => [.punct '@', .punct '!', .word p.str]) ++
  .word op.str :: toks args

/-- What they read as. -/
def stmtOf (g : Option (Word × Bool)) (op : Op) (args : List Arg) (os : List Opd) : Stmt :=
  let g := g.map fun p => (p.1.str, p.2)
  ⟨g, op.parts, os, (g.map (·.1)).toList ++ args.filterMap fun | .word w => some w.str | .sink => some "_" | .punct _ => none⟩

theorem stmtOf_ok {g op args os} (h : operands args = some os) : Stmt.of (stmtToks g op args) = some (stmtOf g op args os) := by
  have w : (toks args).filterMap (fun | .word w => some w | _ => none) =
      args.filterMap fun | .word w => some w.str | .sink => some "_" | .punct _ => none := by
    simp only [toks, List.filterMap_map]; congr; funext a; cases a <;> rfl
  have r : (if (toks args).isEmpty then some ([], []) else readOpds (toks args)) = some (os, []) := by
    unfold operands at h
    cases args with
    | nil => simp_all
    | cons a args =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false] at h
      split at h <;> simp at h
      subst h
      have := (opd_ok _).2 _ _ _ ‹_›
      simpa [readOpds, toks] using this
  rcases g with _ | ⟨p, _ | _⟩ <;> simp only [stmtToks, Stmt.of, List.cons_append, List.nil_append] <;>
    split at r <;> simp_all [stmtOf, op.splitOn] <;> exact w

/-! ## Bodies -/

private theorem go_put {x : Except String (List BItem × List Tok)} {it : BItem} :
    (x >>= fun r => pure (it :: r.1, r.2)) = x.map fun r => (it :: r.1, r.2) := by cases x <;> rfl

private theorem debugLoc_word {w ts} (h : w ≠ ".loc") : debugLoc (.word w :: ts) = none := by
  unfold debugLoc; split <;> simp_all

/-- A statement. -/
theorem go_stmt {g op args os} (h : operands args = some os)
    (semi : args.all (fun | .punct c => c != ';' | _ => true) = true) (n d ts) :
    bodyOf.go (n + 1) d (stmtToks g op args ++ .punct ';' :: ts) =
      (bodyOf.go n d ts).map fun r => (.stmt (stmtOf g op args os) :: r.1, r.2) := by
  have all : ∀ t ∈ stmtToks g op args, (t != .punct ';') = true := by
    have : ∀ t ∈ toks args, (t != .punct ';') = true := by
      simp only [toks, List.mem_map]
      rintro _ ⟨a, ha, rfl⟩
      have := List.all_eq_true.1 semi a ha
      cases a <;> simp_all [Arg.tok]
    rcases g with _ | ⟨p, _ | _⟩ <;> simp_all [stmtToks]
  have st : bodyOf.stmt (stmtToks g op args ++ .punct ';' :: ts) d = .ok (.stmt (stmtOf g op args os), d, ts) := by
    rw [bodyOf.stmt, List.span_eq_takeWhile_dropWhile, List.takeWhile_append_of_pos all, List.dropWhile_append_of_pos all]
    simp [stmtOf_ok h]; rfl
  have nd : ∀ l, l.startsWith "." = true → op.str ≠ l := fun l hl h => by simp [← h, op.nodot] at hl
  have n1 := nd ".loc" (by simp); have n2 := nd ".pragma" (by simp)
  have n3 := nd ".calltargets" (by simp); have n4 := nd ".callprototype" (by simp)
  have lp : ∀ {ts}, debugLoc (.punct '@' :: ts) = none := rfl
  rcases g with _ | ⟨p, _ | _⟩ <;> simp only [stmtToks, List.cons_append, List.nil_append] at st ⊢
  all_goals
    rw [bodyOf.go.eq_def]
    split
    · simp_all
    · simp_all
    · simp_all
    · rename_i hn _ _
      cases hn
      simp [lp, debugLoc_word n1, n3, n4, op.nocolon, op.nodot, st]
      exact go_put

/-- The first byte of a string's spelling. -/
def firstByte (s : String) : Nat :=
  List.rec (motive := fun _ => Nat) 256 (fun b _ _ => b.toBitVec.toFin.val) s.toByteArray.data.toList

/-- A label, before a token that does not begin with a dot, so is no `.branchtargets`. -/
theorem go_label (l : Label) {t : Tok} (h : (match t with | .word w => Nat.beq (firstByte w) 46 | _ => false) = false) (n d ts) :
    bodyOf.go (n + 1) d (.word l.str :: t :: ts) = (bodyOf.go n d (t :: ts)).map fun r => (.label l.name :: r.1, r.2) := by
  have h : t ≠ .word ".branchtargets" := by rintro rfl; exact absurd h (by decide)
  have n1 : l.str ≠ ".loc" := fun h => absurd l.ends (by rw [h]; simp [endsWith_iff]; decide)
  have n2 : l.str ≠ ".pragma" := fun h => absurd l.ends (by rw [h]; simp [endsWith_iff]; decide)
  rw [bodyOf.go.eq_def]
  split
  · simp_all
  · simp_all
  · simp_all
  · rename_i hn _ _
    cases hn
    simp only [debugLoc_word n1, l.ends, l.once, l.dropEnd, Bool.not_false, Bool.and_self, ite_true]
    split
    · simp_all
    · exact go_put

/-! ## From the end -/

/-- The characters `cs` read to tokens that begin with `P`, which an item before them may look at, and of which, with enough
fuel, `R` holds. -/
def Reads (R : Nat → List Tok → Prop) (P : List Tok) (cs : List Char) : Prop :=
  ∃ ts, Lexes cs (P ++ ts) ∧ ∀ n, (P ++ ts).length ≤ n → R n (P ++ ts)

/-- An item before, of tokens `p :: U`. -/
theorem Reads.step {R R' : Nat → List Tok → Prop} {p : Tok} {P U : List Tok} {cs cs'} (h : ∀ ts, Lexes cs ts → Lexes cs' (p :: U ++ ts))
    (s : ∀ n ts, R' n (P ++ ts) → R (n + 1) (p :: U ++ (P ++ ts))) : Reads R' P cs → Reads R [p] cs' := fun ⟨ts, l, e⟩ => by
  refine ⟨U ++ (P ++ ts), h _ l, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
  exact s n ts (e n (by simp at hn ⊢; omega))

/-- The characters `cs` hold the items `its` of a body at depth `d`, from the token `p`, and `rest` after its closing brace. -/
def Body (d : Nat) (p : Tok) (cs : List Char) (its : List BItem) (rest : List Char) : Prop := ∀ r, Lexes rest r →
  Reads (fun n ts => bodyOf.go n d ts = .ok (its, r) ∧ r.length < ts.length) [p] cs

theorem Body.close {cs rest} (h : ∀ ts, Lexes rest ts → Lexes cs (.punct '}' :: ts)) : Body 0 (.punct '}') cs [] rest := fun r hr =>
  ⟨r, h r hr, fun | 0, h => by simp at h | n + 1, _ => ⟨by rw [List.cons_append, bodyOf.go.eq_def]; rfl, by simp⟩⟩

theorem Body.skip {d p cs cs' is rest} (h : ∀ ts, Lexes cs ts → Lexes cs' ts) (b : Body d p cs is rest) : Body d p cs' is rest :=
  fun r hr => let ⟨ts, l, e⟩ := b r hr; ⟨ts, h _ l, e⟩

theorem Body.step {p U p' d d' its cs cs' is rest} (h : ∀ ts, Lexes cs ts → Lexes cs' (p :: U ++ ts))
    (s : ∀ n ts, bodyOf.go (n + 1) d (p :: U ++ p' :: ts) = (bodyOf.go n d' (p' :: ts)).map fun r => (its ++ r.1, r.2))
    (b : Body d' p' cs is rest) : Body d p cs' (its ++ is) rest := fun r hr =>
  (b r hr).step h fun n ts e => ⟨(s n ts).trans (by rw [show p' :: ts = [p'] ++ ts from rfl, e.1]; rfl), by have := e.2; simp at this ⊢; omega⟩

end Lachesis.Text

import Front.Prog
import Batteries.Data.String.Lemmas
import Batteries.Tactic.OpenPrivate
import Lean
/-!
# The words of a text

The characters of a text read to its tokens (`Lexes`), from the end: closed text by evaluation, a word by its constant
(`Word`), which holds what the readers ask of its spelling, asked of its characters.
-/
namespace Lachesis.Text
open Front
open private pushWordRev from Front.Kit

/-- The characters `cs` read to the tokens `ts`. -/
def Lexes (cs : List Char) (ts : List Tok) : Prop :=
  ∀ out, lexAux cs (.code []) out = some (out.reverse ++ ts)

theorem Lexes.lex {cs ts} (h : Lexes cs ts) : lex (String.ofList cs) = some ts := by
  simp [Front.lex, h []]

theorem Lexes.nil : Lexes [] [] := fun out => by simp [lexAux, pushWordRev]

/-- Closed text between words, `S`, which reads to the tokens `U`. -/
theorem Lexes.text {S : List Char → List Char} (U : List Tok)
    (e : ∀ cs out, lexAux (S cs) (.code []) out = lexAux cs (.code []) (U.foldl (fun o t => t :: o) out))
    (cs ts) (h : Lexes cs ts) : Lexes (S cs) (U ++ ts) := fun out => by
  have : ∀ (U out : List Tok), U.foldl (fun o t => t :: o) out = U.reverse ++ out := fun U => by induction U <;> simp_all
  rw [e, h, this]; simp

/-- What is left after a line. -/
def afterLine : List Char → Option (List Char)
  | [] => none
  | c :: cs => bif Nat.beq c.toNat 10 then some cs else afterLine cs

/-- A `//` comment. -/
theorem Lexes.comment {S : List Char → List Char} (e : ∀ cs, afterLine (S cs) = some cs) (cs ts) (h : Lexes cs ts) :
    Lexes ('/' :: '/' :: S cs) ts := fun out => by
  have : ∀ l, afterLine l = some cs → lexAux l .line out = lexAux cs (.code []) out := fun l => by
    induction l with
    | nil => simp [afterLine]
    | cons c l ih =>
      by_cases hc : c = '\n'
      · subst hc; intro h; cases h; simp [lexAux]
      · have : Nat.beq c.toNat 10 = false := by
          rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact fun h => hc (Char.toNat_inj.1 h)
        intro h
        rw [← ih (by simpa [afterLine, this] using h), lexAux.eq_def]; split <;> simp_all
  exact (this _ (e cs)).trans (h out)

/-! ## Words -/

/-- `cs ++ r`, one step a character. -/
abbrev app (cs r : List Char) : List Char := List.rec (motive := fun _ => List Char) r (fun c _ s => c :: s) cs

private theorem app_eq (cs r) : app cs r = cs ++ r := by induction cs <;> simp_all [app]

/-- Whether `cs` spell a word that is no sink, which an operand reads otherwise. -/
def named : List Char → Bool
  | [] => false
  | [c] => c != '_'
  | _ => true

/-- A word of the text: its spelling, with its characters before `r` (`run r`). -/
structure Word where
  run : List Char → List Char
  str : String
  chars : List Char
  run_eq : ∀ r, run r = app chars r
  str_eq : str = String.ofList chars
  word : ∀ c ∈ chars, isWordChar c = true
  ok : named chars = true

theorem Word.str_ne (w : Word) : w.str ≠ "_" := fun h => by
  have : w.chars = ['_'] := by simpa [w.str_eq] using congrArg String.toList h
  exact absurd w.ok (by rw [this]; decide)

theorem all_nil : ∀ c ∈ ([] : List Char), isWordChar c = true := by simp
theorem all_cons {c cs} (h : isWordChar c = true) (t : ∀ c ∈ cs, isWordChar c = true) :
    ∀ d ∈ c :: cs, isWordChar d = true := by simp_all

private theorem lexAux_char {c : Char} (hc : isWordChar c = true) (cs w out) :
    lexAux (c :: cs) (.code w) out = lexAux cs (.code (c :: w)) out := by
  have h1 : c ≠ '/' := by rintro rfl; exact absurd hc (by decide)
  have h2 : c ≠ '"' := by rintro rfl; exact absurd hc (by decide)
  have h3 : c.isWhitespace = false := by
    rw [Bool.eq_false_iff]; intro h
    simp only [Char.isWhitespace, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((rfl | rfl) | rfl) | rfl <;> exact absurd hc (by decide)
  rw [lexAux.eq_def]; split <;> simp_all

private theorem lexAux_flush {c : Char} (hc : isWordChar c = false) (cs : List Char) {w : List Char} (hw : w ≠ []) (out) :
    lexAux (c :: cs) (.code w) out = lexAux (c :: cs) (.code []) (.word (String.ofList w.reverse) :: out) := by
  have e : ∀ o, pushWordRev [] o = o := fun _ => rfl
  have e' : ∀ o, pushWordRev w o = .word (String.ofList w.reverse) :: o := fun _ => by
    cases w <;> [exact absurd rfl hw; rfl]
  by_cases h1 : c = '/'
  · subst h1
    rcases cs with _ | ⟨d, cs⟩
    · simp [lexAux, e, e', isWordChar]
    · by_cases h2 : d = '/'
      · subst h2; simp [lexAux, e, e']
      · by_cases h3 : d = '*'
        · subst h3; simp [lexAux, e, e']
        · simp [lexAux, e, e', h2, h3, hc]
  · by_cases h2 : c = '"'
    · subst h2; simp [lexAux, e, e']
    · simp [lexAux, e, e', hc, h1]

theorem Lexes.word (w : Word) (c r ts) (hc : isWordChar c = false) (h : Lexes (c :: r) ts) :
    Lexes (w.run (c :: r)) (.word w.str :: ts) := fun out => by
  have : ∀ (A : List Char), (∀ c ∈ A, isWordChar c = true) → ∀ cs v, lexAux (A ++ cs) (.code v) out = lexAux cs (.code (A.reverse ++ v)) out := by
    intro A hA; induction A with
    | nil => intros; rfl
    | cons a A ih => intro cs v; rw [List.cons_append, lexAux_char (hA a (by simp)), ih fun c hc => hA c (by simp [hc])]; simp
  rw [w.run_eq, app_eq, this _ w.word, lexAux_flush hc _ (by intro e; have := w.ok; simp_all [named]), h]
  simp [w.str_eq]

/-! ## Spelling -/

open String in
private theorem splitOnAux_char (c : Char) (l m r : List Char) (acc) :
    splitOnAux (ofList (l ++ m ++ r)) (ofList [c]) ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m⟩ 0 acc =
      acc.reverse ++ (List.splitOnPPrepend (· == c) r m.reverse).map ofList := by
  have e1 : Pos.Raw.get (ofList [c]) 0 = c := by simpa using get_of_valid [] [c]
  have e2 : Pos.Raw.next (ofList [c]) 0 = ⟨c.utf8Size⟩ := by simpa using next_of_valid [] c []
  have e3 : (Pos.Raw.mk (utf8Len [c]) ≤ ⟨c.utf8Size⟩) = True := by simp
  rw [splitOnAux.eq_def]
  simp only [List.append_assoc, atEnd_iff, rawEndPos_ofList, utf8Len_append, Pos.Raw.mk_le_mk,
    Nat.add_le_add_iff_left, (by omega : utf8Len m + utf8Len r ≤ utf8Len m ↔ utf8Len r = 0), utf8Len_eq_zero]
  split
  · subst r
    simpa using extract_of_valid l m []
  · obtain ⟨d, r, rfl⟩ := r.exists_cons_of_ne_nil ‹_›
    have g := get_of_valid (l ++ m) (d :: r)
    have n := next_of_valid (l ++ m) d r
    have x := extract_of_valid l m (d :: r)
    simp only [List.append_assoc, utf8Len_append, List.headD_cons] at g n x
    simp only [g, n, e1, e2, List.splitOnPPrepend_cons_eq_ite, e3, ite_true]
    by_cases h : d = c
    · subst h
      have : (Pos.Raw.mk (utf8Len l + utf8Len m + d.utf8Size)).unoffsetBy ⟨d.utf8Size⟩ = ⟨utf8Len l + utf8Len m⟩ := by
        simp [Pos.Raw.unoffsetBy]
      simp only [beq_self_eq_true, ite_true, this, x]
      simpa [Nat.add_assoc] using splitOnAux_char d (l ++ m ++ [d]) [] r (ofList m :: acc)
    · have : (Pos.Raw.mk (utf8Len l + utf8Len m)).unoffsetBy 0 = ⟨utf8Len l + utf8Len m⟩ := by simp [Pos.Raw.unoffsetBy]
      simp only [beq_iff_eq, h, ite_false, this, n]
      simpa [Nat.add_assoc] using splitOnAux_char c l (m ++ [d]) r acc
termination_by r.length

/-- `splitOn` at one character, of the characters. -/
def split (s d : String) : List String := match d.toList with
  | [c] => (s.toList.splitOn c).map String.ofList
  | _ => s.splitOn d

theorem split_ok : @String.splitOn = split := by
  funext s d
  unfold split; split
  · rename_i c h
    obtain rfl : d = String.ofList [c] := by rw [← h, String.ofList_toList]
    have := splitOnAux_char c [] [] s.toList []
    simp only [List.nil_append, String.ofList_toList] at this
    have e : (String.ofList [c] == "") = false := by simp
    rw [String.splitOn, e]
    exact this
  · rfl

/-- An opcode's word: no label, directive or declaration. -/
structure Op extends Word where
  parts : List String
  parts_eq : (chars.splitOn '.').map String.ofList = parts
  plain : (chars.head? != some '.' && chars.getLast? != some ':') = true

theorem endsWith_iff {s p : String} : s.endsWith p = true ↔ p.toList <:+ s.toList := by
  rw [← String.endsWith_toSlice, String.Slice.endsWith_string_iff, String.copy_toSlice]

theorem Op.splitOn (w : Op) : w.str.splitOn "." = w.parts := by
  rw [split_ok, w.str_eq, ← w.parts_eq]; simp [split]
theorem Op.nodot (w : Op) : w.str.startsWith "." = false := by
  rw [w.str_eq, String.startsWith_string_eq_false_iff]
  rintro ⟨t, h⟩
  have := w.plain
  simp only [String.toList_ofList, show ".".toList = ['.'] by decide] at h
  simp [← h] at this
theorem Op.nocolon (w : Op) : w.str.endsWith ":" = false := by
  rw [Bool.eq_false_iff, Ne, endsWith_iff, w.str_eq]
  rintro ⟨t, h⟩
  have := w.plain
  simp only [String.toList_ofList, show ":".toList = [':'] by decide] at h
  simp [← h] at this

/-- A label's word, `name:`. -/
structure Label extends Word where
  stem : List Char
  name : String
  name_eq : name = String.ofList stem
  colon : chars = stem ++ [':']
  single : (stem.getLast? != some ':') = true

theorem Label.toList (l : Label) : l.str.toList = l.stem ++ [':'] := by rw [l.str_eq, String.toList_ofList, l.colon]
theorem Label.ends (l : Label) : l.str.endsWith ":" = true := endsWith_iff.2 ⟨l.stem, l.toList.symm⟩
theorem Label.once (l : Label) : l.str.endsWith "::" = false := by
  rw [Bool.eq_false_iff, Ne, endsWith_iff, l.toList]
  rintro ⟨t, h⟩
  rw [show "::".toList = [':'] ++ [':'] by decide, ← List.append_assoc] at h
  have := l.single
  simp [← List.append_cancel_right h] at this
theorem Label.dropEnd (l : Label) : (l.str.dropEnd 1).toString = l.name :=
  String.toList_inj.1 (by simp [l.toList, l.name_eq])

end Lachesis.Text

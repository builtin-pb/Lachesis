import Tools.Decode.Items
import Tools.Decode.Names
import Tools.Decode.Strings
import Tools.Decode.Twin
/-!
# Declarations and modules by evaluation

Everything of a text but its statements and labels is read by the reader itself, run by the kernel on the tokens with the
text after them left open. What would make that slow has an equal here that is not (`itemOf_run`, `headOf_run`), and the
copies `Runs.…` of the readers use it: a long name is asked only its first byte, and a register range's names
(`Shape.rangeItems`) are never written out.
-/
namespace Lachesis.Text
open Front

/-- The special registers' names, which no declaration may give. -/
private def specials : List String := launchedNames ++ varying.map (·.1)

/-- A name with the digits at its end dropped. -/
private def stem (cs : List Char) : List Char := (cs.reverse.dropWhile Char.isDigit).reverse

open Lean Elab Term in
/-- The special names' characters, and those of their stems. -/
def specialChars : List (List Char) := by_elab do
  return toExpr (specials.map String.toList ++ specials.map (stem ·.toList)).eraseDups

private theorem specialChars_all : ∀ s ∈ specials, s.toList ∈ specialChars ∧ stem s.toList ∈ specialChars := by
  decide +kernel

/-- Whether `n` is no special register's name, and with `range` no name with digits after it is one. -/
def plain (n : String) (range : Bool) : Bool := !Nat.beq (firstByte n) 37 && !range || !specialChars.contains n.toList

private theorem plain_ok {n r} (h : plain n r = true) : n ∉ specials := fun hn => by
  have f : ∀ s ∈ specials, firstByte s = 37 := by decide +kernel
  have := (specialChars_all n hn).1
  simp_all [plain]

private theorem check_ok {ns : List String} (h : ∀ n ∈ ns, n ∉ specials) : itemOf.check ns = .ok () := by
  have : ns.find? (fun n => launchedNames.contains n || (varying.lookup n).isSome) = none := by
    rw [List.find?_eq_none]
    intro n hn
    have := h n hn
    simp only [specials, List.mem_append, not_or] at this
    have h2 : varying.lookup n = none := by
      rw [List.lookup_eq_none_iff]; intro p hp
      rw [bne_iff_ne]; rintro rfl
      exact this.2 (List.mem_map_of_mem hp)
    simp [this.1, h2]
  simp only [itemOf.check, this]; rfl

/-- `itemOf.check`, of names plainly not special. -/
def check (ns : List String) : Except String Unit := if ns.all (plain · false) then .ok () else itemOf.check ns

theorem check_run : itemOf.check = check := by
  funext ns; unfold check; split
  · rename_i h; exact check_ok fun n hn => plain_ok (List.all_eq_true.1 h n hn)
  · rfl

run_meta twin `Names [`Lachesis.Front] ``itemOf [``check_run]

/-- `itemOf`, a register range's names not written out. -/
noncomputable def item (reg : Bool) (t : PTX.Ty) (ts : List Tok) : Except String (List Item × List Tok) := match ts with
  | .word nm :: .punct '<' :: .word k :: .punct '>' :: r =>
    if reg && !nm.back.isDigit && plain nm true then do pure (Shape.rangeItems nm (← natOf k), r) else Names.Lachesis.Front.itemOf reg t ts
  | ts => Names.Lachesis.Front.itemOf reg t ts

theorem itemOf_run : itemOf = item := by
  funext reg t ts
  unfold item
  split
  · rename_i w k r
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨rfl, b⟩, p⟩ := h
      have c : ∀ n, itemOf.check (w :: (List.range n).map fun i => s!"{w}{i}") = .ok () := fun n => by
        refine check_ok fun m hm hs => ?_
        have e : ∃ D : List Char, m.toList = w.toList ++ D ∧ ∀ c ∈ D, c.isDigit := by
          rcases List.mem_cons.1 hm with rfl | hm
          · exact ⟨[], by simp⟩
          · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
            exact ⟨Nat.toDigits 10 i, by simp [toString], fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc⟩
        obtain ⟨D, e, hD⟩ := e
        have hs := (specialChars_all m hs).2
        rw [String.back_eq, String.back?_eq] at b
        rw [stem, e, List.reverse_append, List.dropWhile_append_of_pos (by simpa using hD)] at hs
        cases h : w.toList.reverse with
        | nil => simp_all [plain]
        | cons d l =>
          have h' := congrArg List.reverse h
          simp only [List.reverse_reverse] at h'
          rw [h'] at b hs
          simp at b
          simp_all [plain]
      simp only [itemOf, namesOf, b]
      cases natOf k with
      | error => rfl
      | ok n =>
        show (itemOf.check _ >>= _) = _
        rw [c n]
        simp [Shape.rangeItems, bind, Except.bind, pure, Except.pure]
    · rw [Names.Lachesis.Front.itemOf.eq]
  · rw [Names.Lachesis.Front.itemOf.eq]

/-- The words of a declaration's head that a word of it joins. -/
def headWords (w : String) : List String := (w.toList.tail.splitOn '.').map String.ofList

/-- `headOf`, a name asked only its first byte. -/
def head : List Tok → List String × List Tok
  | .word w :: ts => if Nat.beq (firstByte w) 46 && w.startsWith "." then
      let ws := headWords w
      match ws.getLast?, ts with
      | some "align", .word n :: ts => let (h, r) := head ts; (ws.dropLast ++ s!"align {n}" :: h, r)
      | _, ts => let (h, r) := head ts; (ws ++ h, r)
    else ([], .word w :: ts)
  | ts => ([], ts)

theorem headOf_run : headOf = head := by
  have f : ∀ w : String, (Nat.beq (firstByte w) 46 && w.startsWith ".") = w.startsWith "." := fun w => by
    cases h : w.startsWith "." with
    | false => simp
    | true =>
      obtain ⟨t, h⟩ := String.startsWith_string_iff.1 h
      obtain rfl : "." ++ String.ofList t = w := String.toList_inj.1 (by simpa using h)
      simp [firstByte, show ".".toByteArray.data.toList = [46] by decide]
  have g : ∀ w : String, (w.drop 1).toString.splitOn "." = headWords w := fun w => by
    rw [split_ok]; simp [split, headWords]
  funext ts
  fun_induction head ts
  all_goals simp only [f] at *; rw [headOf.eq_def]; simp only [*]
  · split <;> simp_all +zetaDelta
  · split <;> simp_all +zetaDelta
  · rfl

run_meta for c in [``targetOf, ``bodyOf.go, ``bodyOf, ``topsOf.go] do
  twin `Runs [`Lachesis.Front] c [``Shape.nat_ok, ``headOf_run, ``itemOf_run]

/-! ## Modules -/

/-- What evaluation shows of an item `U` before the tokens `P`: `read` gives what `after` gives of what follows, with `its` put
before it, but for an item it drops (a `.pragma`, a debugging directive, a prototype of the runtime's). -/
def Evals {α β : Type} (put : List β → α → α) (read after : Nat → List Tok → Except String α) (U P : List Tok) (its : List β) : Prop :=
  ∀ n ts, read (n + 1) (U ++ (P ++ ts)) = bif its.isEmpty then after n (P ++ ts) else (after n (P ++ ts)).map (put its)

private theorem Evals.map {α β : Type} {put : List β → α → α} {read after U P its} (s : Evals put read after U P its)
    (hp : ∀ r, put [] r = r) (n ts) : read (n + 1) (U ++ (P ++ ts)) = (after n (P ++ ts)).map (put its) := by
  rw [s]; cases its
  · show after n (P ++ ts) = _
    cases after n (P ++ ts) <;> simp [Except.map, hp]
  · rfl

noncomputable abbrev goBody (d n : Nat) (ts : List Tok) := Runs.Lachesis.Front.bodyOf.go n d ts

/-- An item of a body by evaluation. -/
theorem Body.run {p U p' d d' its cs cs' is rest} (h : ∀ ts, Lexes cs ts → Lexes cs' (p :: U ++ ts))
    (s : Evals (fun its r => (its ++ r.1, r.2)) (goBody d) (goBody d') (p :: U) [p'] its) :
    Body d' p' cs is rest → Body d p cs' (its ++ is) rest :=
  .step h (by rw [Runs.Lachesis.Front.bodyOf.go.eq]; exact s.map fun _ => rfl)

/-- The characters `cs` hold the module's items `tops`, from the tokens `P`. -/
def Tops (P : List Tok) (cs : List Char) (tops : List Top) : Prop := Reads (fun n ts => topsOf.go n ts = .ok tops) P cs

theorem Tops.nil : Tops [] [] [] := ⟨[], .nil, fun n _ => by cases n <;> rfl⟩

theorem Tops.skip {P cs cs' tops} (h : ∀ ts, Lexes cs ts → Lexes cs' ts) (b : Tops P cs tops) : Tops P cs' tops :=
  let ⟨ts, l, e⟩ := b; ⟨ts, h _ l, e⟩

/-- An item with nothing after it, which a debugging directive looks at. -/
theorem Tops.last {p q U its cs} (h : Lexes cs (p :: q :: U)) (s : ∀ n, Runs.Lachesis.Front.topsOf.go (n + 2) (p :: q :: U) = .ok its) :
    Tops [p] cs its := ⟨q :: U, h, fun n hn => by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp at hn; omega⟩
  rw [Runs.Lachesis.Front.topsOf.go.eq]; exact s n⟩

/-- An item without a body. -/
theorem Tops.run {p U P its cs cs' tops} (h : ∀ ts, Lexes cs ts → Lexes cs' (p :: U ++ ts))
    (s : Evals (· ++ ·) Runs.Lachesis.Front.topsOf.go Runs.Lachesis.Front.topsOf.go (p :: U) P its) :
    Tops P cs tops → Tops [p] cs' (its ++ tops) :=
  .step h fun n ts e => by
    rw [← Runs.Lachesis.Front.topsOf.go.eq] at s
    rw [s.map fun _ => rfl, e]; rfl

/-- An entry, of tokens `p :: U` to its body's brace. -/
theorem Tops.entry {p U p' P cs cs' rest is tops nm ps dirs} (h : ∀ ts, Lexes cs ts → Lexes cs' (p :: U ++ ts))
    (s : ∀ n ts, Runs.Lachesis.Front.topsOf.go (n + 1) (p :: U ++ ts) =
      ((Runs.Lachesis.Front.bodyOf ts).bind fun x => .ok (Top.entry nm ps dirs x.1, x.2)).bind
        fun y => (Runs.Lachesis.Front.topsOf.go n y.2).bind fun r => .ok (y.1 :: r))
    (b : Body 0 p' cs is rest) : Tops P rest tops → Tops [p] cs' (.entry nm ps dirs is :: tops) := fun ⟨r, l, e⟩ => by
  rw [← Runs.Lachesis.Front.topsOf.go.eq, ← Runs.Lachesis.Front.bodyOf.eq] at s
  refine Reads.step (P := [p']) (R' := fun n ts => bodyOf ts = .ok (is, P ++ r) ∧ (P ++ r).length < n) h (fun n ts e' => ?_) ?_
  · rw [s, e'.1]
    show (topsOf.go n (P ++ r)).bind _ = _
    rw [e n (Nat.le_of_lt e'.2)]; rfl
  · obtain ⟨ts, l', e'⟩ := b _ l
    exact ⟨ts, l', fun n hn => ⟨(e' _ (Nat.le_refl _)).1, Nat.lt_of_lt_of_le (e' _ (Nat.le_refl _)).2 hn⟩⟩

/-- The header, and the text whole. -/
theorem parsed {text v : String} {target : PTX.Target} {c0 c1 T P tops} (h : ∀ ts, Lexes c1 ts →
    Lexes c0 (.word ".version" :: .word v :: .word ".target" :: T ++ ts))
    (s : ∀ ts, Runs.Lachesis.Front.targetOf (T ++ (P ++ ts)) = .ok (target, P ++ ts)) (t : Tops P c1 tops)
    (e : text = String.ofList c0) : ∃ ts raw v, lex text = some (.word ".version" :: .word v :: .word ".target" :: ts) ∧
      targetOf ts = .ok (target, raw) ∧ topsOf raw = .ok tops := by
  obtain ⟨ts, l, t⟩ := t
  rw [← Runs.Lachesis.Front.targetOf.eq] at s
  exact ⟨_, _, _, e ▸ (h _ l).lex, s ts, t _ (Nat.le_refl _)⟩

end Lachesis.Text

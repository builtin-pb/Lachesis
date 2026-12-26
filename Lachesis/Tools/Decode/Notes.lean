import Tools.Decode.Names
/-! # What stands around the reading of a body: the groups, declarations and words of its items -/
namespace Lachesis.Shape
open Front

/-- What `decodeKernelText` asks of one item beside its reading: a `tcgen05` statement's group, whether it
pairs CTAs, a `setmaxnreg`'s count, the launched special registers it uses, and its declaration. -/
structure Note where
  groups : List String := []
  peers : List Unit := []
  pool : List (Bool × Nat) := []
  launched : List (String × PTX.SReg) := []
  decls : List Decl := []

def Note.add (a b : Note) : Note :=
  ⟨a.groups ++ b.groups, a.peers ++ b.peers, a.pool ++ b.pool, a.launched ++ b.launched, a.decls ++ b.decls⟩

def launchedIn (s : String) : Option (String × PTX.SReg) := (PTX.launched.lookup s).map (s, ·)

def noteOf : BItem → Note
  | .stmt st => {
      groups := (if st.op.head? == some "tcgen05" then st.ctaGroup else none).toList
      peers := if st.ctaGroup == some "cta_group::2" then [()] else []
      pool := (if st.op.head? == some "setmaxnreg" then (st.opds.head?.bind rawLit?).map ((st.op.contains "inc", ·.toNat)) else none).toList
      launched := (st.words ++ if st.clusterWindow then ["%cluster_nctarank"] else []).filterMap launchedIn }
  | .decl d => { decls := [d] }
  | _ => {}

/-- The names a body's items declare beside the variables laid out (`namedOf`). -/
def ownNames : BItem → List String
  | .decl d => if d.laid then [] else d.items.map (·.name)
  | .label l | .targets l _ => [l]
  | _ => []

/-- The items `xs` have the notes `n`; they name each of `used`, none of `U`, and declare none of `S`. -/
structure Notes (U S : List String) (xs : List BItem) (n : Note) (used : List String) : Prop where
  note : xs.foldr (fun x n => (noteOf x).add n) {} = n
  used : ∀ a ∈ used, a ∈ bodyWords xs
  not : ∀ u ∈ U, u ∉ bodyWords xs
  own : ∀ x ∈ S, x ∉ xs.flatMap ownNames

variable {U S : List String} {xs ys : List BItem} {n m : Note} {used used' : List String}

private theorem add_assoc (a b c : Note) : (a.add b).add c = a.add (b.add c) := by simp [Note.add, List.append_assoc]
private theorem empty_add (a : Note) : Note.add {} a = a := by simp [Note.add]

private theorem bodyWords_append : bodyWords (xs ++ ys) = bodyWords xs ++ bodyWords ys := by simp [bodyWords]

theorem Notes.nil : Notes U S [] {} [] := ⟨rfl, by simp, by simp [bodyWords], by simp⟩

theorem Notes.append (a : Notes U S xs n used) (b : Notes U S ys m used') : Notes U S (xs ++ ys) (n.add m) (used ++ used') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : ∀ (l : List BItem) (z : Note), l.foldr (fun x n => (noteOf x).add n) z = (l.foldr (fun x n => (noteOf x).add n) {}).add z := by
      intro l z
      induction l with
      | nil => exact (empty_add z).symm
      | cons x l ih => simp only [List.foldr_cons]; rw [ih, add_assoc]
    rw [List.foldr_append, this, a.note, b.note]
  · intro s hs
    rw [bodyWords_append, List.mem_append]
    exact (List.mem_append.1 hs).imp (a.used s) (b.used s)
  · intro u hu; rw [bodyWords_append, List.mem_append]; exact fun h => h.elim (a.not u hu) (b.not u hu)
  · intro x hx; rw [List.flatMap_append, List.mem_append]; exact fun h => h.elim (a.own x hx) (b.own x hx)

/-- One item before others. -/
private theorem Notes.cons {x : BItem} (t : Notes U S xs n used) (w : ∀ u ∈ U, u ∉ bodyWords [x]) (o : ∀ y ∈ S, y ∉ ownNames x) :
    Notes U S (x :: xs) ((noteOf x).add n) used := by
  have := Notes.append (used := []) (n := noteOf x) (xs := [x]) (U := U) (S := S)
    ⟨by simp [Note.add], by simp, w, fun y hy => by simpa using o y hy⟩ t
  simpa using this

/-- What a statement's opcode alone says of its notes, whatever its operands. -/
structure OpNote (op : List String) (groups : List String) (peers : List Unit) (window : Bool) : Prop where
  groups : ∀ g os ws, (if op.head? == some "tcgen05" then Stmt.ctaGroup ⟨g, op, os, ws⟩ else none).toList = groups
  peers : ∀ g os ws, (if Stmt.ctaGroup ⟨g, op, os, ws⟩ == some "cta_group::2" then [()] else []) = peers
  pool : (op.head? == some "setmaxnreg") = false
  window : ∀ g os ws, Stmt.clusterWindow ⟨g, op, os, ws⟩ = window

/-- An ordinary word: no launched special register, and none of `U`. -/
structure Ordinary (U : List String) (a : String) : Prop where
  launched : PTX.launched.lookup a = none
  not : ∀ u ∈ U, u ≠ a

theorem all_nil {p : String → Prop} : ∀ a ∈ ([] : List String), p a := by simp
theorem all_cons {p : String → Prop} {a : String} {l : List String} (h : p a) (t : ∀ a ∈ l, p a) : ∀ b ∈ a :: l, p b := by simpa using ⟨h, t⟩

private theorem cluster : launchedIn "%cluster_nctarank" = some ("%cluster_nctarank", .clusterNctarank) := by decide +kernel

theorem Notes.stmt {g op os ws groups peers window L} (o : OpNote op groups peers window) (w : ∀ a ∈ ws, ∀ u ∈ U, u ≠ a)
    (l : ws.filterMap launchedIn = L) (t : Notes U S xs n used) :
    Notes U S (.stmt ⟨g, op, os, ws⟩ :: xs)
      ⟨groups ++ n.groups, peers ++ n.peers, n.pool, L ++ (if window then [("%cluster_nctarank", .clusterNctarank)] else []) ++ n.launched, n.decls⟩ used := by
  have := Notes.cons (x := .stmt ⟨g, op, os, ws⟩) t (fun u hu m => w u (by simpa [bodyWords] using m) u hu rfl) (by simp [ownNames])
  have e : noteOf (.stmt ⟨g, op, os, ws⟩) = ⟨groups, peers, [], L ++ (if window then [("%cluster_nctarank", .clusterNctarank)] else []), []⟩ := by
    simp only [noteOf, o.groups, o.peers, o.window, List.filterMap_append, l, o.pool]
    cases window <;> simp [cluster]
  rw [e] at this
  simpa [Note.add] using this

/-- A statement of ordinary words whose opcode says nothing. -/
theorem Notes.quiet {g op os ws} (o : OpNote op [] [] false) (w : ∀ a ∈ ws, Ordinary U a) (t : Notes U S xs n used) :
    Notes U S (.stmt ⟨g, op, os, ws⟩ :: xs) n used := by
  have l : ws.filterMap launchedIn = [] := List.filterMap_eq_nil_iff.2 fun a h => by simp [launchedIn, (w a h).launched]
  simpa using Notes.stmt (g := g) (os := os) o (fun a h => (w a h).not) l t

/-- A statement that speaks by itself: a `setmaxnreg`. -/
theorem Notes.alone {st m} (e : noteOf (.stmt st) = m) (w : ∀ a ∈ st.words, ∀ u ∈ U, u ≠ a) (t : Notes U S xs n used) :
    Notes U S (.stmt st :: xs) (m.add n) used := by
  subst e
  exact Notes.cons t (fun u hu m => w u (by simpa [bodyWords] using m) u hu rfl) (by simp [ownNames])

/-- A word the next statement names. -/
theorem Notes.names {st a} (h : a ∈ st.words) (t : Notes U S (.stmt st :: xs) n used) : Notes U S (.stmt st :: xs) n (a :: used) :=
  ⟨t.note, by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · simp [bodyWords, h]
    · exact t.used b hb, t.not, t.own⟩

theorem Notes.open (t : Notes U S xs n used) : Notes U S (.open :: xs) n used := by
  simpa [noteOf, empty_add] using Notes.cons (x := .open) t (by simp [bodyWords]) (by simp [ownNames])

theorem Notes.close (t : Notes U S xs n used) : Notes U S (.close :: xs) n used := by
  simpa [noteOf, empty_add] using Notes.cons (x := .close) t (by simp [bodyWords]) (by simp [ownNames])

theorem Notes.label {l} (h : ∀ x ∈ S, x ≠ l) (t : Notes U S xs n used) : Notes U S (.label l :: xs) n used := by
  simpa [noteOf, empty_add] using Notes.cons (x := .label l) t (by simp [bodyWords]) (by simpa [ownNames] using fun x hx => h x hx)

theorem Notes.targets {l ls} (h : ∀ x ∈ S, x ≠ l) (t : Notes U S xs n used) : Notes U S (.targets l ls :: xs) n used := by
  simpa [noteOf, empty_add] using Notes.cons (x := .targets l ls) t (by simp [bodyWords]) (by simpa [ownNames] using fun x hx => h x hx)

theorem Notes.decl {d} (h : ∀ x ∈ S, x ∉ ownNames (.decl d)) (t : Notes U S xs n used) :
    Notes U S (.decl d :: xs) ⟨n.groups, n.peers, n.pool, n.launched, d :: n.decls⟩ used := by
  simpa [noteOf, Note.add] using Notes.cons (x := .decl d) t (by simp [bodyWords]) h

/-- No element of a declared range `w<k>` has the name `x`. -/
theorem not_ranged {x w : String} {k : Nat} {r : Option (String × Nat × Nat)} {kx kw : Nat} (hx : Is x r kx) (hw : key w = kw)
    (hw' : w.toList ≠ []) (hl : ∀ c ∈ w.toList.getLast?, ¬ c.isDigit) (hk : k ≤ 2 ^ 32) (h : r.all (fun p => !Nat.beq p.2.1 kw) = true) :
    x ∉ (rangeItems w k).map (·.name) := by
  intro m
  simp only [rangeItems, List.map_map, List.mem_map, List.mem_range, Function.comp] at m
  obtain ⟨i, hi, rfl⟩ := m
  have e := hx.spell
  rw [show rangeKey (s!"{w}{i}") = some (elt w i) from rangeKey_item hw' hl (by omega)] at e
  cases r with
  | none => simp at e
  | some p =>
    simp only [Option.map_some, Option.some.injEq] at e
    have a := (elt_inj e).1
    have := hx.num' p rfl
    rw [← a, hw] at this
    simp [this] at h

/-- A word is none of `U`, by its number. -/
theorem unlike {U : List String} {UK : List Nat} {a : String} {r k} (i : Is a r k) (hU : U.map key = UK) (h : UK.all (fun u => !Nat.beq u k) = true) :
    ∀ u ∈ U, u ≠ a := by
  rintro u hu rfl
  have := List.all_eq_true.1 h (key u) (hU ▸ List.mem_map_of_mem hu)
  rw [i.num] at this
  simp at this

theorem own_laid {S : List String} {d : Decl} (h : d.laid = true) : ∀ x ∈ S, x ∉ ownNames (.decl d) := by simp [ownNames, h]

/-- Of `S`, a name that `w`'s range may not hold: its number and spelling, against the prefix's number. -/
structure Off (kw : Nat) (x : String) : Prop where
  off : ∃ r k, Is x r k ∧ r.all (fun p => !Nat.beq p.2.1 kw) = true

theorem Off.of {kw : Nat} {x : String} {r k} (i : Is x r k) (h : r.all (fun p => !Nat.beq p.2.1 kw) = true) : Off kw x := ⟨r, k, i, h⟩

theorem map_cons_of {a : String} {l : List String} {k : Nat} {ks : List Nat} (h : key a = k) (t : l.map key = ks) : (a :: l).map key = k :: ks := by
  rw [List.map_cons, h, t]

theorem own_range {S : List String} {d : Decl} {w : String} {k kw : Nat} (hd : d.items = rangeItems w k) (hw : key w = kw)
    (hw' : (!w.toList.isEmpty && w.toList.getLast?.all (!Char.isDigit ·) && Nat.ble k 4294967296) = true) (h : ∀ x ∈ S, Off kw x) :
    ∀ x ∈ S, x ∉ ownNames (.decl d) := by
  intro x hx m
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hw'
  obtain ⟨r, kx, i, o⟩ := (h x hx).off
  simp only [ownNames, hd] at m
  split at m
  · simp at m
  · exact not_ranged i hw hw'.1.1 (by simpa [Option.all_eq_true] using hw'.1.2) (Nat.le_of_ble_eq_true hw'.2) o m

theorem own_names {S : List String} {d : Decl} {l : List String} (hd : d.items.map (·.name) = l) (h : ∀ a ∈ l, ∀ x ∈ S, x ≠ a) :
    ∀ x ∈ S, x ∉ ownNames (.decl d) := by
  intro x hx m
  simp only [ownNames, hd] at m
  split at m
  · simp at m
  · exact h x m x hx rfl

end Lachesis.Shape

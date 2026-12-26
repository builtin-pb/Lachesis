import Front.Prog
import Std.Data.String.ToNat
/-! # Names in scope, a declared range kept as a range -/
namespace Lachesis.Shape
open Front

/-- The name of a range's element (`rangeKey`). -/
def elt (w : String) (v : Nat) : String := s!"{w}<{v}>"

theorem elt_toList (w : String) (v : Nat) : (elt w v).toList = w.toList ++ '<' :: (Nat.toDigits 10 v ++ ['>']) := by
  simp [elt, toString, ToString.toString]

private theorem span_digits {D W : List Char} (hD : ∀ c ∈ D, c.isDigit) (hW : ∀ c ∈ W.head?, ¬ c.isDigit) :
    (D ++ W).takeWhile Char.isDigit = D := by
  induction D with
  | nil => cases W with
    | nil => rfl
    | cons c W => simp [hW c (by simp)]
  | cons d D ih => simp [hD d (by simp), ih fun c hc => hD c (by simp [hc])]

private theorem digit {v : Nat} {c : Char} (h : c ∈ Nat.toDigits 10 v) : c.isDigit := Nat.isDigit_of_mem_toDigits (by omega) (by omega) h

theorem elt_inj {w w' : String} {v v' : Nat} (h : elt w v = elt w' v') : w = w' ∧ v = v' := by
  have h := congrArg (·.toList.reverse) h
  simp only [elt_toList, List.reverse_append, List.reverse_cons, List.append_assoc, List.reverse_nil, List.nil_append,
    List.cons_append, List.cons.injEq, true_and] at h
  have key : ∀ (v : Nat) (w : String), ((Nat.toDigits 10 v).reverse ++ '<' :: w.toList.reverse).takeWhile Char.isDigit = (Nat.toDigits 10 v).reverse :=
    fun v w => span_digits (fun c hc => digit (by simpa using hc)) (by simp)
  have d := (key v w).symm.trans ((congrArg _ h).trans (key v' w'))
  rw [d] at h
  have h := List.append_cancel_left h
  simp only [List.cons.injEq, true_and, List.reverse_inj, String.toList_inj] at h
  refine ⟨h, ?_⟩
  rw [List.reverse_inj] at d
  rw [← Nat.ofDigitChars_ten_toDigits (n := v), d, Nat.ofDigitChars_ten_toDigits]

theorem rangeKey_spelled {W D : List Char} (hW : W ≠ []) (hl : ∀ c ∈ W.getLast?, ¬ c.isDigit) (hd : D ≠ [])
    (hD : ∀ c ∈ D, c.isDigit) : rangeKey (String.ofList (W ++ D)) = some (elt (String.ofList W) (Nat.ofDigitChars 10 D 0 % 2 ^ 32)) := by
  have e : ((String.ofList (W ++ D)).toList.reverse.takeWhile Char.isDigit) = D.reverse := by
    rw [String.toList_ofList, List.reverse_append]
    exact span_digits (by simpa using hD) (by simpa using hl)
  have n : (String.ofList D).toNat! = Nat.ofDigitChars 10 D 0 := by
    have i : (String.ofList D).isNat = true := String.isNat_of_isDigit (by simpa using hd) (by simpa using hD)
    have := String.toNat?_eq_some_ofDigitChars i
    rw [String.toList_ofList, List.filter_eq_self.2] at this
    · have j : (String.ofList D).toSlice.isNat = true := by simpa using i
      simp only [String.toNat?, String.Slice.toNat?, j, ite_true, Option.some.injEq] at this
      simp only [String.toNat!, String.Slice.toNat!, j, ite_true, this]
    · intro c hc; have := hD c hc; simp only [bne_iff_ne]; rintro rfl; revert this; decide
  unfold rangeKey
  simp only [e, List.reverse_reverse, n]
  simp [hd, hW, elt, String.length_ofList]

theorem rangeKey_elt (w : String) (v : Nat) : rangeKey (elt w v) = none := by
  unfold rangeKey
  simp only [elt_toList]
  simp


/-! ## Frames -/

/-- A number for a word, to tell two apart. -/
def key (s : String) : Nat := s.toList.foldr (fun c k => Nat.add (Nat.mul 2097152 k) c.toNat) 1

/-- A long name's number, from its bytes. -/
def bytesKey (s : String) : Nat :=
  List.rec (motive := fun _ => Nat) 1 (fun b _ k => Nat.add (Nat.mul 256 k) b.toBitVec.toFin.val) s.toByteArray.data.toList

private theorem bytes_pos : ∀ l : List UInt8, 0 < (List.rec (motive := fun _ => Nat) 1 (fun b _ k => Nat.add (Nat.mul 256 k) b.toBitVec.toFin.val) l : Nat)
  | [] => Nat.one_pos
  | b :: l => by
    have := bytes_pos l
    show 0 < 256 * _ + _
    omega

private theorem bytes_inj : ∀ l l' : List UInt8, (List.rec (motive := fun _ => Nat) 1 (fun b _ k => Nat.add (Nat.mul 256 k) b.toBitVec.toFin.val) l : Nat) =
    List.rec (motive := fun _ => Nat) 1 (fun b _ k => Nat.add (Nat.mul 256 k) b.toBitVec.toFin.val) l' → l = l'
  | [], [], _ => rfl
  | [], b :: l, h => by
    have p := bytes_pos l
    have h : 1 = 256 * _ + _ := h
    omega
  | b :: l, [], h => by
    have p := bytes_pos l
    have h : 256 * _ + _ = 1 := h
    omega
  | b :: l, b' :: l', h => by
    have h : 256 * _ + b.toBitVec.toFin.val = 256 * _ + b'.toBitVec.toFin.val := h
    have hb := b.toBitVec.toFin.isLt
    have hb' := b'.toBitVec.toFin.isLt
    have e1 : b.toBitVec.toFin.val = b'.toBitVec.toFin.val := by omega
    have e2 := bytes_inj l l' (by omega)
    subst e2
    congr 1
    exact UInt8.toBitVec_inj.1 (BitVec.eq_of_toNat_eq e1)

theorem bytesKey_inj {s t : String} (h : bytesKey s = bytesKey t) : s = t :=
  String.toByteArray_inj.1 (ByteArray.ext (Array.toList_inj.1 (bytes_inj _ _ h)))

/-- What a word is to a frame: no element's own name; the range's name, that name's number and the element it spells, if any
(`rangeKey`); and its number. -/
structure Is (a : String) (r : Option (String × Nat × Nat)) (k : Nat) : Prop where
  plain : '<' ∉ a.toList
  spell : rangeKey a = r.map fun p => elt p.1 p.2.2
  num : Shape.key a = k
  num' : ∀ p ∈ r, Shape.key p.1 = p.2.1

/-- A declaration's names in a frame: a range's elements, or one name. -/
inductive Part
  | range (w : String) (kw k n : Nat) (t : PTX.Ty)
  | one (s : String) (ks : Nat) (r : Option (String × Nat × Nat)) (b : Front.Bind)

instance : Inhabited Part := ⟨.range "" 0 0 0 .pred⟩

def Part.frame : Part → Frame
  | .range w _ k n t => (List.range k).map fun j => (elt w j, .reg (n + j) t)
  | .one s _ _ b => [(s, b)]

/-- A frame from its parts. -/
def ofParts (ps : List Part) : Frame := ps.flatMap Part.frame

theorem hasLt {w : String} {v : Nat} {s : String} (h : elt w v = s) : '<' ∈ s.toList := by rw [← h, elt_toList]; simp

theorem ne_of_key {s t : String} (h : Nat.beq (key s) (key t) = false) : s ≠ t := by
  rintro rfl; simp at h

def Part.apart : Part → Part → Bool
  | .range _ k .., .range _ k' .. => !Nat.beq k k'
  | .one _ k .., .one _ k' .. => !Nat.beq k k'
  | .range _ kw k _ _, .one _ _ r _ | .one _ _ r _, .range _ kw k _ _ => match r with
    | none => true
    | some (_, kw', v) => !Nat.beq kw kw' || Nat.ble k v

/-- Each part's numbers are its words'. -/
def Part.Ok : Part → Prop
  | .range w kw .. => key w = kw
  | .one s k r _ => Is s r k

/-- A frame that declares no name twice (`Frame.once`). -/
structure Distinct (fr : Frame) : Prop where
  nodup : (fr.map (·.1)).Nodup
  spelled : ∀ x ∈ fr, ∀ r, rangeKey x.1 = some r → ∀ y ∈ fr, y.1 ≠ r

theorem Distinct.once {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExcept String m] {fr : Frame} (h : Distinct fr) :
    (Frame.once fr : m Unit) = pure () := by
  have a : (fr.map (·.1)).find? (fun x => (fr.map (·.1)).count x > 1) = none :=
    List.find?_eq_none.2 fun x _ => by simpa using List.nodup_iff_count_le_one.1 h.nodup x
  have b : fr.find? (fun (x, _) => (rangeKey x).any fun r => fr.any (·.1 == r)) = none := by
    refine List.find?_eq_none.2 fun x hx => ?_
    cases e : rangeKey x.1 with
    | none => simp [e]
    | some r => simpa [e] using fun b hy => h.spelled x hx r e (r, b) hy rfl
  simp only [Frame.once, onceEach, a, b, pure_bind]

theorem lookup_of_mem {β : Type} {fr : List (String × β)} (h : (fr.map (·.1)).Nodup) {a : String} {b : β} (m : (a, b) ∈ fr) : fr.lookup a = some b := by
  induction fr with
  | nil => cases m
  | cons x fr ih =>
    obtain ⟨y, c⟩ := x
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 m with e | m
    · cases e; simp
    · have : a ≠ y := fun e => h.1 (e ▸ List.mem_map_of_mem (f := (·.1)) m)
      rw [List.lookup_cons, beq_eq_false_iff_ne.2 this]; exact ih h.2 m

theorem lookup_none {fr : Frame} {a : String} (h : ∀ x ∈ fr, x.1 ≠ a) : fr.lookup a = none := by
  rw [List.lookup_eq_none_iff]; exact fun p hp => by simpa using fun e => h p hp e.symm

/-- A spelled element of a range of a frame. -/
theorem Distinct.elem {fr : Frame} (h : Distinct fr) {a r : String} {b : Front.Bind} (k : rangeKey a = some r) (m : (r, b) ∈ fr) :
    fr.named a = some b := by
  have : fr.lookup a = none := lookup_none fun x hx e => h.spelled x hx r (e ▸ k) _ m rfl
  simp [Frame.named, this, k, lookup_of_mem h.nodup m]

/-- A name of its own. -/
theorem Distinct.own {fr : Frame} (h : Distinct fr) {a : String} {b : Front.Bind} (m : (a, b) ∈ fr) : fr.named a = some b := by
  simp [Frame.named, lookup_of_mem h.nodup m]

theorem mem_range {ps : List Part} {w kw k n t v} (h : Part.range w kw k n t ∈ ps) (hv : v < k) : (elt w v, .reg (n + v) t) ∈ ofParts ps :=
  List.mem_flatMap.2 ⟨_, h, List.mem_map.2 ⟨v, List.mem_range.2 hv, rfl⟩⟩

theorem mem_one {ps : List Part} {s k r b} (h : Part.one s k r b ∈ ps) : (s, b) ∈ ofParts ps :=
  List.mem_flatMap.2 ⟨_, h, .head _⟩

/-- Whether no part declares the word `a`. -/
def absent (a : String) (k : Nat) (r : Option (String × Nat × Nat)) (ps : List Part) : Bool := ps.all (Part.apart (.one a k r (.frame 1 [])) ·)

theorem apart_ne {p q : Part} (hp : p.Ok) (hq : q.Ok) (h : p.apart q = true) : ∀ x ∈ p.frame, ∀ y ∈ q.frame,
    x.1 ≠ y.1 ∧ rangeKey x.1 ≠ some y.1 ∧ rangeKey y.1 ≠ some x.1 := by
  intro x hx y hy
  cases p <;> cases q <;> simp only [Part.frame, List.mem_map, List.mem_singleton, List.mem_range] at hx hy
  case range.range w kw k n t w' kw' k' n' t' =>
    obtain ⟨j, _, rfl⟩ := hx; obtain ⟨j', _, rfl⟩ := hy
    refine ⟨fun e => ne_of_key (by rw [show key w = kw from hp, show key w' = kw' from hq]; simpa [Part.apart] using h) (elt_inj e).1, ?_, ?_⟩ <;> simp [rangeKey_elt]
  case range.one w kw k n t s ks r b =>
    obtain ⟨j, hj, rfl⟩ := hx; subst hy
    refine ⟨fun e => hq.plain (hasLt e), by simp [rangeKey_elt], ?_⟩
    rw [hq.spell]
    cases r with
    | none => simp
    | some r =>
      obtain ⟨u, ku, v⟩ := r
      simp only [Option.map_some, ne_eq, Option.some.injEq]
      intro e
      obtain ⟨rfl, rfl⟩ := elt_inj e
      have n := hq.num' _ rfl
      have n' : key u = kw := hp
      have n : kw = ku := n'.symm.trans n
      simp only [Part.apart, n, Nat.beq_refl, Bool.not_true, Bool.false_or] at h
      have := Nat.le_of_ble_eq_true h; omega
  case one.range s ks r b w kw k n t =>
    obtain ⟨j, hj, rfl⟩ := hy; subst hx
    refine ⟨fun e => hp.plain (hasLt e.symm), ?_, by simp [rangeKey_elt]⟩
    rw [hp.spell]
    cases r with
    | none => simp
    | some r =>
      obtain ⟨u, ku, v⟩ := r
      simp only [Option.map_some, ne_eq, Option.some.injEq]
      intro e
      obtain ⟨rfl, rfl⟩ := elt_inj e
      have n := hp.num' _ rfl
      have n' : key u = kw := hq
      have n : kw = ku := n'.symm.trans n
      simp only [Part.apart, n, Nat.beq_refl, Bool.not_true, Bool.false_or] at h
      have := Nat.le_of_ble_eq_true h; omega
  case one.one s ks r b s' ks' r' b' =>
    subst hx hy
    refine ⟨ne_of_key (by rw [hp.num, hq.num]; simpa [Part.apart] using h), ?_, ?_⟩
    · rw [hp.spell]; intro e
      obtain ⟨p, _, e⟩ := Option.map_eq_some_iff.1 e
      exact hq.plain (hasLt e)
    · rw [hq.spell]; intro e
      obtain ⟨p, _, e⟩ := Option.map_eq_some_iff.1 e
      exact hp.plain (hasLt e)

theorem absent_named {a r k ps} (ha : Is a r k) (hp : ∀ p ∈ ps, p.Ok) (h : absent a k r ps = true) : (ofParts ps).named a = none := by
  have : ∀ y ∈ ofParts ps, a ≠ y.1 ∧ rangeKey a ≠ some y.1 := by
    intro y hy
    obtain ⟨p, hm, hy⟩ := List.mem_flatMap.1 hy
    have := apart_ne (p := .one a k r (.frame 1 [])) ha (hp p hm) (List.all_eq_true.1 h p hm) (a, .frame 1 []) (.head _) y hy
    exact ⟨this.1, this.2.1⟩
  have l : (ofParts ps).lookup a = none := lookup_none fun x hx e => (this x hx).1 e.symm
  cases e : rangeKey a with
  | none => simp [Frame.named, l, e]
  | some r => simpa [Frame.named, l, e] using lookup_none fun x hx e' => (this x hx).2 (e' ▸ e)

theorem distinct_nil : Distinct (ofParts []) := ⟨.nil, fun _ h => nomatch h⟩

/-- A declaration joins a frame. -/
theorem Distinct.cons {p : Part} {ps : List Part} (hp : p.Ok) (hs : ∀ p ∈ ps, p.Ok) (h : Distinct (ofParts ps))
    (a : ps.all p.apart = true) : Distinct (ofParts (p :: ps)) := by
  have ne : ∀ x ∈ p.frame, ∀ y ∈ ofParts ps, x.1 ≠ y.1 ∧ rangeKey x.1 ≠ some y.1 ∧ rangeKey y.1 ≠ some x.1 := by
    intro x hx y hy
    obtain ⟨q, hq, hy⟩ := List.mem_flatMap.1 hy
    exact apart_ne hp (hs q hq) (List.all_eq_true.1 a q hq) x hx y hy
  have own : Distinct p.frame := by
    cases p with
    | range w kw k n t =>
      refine ⟨?_, ?_⟩
      · simp only [Part.frame, List.map_map]
        exact List.Nodup.map (fun a b e => (elt_inj e).2) List.nodup_range
      · intro x hx r e
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
        simp [rangeKey_elt] at e
    | one s ks r b =>
      refine ⟨by simp [Part.frame], ?_⟩
      intro x hx r' e y hy
      simp only [Part.frame, List.mem_singleton] at hx hy
      subst hx hy
      intro e'
      have hk := hp.spell
      rw [e] at hk
      obtain ⟨q, _, hk⟩ := Option.map_eq_some_iff.1 hk.symm
      exact hp.plain (hasLt (hk.trans e'.symm))
  have split : ofParts (p :: ps) = p.frame ++ ofParts ps := rfl
  rw [split]
  refine ⟨?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨own.nodup, h.nodup, ?_⟩
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
    exact (ne x' hx' y' hy').1
  · intro x hx r e y hy e'
    subst e'
    rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy
    · exact own.spelled x hx _ e y hy rfl
    · exact (ne x hx y hy).2.1 e
    · exact (ne y hy x hx).2.2 e
    · exact h.spelled x hx _ e y hy rfl

/-! ## Declarations -/

/-- The names a register range `w<k>` declares (`itemOf`). -/
def rangeItems (w : String) (k : Nat) : List Item := (List.range k).map fun i => { name := s!"{w}{i}", ranged := true }

theorem rangeKey_item {w : String} {i : Nat} (hw : w.toList ≠ []) (hl : ∀ c ∈ w.toList.getLast?, ¬ c.isDigit) (hi : i < 2 ^ 32) :
    rangeKey (toString w ++ toString i) = some (elt w i) := by
  have := rangeKey_spelled (W := w.toList) (D := Nat.toDigits 10 i) hw hl (by simp) fun c hc => digit hc
  rw [Nat.ofDigitChars_ten_toDigits, Nat.mod_eq_of_lt hi, String.ofList_toList, String.ofList_append, String.ofList_toList] at this
  simpa [Nat.repr_eq_ofList_toDigits, toString, ToString.toString] using this

theorem regNames_range {d : Decl} {w : String} {kw k n : Nat} (hv : d.vec = 1) (hd : d.items = rangeItems w k)
    (hw : w.toList ≠ []) (hl : ∀ c ∈ w.toList.getLast?, ¬ c.isDigit) (hk : k ≤ 2 ^ 32) :
    regNamesOf d n = .ok (ofParts [.range w kw k n d.ty]) := by
  simp only [regNamesOf, hv, hd, bne_self_eq_false, Bool.false_eq_true, ite_false]
  refine congrArg Except.ok ?_
  simp only [ofParts, List.flatMap_cons, List.flatMap_nil, List.append_nil, Part.frame, rangeItems]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi : i < k := by simpa using h₂
  have e : rangeKey (toString w ++ i.repr) = some (elt w i) := rangeKey_item hw hl (by omega)
  simp [e]

theorem ofParts_cons (p : Part) (ps : List Part) : ofParts (p :: ps) = p.frame ++ ofParts ps := rfl

/-! ## Words, by their characters' codes -/

/-- The word of codes `cs`. -/
def word (cs : List Nat) : String := String.ofList (cs.map Char.ofNat)

/-- A word's number, from its codes. -/
def code (cs : List Nat) : Nat := cs.foldr (fun c k => Nat.add (Nat.mul 2097152 k) c) 1

/-- A digit's code. -/
def digitC (c : Nat) : Bool := Nat.ble 48 c && Nat.ble c 57

/-- No digit's code, nor `<`'s, below 256. -/
def otherC (c : Nat) : Bool := !digitC c && !Nat.beq c 60 && Nat.ble c 255

/-- A code below 256 that is not `<`'s. -/
def plainC (c : Nat) : Bool := !Nat.beq c 60 && Nat.ble c 255

private theorem beq_false {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

private theorem toNat_ofNat {c : Nat} (h : c ≤ 255) : (Char.ofNat c).toNat = c := by
  have : c.isValidChar := .inl (by omega)
  simp [Char.ofNat, this, Char.toNat, Char.ofNatAux]

private theorem isDigit_ofNat {c : Nat} (h : c ≤ 255) : (Char.ofNat c).isDigit = digitC c := by
  have n := toNat_ofNat h
  simp only [Char.isDigit, digitC, ge_iff_le, UInt32.le_iff_toNat_le]
  have n : (Char.ofNat c).val.toNat = c := n
  rw [n]
  rfl

private theorem ne_lt {c : Nat} (h : plainC c = true) : Char.ofNat c ≠ '<' := by
  simp only [plainC, Bool.and_eq_true, Bool.not_eq_true', beq_false] at h
  intro e
  have := toNat_ofNat (Nat.le_of_ble_eq_true h.2)
  rw [e] at this
  exact h.1 this.symm

private theorem key_word {cs : List Nat} (h : ∀ c ∈ cs, c ≤ 255) : key (word cs) = code cs := by
  rw [key, word, String.toList_ofList, code]
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.foldr_cons, ih fun c hc => h c (.tail _ hc), toNat_ofNat (h c (.head _))]

private theorem digit_le {c : Nat} (h : digitC c = true) : c ≤ 255 := by
  have := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.1 h).2; omega

private theorem plain_le {c : Nat} (h : plainC c = true) : c ≤ 255 := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.1 h).2

private theorem code_ofDigits {ds : List Nat} (h : ds.all digitC = true) :
    Nat.ofDigitChars 10 (ds.map Char.ofNat) 0 = ds.foldl (fun n c => Nat.add (Nat.mul 10 n) (Nat.sub c 48)) 0 := by
  rw [Nat.ofDigitChars_eq_foldl]
  generalize 0 = n
  induction ds generalizing n with
  | nil => rfl
  | cons c ds ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, List.foldl_cons]
    rw [ih h.2, toNat_ofNat (digit_le h.1)]
    rfl

/-- `ws` (its last code first) then the digits `ds`, of value `v`; `k` and `kw` the whole word's number and the prefix's. -/
def spells (w : Nat) (ws ds : List Nat) (k kw v : Nat) : Bool :=
  Nat.beq (code (ws ++ w :: ds)) k && Nat.beq (code (ws ++ [w])) kw && ds.all digitC && !ds.isEmpty && otherC w && ws.all plainC &&
    Nat.beq (Nat.mod (ds.foldl (fun n c => Nat.add (Nat.mul 10 n) (Nat.sub c 48)) 0) 4294967296) v

theorem Is.spelled {w : Nat} {ws ds : List Nat} {k kw v : Nat} (h : spells w ws ds k kw v = true) :
    Is (word (ws ++ w :: ds)) (some (word (ws ++ [w]), kw, v)) k := by
  simp only [spells, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  simp only [otherC, Bool.and_eq_true, Bool.not_eq_true'] at h5
  obtain ⟨⟨h5, h5'⟩, h5''⟩ := h5
  have pw : plainC w = true := by simp [plainC, h5', h5'']
  have hd := List.all_eq_true.1 h3
  have hw := List.all_eq_true.1 h6
  have le : ∀ c ∈ ws ++ w :: ds, c ≤ 255 := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact plain_le (hw c hc)
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact plain_le pw
      · exact digit_le (hd c hc)
  have e : word (ws ++ w :: ds) = String.ofList ((ws ++ [w]).map Char.ofNat ++ ds.map Char.ofNat) := by simp [word]
  have dig : ∀ c ∈ ds.map Char.ofNat, c.isDigit := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hc
    rw [isDigit_ofNat (digit_le (hd n hn)), hd n hn]
  refine ⟨?_, ?_, by rw [key_word le, h1], by rintro _ ⟨⟩; rw [← h2]; exact key_word fun c hc => le c (by simp at hc ⊢; tauto)⟩
  · rw [word, String.toList_ofList]
    intro m
    obtain ⟨c, hc, e'⟩ := List.mem_map.1 m
    rcases List.mem_append.1 hc with hc | hc
    · exact ne_lt (hw c hc) e'
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact ne_lt pw e'
      · have := hd c hc
        exact ne_lt (c := c) (by
          simp only [digitC, Bool.and_eq_true] at this
          have a := Nat.le_of_ble_eq_true this.2
          simp only [plainC, Bool.and_eq_true, Bool.not_eq_true', beq_false]
          exact ⟨by omega, Nat.ble_eq_true_of_le (by omega)⟩) e'
  · rw [e, rangeKey_spelled (by simp) (by simp [isDigit_ofNat (plain_le pw), h5]) (by simpa using h4) dig, code_ofDigits h3]
    exact congrArg some (congrArg (elt _) h7)

/-- `ws` and a last code, no digit's, or digits alone. -/
def alone (ws : List Nat) (k : Nat) : Bool :=
  Nat.beq (code ws) k && ws.all plainC && (ws.getLast?.all (!digitC ·) || ws.all digitC)

theorem Is.alone {ws : List Nat} {k : Nat} (h : alone ws k = true) : Is (word ws) none k := by
  simp only [Shape.alone, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hw := List.all_eq_true.1 h2
  refine ⟨?_, ?_, by rw [key_word fun c hc => plain_le (hw c hc), h1], by simp⟩
  · rw [word, String.toList_ofList]
    intro m
    obtain ⟨c, hc, e⟩ := List.mem_map.1 m
    exact ne_lt (hw c hc) e
  · unfold rangeKey
    rcases h3 with h3 | h3
    · have e : ((word ws).toList.reverse.takeWhile Char.isDigit) = [] := by
        rw [word, String.toList_ofList, ← List.map_reverse]
        cases hr : ws.reverse with
        | nil => rfl
        | cons c r =>
          have l : ws.getLast? = some c := by rw [← List.head?_reverse, hr]; rfl
          rw [l] at h3
          have m : c ∈ ws := List.mem_of_getLast? l
          simp only [Option.all_some, Bool.not_eq_true'] at h3
          simp [isDigit_ofNat (plain_le (hw c m)), h3]
      simp [e]
    · have d := List.all_eq_true.1 h3
      have e : ((word ws).toList.reverse.takeWhile Char.isDigit) = (word ws).toList.reverse := by
        have := span_digits (D := (word ws).toList.reverse) (W := []) (by
          intro c hc
          rw [word, String.toList_ofList, List.mem_reverse] at hc
          obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hc
          rw [isDigit_ofNat (plain_le (hw n hn)), d n hn]) (by simp)
        simpa using this
      simp only [e]
      simp [word, String.length_ofList]

/-- The number of a word of codes below 256. -/
theorem key_of {ws : List Nat} {k : Nat} (h : (Nat.beq (code ws) k && ws.all (Nat.ble · 255)) = true) : key (word ws) = k := by
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  rw [key_word fun c hc => Nat.le_of_ble_eq_true (List.all_eq_true.1 h.2 c hc), h.1]

/-! ## Whole frames -/

theorem ok_nil : ∀ p ∈ ([] : List Part), p.Ok := fun _ h => nomatch h

theorem ok_cons {p : Part} {ps : List Part} (h : p.Ok) (t : ∀ p ∈ ps, p.Ok) : ∀ q ∈ p :: ps, q.Ok := by
  intro q hq; rcases List.mem_cons.1 hq with rfl | hq
  · exact h
  · exact t q hq

/-- What a name stands for in the frames `fs`, the innermost first. -/
def nameIn (fs : List Frame) (s : String) : Option Front.Bind := fs.findSome? (Frame.named · s)

theorem nameIn_here {F : Frame} {fs a b} (h : F.named a = some b) : nameIn (F :: fs) a = some b := by simp [nameIn, h]

theorem nameIn_past {F : Frame} {fs a b} (h : F.named a = none) (t : nameIn fs a = b) : nameIn (F :: fs) a = b := by simpa [nameIn, h] using t

theorem nameIn_nil {a} : nameIn [] a = none := rfl

theorem in_range {ps : List Part} {w kw k n t v a ka kw'} (d : Distinct (ofParts ps)) (h : ps[(p : Nat)]? = some (.range w kw k n t))
    (i : Is a (some (w, kw', v)) ka) (hv : Nat.ble (v + 1) k = true) : (ofParts ps).named a = some (.reg (n + v) t) :=
  d.elem i.spell (mem_range (List.mem_of_getElem? h) (Nat.le_of_ble_eq_true hv))

theorem in_one {ps : List Part} {a k r b} (d : Distinct (ofParts ps)) (h : ps[(p : Nat)]? = some (.one a k r b)) :
    (ofParts ps).named a = some b := d.own (mem_one (List.mem_of_getElem? h))

/-- `regNames_range`, by the prefix's characters. -/
theorem regNames_of {d : Decl} {W : List Char} {kw k n : Nat} (hd : d.items = rangeItems (String.ofList W) k) (hv : Nat.beq d.vec 1 = true)
    (h : (!W.isEmpty && W.getLast?.all (!Char.isDigit ·) && Nat.ble k 4294967296) = true) :
    regNamesOf d n = .ok (ofParts [.range (String.ofList W) kw k n d.ty]) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  exact regNames_range (Nat.eq_of_beq_eq_true hv) hd (by simpa using h.1.1) (by simpa [Option.all_eq_true] using h.1.2) (Nat.le_of_ble_eq_true h.2)

end Lachesis.Shape

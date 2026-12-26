import Kernels.Llama4Routing.Access

/-! # Each access by its place -/

namespace Lachesis.Llama4Routing
open Front

/-- The shared arrays. -/
inductive SV | offset | count | tile | temp
  deriving DecidableEq
def SV.var : SV → Var | .offset => offsetVar | .count => countVar | .tile => tileVar | .temp => tempVar

/-- A place: the parameter, a word of a CTA's shared array, a word of an array in global memory. -/
inductive Spot | par | sh (v : SV) (c i : Nat) | gl (x : Arr) (i : Nat)
  deriving DecidableEq

theorem mem_sh {v : Var} {c i : Nat} {l : Loc} : l ∈ sh v c i ↔ ∃ b < 4, l = .byte v.name (some (c, none)) (4 * i + b) := by
  unfold sh; simp only [List.mem_map, List.mem_range]; exact ⟨fun ⟨b, h, e⟩ => ⟨b, h, e.symm⟩, fun ⟨b, h, e⟩ => ⟨b, h, e.symm⟩⟩

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E}
  {A : Thread k → Nat → List Nat} {ts : Thread k → List Tag} {F' : Thread k → List Entry}

def Spot.Has (k : KLaunch) : Spot → Loc → Prop
  | .par, l => ∃ b, l = .byte parameter.name none b
  | .sh v c i, l => l ∈ Llama4Routing.sh v.var c i
  | .gl x i, l => x.addr k ≠ 0 ∧ i < x.len k ∧ l ∈ word k x i

theorem Spot.eq (h : Setup k d) {s s' : Spot} {l : Loc} (hs : s.Has k l) (hs' : s'.Has k l) : s = s' := by
  have g {x : Arr} {i : Nat} (hx : l ∈ word k x i) : ∃ a b, l = .heap a b := by
    obtain ⟨j, -, hl⟩ := mem_gl hx
    obtain ⟨a, B, -, -, -, rfl⟩ := allocLoc_byte hl
    exact ⟨_, _, rfl⟩
  cases s <;> cases s'
  · rfl
  · obtain ⟨_, rfl⟩ := hs; obtain ⟨_, _, h⟩ := mem_sh.1 hs'; simp at h
  · obtain ⟨_, rfl⟩ := hs; obtain ⟨_, _, h⟩ := g hs'.2.2; cases h
  · obtain ⟨_, rfl⟩ := hs'; obtain ⟨_, _, h⟩ := mem_sh.1 hs; simp at h
  · rename_i v c i v' c' i'
    obtain ⟨b, hb, rfl⟩ := mem_sh.1 hs
    obtain ⟨b', hb', e⟩ := mem_sh.1 hs'
    simp only [Loc.byte.injEq, Option.some.injEq, Prod.mk.injEq, and_true] at e
    obtain ⟨e1, rfl, e2⟩ := e
    obtain rfl : i = i' := by omega
    cases v <;> cases v' <;> first | rfl | (exact absurd e1 (by decide))
  · obtain ⟨_, _, rfl⟩ := mem_sh.1 hs; obtain ⟨_, _, h⟩ := g hs'.2.2; cases h
  · obtain ⟨_, rfl⟩ := hs'; obtain ⟨_, _, h⟩ := g hs.2.2; cases h
  · obtain ⟨_, _, rfl⟩ := mem_sh.1 hs'; obtain ⟨_, _, h⟩ := g hs.2.2; cases h
  · rename_i x i x' i'
    obtain ⟨h0, h1, h2⟩ := hs
    obtain ⟨h0', h1', h2'⟩ := hs'
    obtain ⟨j, hj, hl⟩ := mem_gl h2
    obtain ⟨j', hj', hl'⟩ := mem_gl h2'
    have e := KLaunch.allocLoc_inj hl hl'
    by_cases hx : x = x'
    · subst hx; congr 1; omega
    · have := h.host.apart x x' hx h0 h0'
      unfold Apart at this; omega

/-- The expert of the thread's token `j` in iteration `it`, and the token's rank. -/
abbrev ex (k : KLaunch) (A : Thread k → Nat → List Nat) (t : Thread k) (it j : Nat) : Nat := (got k t.2 (A t) it (blk k t.1 it) j).1
abbrev tk (k : KLaunch) (t : Thread k) (it j : Nat) : Nat := tok t.2 (blk k t.1 it) j
abbrev pl (k : KLaunch) (A : Thread k → Nat → List Nat) (t : Thread k) (it j : Nat) : Nat := placed k t.2 (A t) it (blk k t.1 it) j

section
variable (k : KLaunch) (runs : Thread k → List (StepOut Loc)) (A : Thread k → Nat → List Nat) (ts : Thread k → List Tag)

/-- **What a thread does at a place**, in record `i`. -/
inductive Use (t : Thread k) (i : Nat) : Spot → Fp → Op Empty .thread → Prop
  | par {fp v} (hne : fp ≠ []) (h : ∀ l ∈ fp, ∃ b, l = .byte parameter.name none b) : Use t i .par fp (.read .weak .ret v)
  | count {v} (ht : t.2.val < experts k) (r : rnd (runs t) i = 0) (g : (ts t)[i]? = some (.did 1)) (hv : Loaded 4 v (ans (A t) 1)) : Use t i (.gl .counts t.2) (word k .counts t.2) (.read .weak .ret v)
  | putTemp (ht : t.2.val % 32 = 31) (r : rnd (runs t) i = 0) (g : (ts t)[i]? = some (.did 7)) :
      Use t i (.sh .temp t.1 (t.2 / 32)) (sh tempVar t.1 (t.2 / 32)) (.write .weak ((part k t.2 (A t) 5 % 2 ^ 32)))
  | temp {j v} (hj : j < 4) (r : rnd (runs t) i = 1) (g : (ts t)[i]? = some (.did 9)) (hv : Loaded 4 v ((A t 9).getD j 0)) : Use t i (.sh .temp t.1 j) (sh tempVar t.1 j) (.read .weak .ret v)
  | putOff (ht : t.2.val < experts k) (r : rnd (runs t) i = 1) (g : (ts t)[i]? = some (.did 10)) :
      Use t i (.sh .offset t.1 t.2) (sh offsetVar t.1 t.2) (.write .weak ((off k t.2 (A t) * tile k % 2 ^ 32)))
  | size (hc : t.1.val = 0) (hw : ans (A t) 0 % 2 ^ 32 = 3) (hl : k.leader t.1 (t.2 / 32) full % 32 = t.2 % 32) (r : rnd (runs t) i = 2) (g : (ts t)[i]? = some (.free 13)) : Use t i (.gl .size 0) (word k .size 0) (.write .weak (tot (A t) * tile k % 2 ^ 32))
  | tiles (hc : t.1.val = 0) (hw : ans (A t) 0 % 2 ^ 32 = 3) (hl : k.leader t.1 (t.2 / 32) full % 32 = t.2 % 32) (r : rnd (runs t) i = 2) (g : (ts t)[i]? = some (.free 13)) : Use t i (.gl .tiles 0) (word k .tiles 0) (.write .weak (tot (A t)))
  | batch {z b} (ht : t.2.val < experts k) (r : rnd (runs t) i = 2) (g : (ts t)[i]? = some (.free 14)) (hm : Tile k t.1 (cnt k t.2 (A t)) (off k t.2 (A t)) b z) :
      Use t i (.gl .batch z) (word k .batch z) (.write .weak (batchOf k t.2))
  | limit {z b} (ht : t.2.val < experts k) (r : rnd (runs t) i = 2) (g : (ts t)[i]? = some (.free 14)) (hm : Tile k t.1 (cnt k t.2 (A t)) (off k t.2 (A t)) b z) :
      Use t i (.gl .limit z) (word k .limit z) (.write .weak (limitOf k (cnt k t.2 (A t)) (off k t.2 (A t)) z))
  | pad {z p b} (ht : t.2.val < experts k) (r : rnd (runs t) i = 2) (g : (ts t)[i]? = some (.free 14)) (hm : Tile k t.1 (cnt k t.2 (A t)) (off k t.2 (A t)) b z)
      (h5 : padFrom k (cnt k t.2 (A t)) (off k t.2 (A t)) z ≤ p) (h6 : p < (z + 1) * tile k) : Use t i (.gl .tokenAt p) (word k .tokenAt p) (.write .weak (2 ^ 32 - 1))
  | clear {it} (hb : blk k t.1 it < blocks k) (ht : t.2.val < experts k) (r : rnd (runs t) i = Z t.1 it) (g : (ts t)[i]? = some (.did (base it + 1))) :
      Use t i (.sh .count t.1 t.2) (sh countVar t.1 t.2) (.write .weak 0)
  | half {it j v} (hb : blk k t.1 it < blocks k) (hj : j < 8) (hk : tk k t it j < tokens k) (r : rnd (runs t) i = Z t.1 it + 1) (g : (ts t)[i]? = some (.did (base it + 3 + 2 * j)))
      (hv : Loaded 2 v (ans (A t) (base it + 3 + 2 * j))) : Use t i (.gl .packed (tk k t it j)) (half k (tk k t it j)) (.read .weak .ret v)
  | tick {it j v} (hb : blk k t.1 it < blocks k) (hj : j < 8) (hk : tk k t it j < tokens k) (hl : Local k (ex k A t it j)) (r : rnd (runs t) i = Z t.1 it + 1) (g : (ts t)[i]? = some (.did (base it + 4 + 2 * j)))
      (hv : Loaded 4 v (ans (A t) (base it + 4 + 2 * j))) :
      Use t i (.sh .count t.1 (ex k A t it j)) (sh countVar t.1 (ex k A t it j)) (.rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) v)
  | sum {it v} (hb : blk k t.1 it < blocks k) (ht : t.2.val < experts k) (r : rnd (runs t) i = Z t.1 it + 2) (g : (ts t)[i]? = some (.did (base it + 20)))
      (hv : Loaded 4 v (ans (A t) (base it + 20))) : Use t i (.sh .count t.1 t.2) (sh countVar t.1 t.2) (.read .weak .ret v)
  | add {it v} (hb : blk k t.1 it < blocks k) (ht : t.2.val < experts k) (r : rnd (runs t) i = Z t.1 it + 2) (g : (ts t)[i]? = some (.did (base it + 21)))
      (hv : Loaded 4 v (ans (A t) (base it + 21))) :
      Use t i (.gl .counts (experts k + t.2)) (word k .counts (experts k + t.2)) (.rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [ans (A t) (base it + 20) % 2 ^ 32] 4) (some .ret) v)
  | getOff {it v} (hb : blk k t.1 it < blocks k) (ht : t.2.val < experts k) (r : rnd (runs t) i = Z t.1 it + 2) (g : (ts t)[i]? = some (.did (base it + 22)))
      (hv : Loaded 4 v (ans (A t) (base it + 22))) : Use t i (.sh .offset t.1 t.2) (sh offsetVar t.1 t.2) (.read .weak .ret v)
  | putTile {it} (hb : blk k t.1 it < blocks k) (ht : t.2.val < experts k) (r : rnd (runs t) i = Z t.1 it + 2) (g : (ts t)[i]? = some (.did (base it + 23))) :
      Use t i (.sh .tile t.1 t.2) (sh tileVar t.1 t.2) (.write .weak (((ans (A t) (base it + 22) + ans (A t) (base it + 21)) % 2 ^ 32)))
  | getTile {it j v} (hb : blk k t.1 it < blocks k) (hj : j < 8) (hk : tk k t it j < tokens k) (hl : Local k (ex k A t it j)) (r : rnd (runs t) i = Z t.1 it + 3) (g : (ts t)[i]? = some (.did (base it + 25 + 2 * j)))
      (hv : Loaded 4 v (ans (A t) (base it + 25 + 2 * j))) : Use t i (.sh .tile t.1 (ex k A t it j)) (sh tileVar t.1 (ex k A t it j)) (.read .weak .ret v)
  | place {it j} (hb : blk k t.1 it < blocks k) (hj : j < 8) (hk : tk k t it j < tokens k) (r : rnd (runs t) i = Z t.1 it + 3) (g : (ts t)[i]? = some (.free (base it + 26 + 2 * j))) :
      Use t i (.gl .placeOf (tk k t it j)) (word k .placeOf (tk k t it j)) (.write .weak (if Local k (ex k A t it j) then pl k A t it j else 2 ^ 32 - 1))
  | token {x it j} (hx : x = .indexAt ∨ x = .tokenAt) (hb : blk k t.1 it < blocks k) (hj : j < 8) (hk : tk k t it j < tokens k) (hl : Local k (ex k A t it j)) (r : rnd (runs t) i = Z t.1 it + 3) (g : (ts t)[i]? = some (.free (base it + 26 + 2 * j))) :
      Use t i (.gl x (pl k A t it j)) (word k x (pl k A t it j)) (.write .weak (tk k t it j))
end

theorem given_packed (h : Contract k) : Arr.packed.addr k ≠ 0 := fun e => by have := h.given _ e; simp at this
theorem given_counts (h : Contract k) : Arr.counts.addr k ≠ 0 := fun e => by have := h.given _ e; simp at this

/-- The bytes of a range of a buffer, one by one. -/
theorem gl_spec (h : Setup k d) {q n a w : Nat} (hb : k.Buffer q n) (hq : q ≤ a) (hn : a + w ≤ q + n) : ∃ f : Nat → Loc, gl k a w = (List.range w).map f ∧ ∀ j < w, k.allocLoc 1 (a + j) = some (f j) := by
  obtain ⟨A, hA, hlo, hhi⟩ := hb
  obtain ⟨i, hidx⟩ := List.mem_iff_getElem?.1 hA
  have hdis := h.admits.apart
  have e : ∀ j < w, k.allocLoc 1 (a + j) = some (.heap i (a + j - A.base)) := fun j hj =>
    allocLoc_eq k hidx (by omega) (by omega) (Nat.mod_one _) Nat.one_pos fun b B hB hne => hdis b i B A hB hidx hne
  exact ⟨_, by rw [gl, mapM_some fun j hj => e j (List.mem_range.1 hj), Option.getD_some], e⟩

theorem word_spec (h : Setup k d) {x : Arr} (hx : x.addr k ≠ 0) {i : Nat} (hi : i < x.len k) : ∃ f : Nat → Loc, word k x i = (List.range 4).map f ∧ ∀ j < 4, k.allocLoc 1 (x.addr k + 4 * i + j) = some (f j) :=
  gl_spec h (h.host.arrays x hx).2 (by omega) (by omega)

theorem half_spec (h : Setup k d) {i : Nat} (hi : i < tokens k) : ∃ f : Nat → Loc, half k i = (List.range 2).map f ∧ ∀ j < 2, k.allocLoc 1 (Arr.packed.addr k + 4 * i + 2 + j) = some (f j) :=
  gl_spec h (h.host.arrays _ (given_packed h.host)).2 (by omega) (by change _ ≤ _ + 4 * tokens k; omega)

theorem mem_half (h : Setup k d) {i : Nat} (hi : i < tokens k) {l : Loc} (hl : l ∈ half k i) : (Spot.gl .packed i).Has k l := by
  have h0 := given_packed h.host
  refine ⟨h0, hi, ?_⟩
  obtain ⟨j, hj, hl⟩ := mem_gl hl
  obtain ⟨f, e, hf⟩ := word_spec h h0 (x := .packed) hi
  rw [e]
  have := hf (2 + j) (by omega)
  rw [← Nat.add_assoc, hl] at this
  exact List.mem_map.2 ⟨2 + j, List.mem_range.2 (by omega), (Option.some.inj this).symm⟩

theorem body_cases {c t it b p m : Nat} {A : Nat → List Nat} {x : Entry} (h : x ∈ bodyE k c t A it b p m) :
    (t < experts k ∧ x = ⟨base it + 1, p, m, .act (.st (sh countVar c t) 0) (A (base it + 1))⟩) ∨ x.item.bars = 1 ∨
    (∃ j < 8, tok t b j < tokens k ∧ (x = ⟨base it + 3 + 2 * j, p + 1, m + 1, .act (.ld 2 [half k (tok t b j)]) (A (base it + 3 + 2 * j))⟩ ∨
      Local k (got k t A it b j).1 ∧ x = ⟨base it + 4 + 2 * j, p + 1, m + 1, .act (.atom (sh countVar c (got k t A it b j).1) 1) (A (base it + 4 + 2 * j))⟩)) ∨
    (t < experts k ∧ (x = ⟨base it + 20, p + 2, m + 2, .act (.ld 4 [sh countVar c t]) (A (base it + 20))⟩ ∨ x = ⟨base it + 21, p + 2, m + 2, .act (.atom (word k .counts (experts k + t)) (ans A (base it + 20) % 2 ^ 32)) (A (base it + 21))⟩ ∨
      x = ⟨base it + 22, p + 2, m + 2, .act (.ld 4 [sh offsetVar c t]) (A (base it + 22))⟩ ∨ x = ⟨base it + 23, p + 2, m + 2, .act (.st (sh tileVar c t) ((ans A (base it + 22) + ans A (base it + 21)) % 2 ^ 32)) (A (base it + 23))⟩)) ∨
    (∃ j < 8, tok t b j < tokens k ∧ (Local k (got k t A it b j).1 ∧ x = ⟨base it + 25 + 2 * j, p + 3, m + 3, .act (.ld 4 [sh tileVar c (got k t A it b j).1]) (A (base it + 25 + 2 * j))⟩ ∨
      x = ⟨base it + 26 + 2 * j, p + 3, m + 3, .free (TokenRegion k (tok t b j) (if Local k (got k t A it b j).1 then some (placed k t A it b j) else none)) noWords⟩)) := by
  simp only [bodyE, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton, List.mem_ite_nil_right] at h
  rcases h with ((((((h | h) | ⟨j, hj, h⟩) | h) | h) | h) | ⟨j, hj, h⟩)
  · exact .inl h
  · exact .inr (.inl (by rw [h]; rfl))
  · unfold tickE at h
    split at h
    · rename_i ht
      simp only [List.mem_cons, List.mem_ite_nil_right, List.not_mem_nil, or_false] at h
      exact .inr (.inr (.inl ⟨j, hj, ht, h⟩))
    · cases h
  · exact .inr (.inl (by rw [h]; rfl))
  · unfold tallyE at h
    split at h
    · rename_i ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact .inr (.inr (.inr (.inl ⟨ht, h⟩)))
    · cases h
  · exact .inr (.inl (by rw [h]; rfl))
  · unfold seekE at h
    split at h
    · rename_i ht
      refine .inr (.inr (.inr (.inr ⟨j, hj, ht, ?_⟩)))
      split at h
      · rename_i hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact .inl ⟨hl, h⟩
        · exact .inr (by rw [ite_eq_left hl]; exact h)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rename_i hl; exact .inr (by rw [ite_eq_right hl]; exact h)
    · cases h

theorem head_one {c t : Nat} {A : Nat → List Nat} {x : Entry} (h : x ∈ headE k c t A) :
    (∃ s a b, x.item = .act (.shfl s a b) (A x.label)) ∨ (∃ s, x.item = .act (.elect s) (A x.label)) ∨ x.item.bars = 1 ∨ (t < experts k ∧ x = ⟨1, 0, 1, .act (.ld 4 [word k .counts t]) (A 1)⟩) ∨
    (t % 32 = 31 ∧ x = ⟨7, 0, 6, .act (.st (sh tempVar c (t / 32)) (part k t A 5 % 2 ^ 32)) (A 7)⟩) ∨
    x = ⟨9, 1, 7, .act (.ld 4 [sh tempVar c 0, sh tempVar c 1, sh tempVar c 2, sh tempVar c 3]) (A 9)⟩ ∨
    (t < experts k ∧ x = ⟨10, 1, 7, .act (.st (sh offsetVar c t) (off k t A * tile k % 2 ^ 32)) (A 10)⟩) ∨
    ((c = 0 ∧ ans A 0 % 2 ^ 32 = 3) ∧ k.leader c (t / 32) full % 32 = t % 32 ∧ x = ⟨13, 2, 9, .free (SizeRegion k (tot A)) noWords⟩) ∨
    (t < experts k ∧ ∃ m, x = ⟨14, 2, m, .free (TileRegion k c t (cnt k t A) (off k t A)) noWords⟩) := by
  simp only [headE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_right] at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · subst h; exact .inl ⟨_, _, _, rfl⟩
  · exact .inr (.inr (.inr (.inl h)))
  · rcases h with h | h | h | h | h <;> subst h <;> exact .inl ⟨_, _, _, rfl⟩
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · rcases h with h | h
    · subst h; exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · subst h; exact .inr (.inr (.inl rfl))
  · obtain ⟨hc, h | h⟩ := h
    · subst h; exact .inr (.inl ⟨_, rfl⟩)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hc, h⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h.1, _, h.2⟩)))))))

namespace World
variable (W : World k d runs G A ts F') {t t' : Thread k} {i i' : Nat} {e e' : E} {l : Loc} {fp fp' : Fp} {o o' : Op Empty .thread} {s : Spot}
include W

theorem grid_pos : 0 < k.grid.1 := by rw [W.set.host.grid1]; have := W.set.host.blocks_pos; omega

/-- **Every access of bytes is one of these**, at its place. -/
theorem acc_use (hacc : Acc k A ts t i fp o) : ∃ s, ((∀ l' ∈ fp, s.Has k l') ∧ fp ≠ []) ∧ Use k runs A ts t i s fp o := by
  have hc0 := given_counts W.set.host
  have ht := W.set.tid t
  have hw {x : Arr} {i : Nat} (hx : x.addr k ≠ 0) (hi : i < x.len k) : (∀ l' ∈ word k x i, (Spot.gl x i).Has k l') ∧ word k x i ≠ [] := ⟨fun l' hl' => ⟨hx, hi, hl'⟩, by obtain ⟨f, hf, -⟩ := word_spec W.set hx hi; rw [hf]; simp⟩
  cases hacc with
  | quiet hne h => exact ⟨.par, ⟨h, hne⟩, .par hne h⟩
  | @free x R D fp n hx hi hg h =>
    have r := W.round_of hx (.inr hg)
    rcases trace_mem W.grid_pos hx with h1 | ⟨it, m, hb, h1⟩ | h1
    · rcases head_one h1 with ⟨_, _, _, h1⟩ | ⟨_, h1⟩ | h1 | ⟨hE', rfl⟩ | ⟨hq, rfl⟩ | rfl | ⟨hE', rfl⟩ | ⟨⟨hz, hw3⟩, hl', rfl⟩ | ⟨hE', _, rfl⟩
      all_goals first | (rw [hi] at h1; cases h1; done) | (cases hi; done) | skip
      · cases hi
        rcases h with ⟨⟨h0, rfl⟩, rfl⟩ | ⟨⟨h0, rfl⟩, rfl⟩
        · exact ⟨_, hw h0 Nat.one_pos, .size hz hw3 hl' r hg⟩
        · exact ⟨_, hw h0 Nat.one_pos, .tiles hz hw3 hl' r hg⟩
      · cases hi
        obtain ⟨b, z, hm, ⟨⟨h0, rfl⟩, rfl⟩ | ⟨⟨h0, rfl⟩, rfl⟩ | ⟨p, h5, h6, ⟨h0, rfl⟩, rfl⟩⟩ := h
        · exact ⟨_, hw h0 hm.most, .batch hE' r hg hm⟩
        · exact ⟨_, hw h0 hm.most, .limit hE' r hg hm⟩
        · exact ⟨_, hw h0 (h6.trans_le (Nat.mul_le_mul_right _ hm.most)), .pad hE' r hg hm h5 h6⟩
    · rcases body_cases h1 with ⟨hE', rfl⟩ | h1 | ⟨j', hj', hk, rfl | ⟨hL, rfl⟩⟩ | ⟨hE', rfl | rfl | rfl | rfl⟩ | ⟨j', hj', hk, ⟨hL, rfl⟩ | rfl⟩
      all_goals first | (rw [hi] at h1; cases h1; done) | (cases hi; done) | skip
      · cases hi
        rcases h with ⟨⟨h0, rfl⟩, rfl⟩ | ⟨p, hq, hp, h, rfl⟩
        · refine ⟨_, hw h0 hk, ?_⟩
          have := Use.place (A := A) (ts := ts) (runs := runs) hb hj' hk r hg
          by_cases hL : Local k (ex k A t it j')
          · rw [ite_eq_left hL] at this ⊢; exact this
          · rw [ite_eq_right hL] at this ⊢; exact this
        · by_cases hL : Local k (ex k A t it j')
          · rw [ite_eq_left hL] at hq
            obtain rfl := Option.some.inj hq
            rcases h with ⟨h0, rfl⟩ | ⟨h0, rfl⟩
            · exact ⟨_, hw h0 hp, .token (.inl rfl) hb hj' hk hL r hg⟩
            · exact ⟨_, hw h0 hp, .token (.inr rfl) hb hj' hk hL r hg⟩
          · rw [ite_eq_right hL] at hq; cases hq
    · rw [hi] at h1; cases h1
  | @ld x w fps as j fp v a hx hi hg hf ha hld =>
    have r := W.round_of hx (.inl hg)
    have one {fp' : Fp} {σ : Nat} (hf : [fp'][j]? = some fp) (ha : (A t σ)[j]? = some a) : fp = fp' ∧ a = ans (A t) σ := by
      rcases j with _ | j
      · refine ⟨(Option.some.inj hf).symm, ?_⟩
        rw [ans, List.headD_eq_head?_getD, List.head?_eq_getElem?, ha]; rfl
      · simp at hf
    rcases trace_mem W.grid_pos hx with h1 | ⟨it, m, hb, h1⟩ | h1
    · rcases head_one h1 with ⟨_, _, _, h1⟩ | ⟨_, h1⟩ | h1 | ⟨hE', rfl⟩ | ⟨hq, rfl⟩ | rfl | ⟨hE', rfl⟩ | ⟨⟨hz, hw3⟩, hl', rfl⟩ | ⟨hE', _, rfl⟩
      all_goals first | (rw [hi] at h1; cases h1; done) | (cases hi; done) | skip
      · cases hi
        obtain ⟨rfl, rfl⟩ := one hf ha
        exact ⟨_, hw hc0 (show _ < 2 * experts k by omega), .count hE' r hg hld⟩
      · cases hi
        have h4 : (A t 9).getD j 0 = a := by rw [List.getD_eq_getElem?_getD, ha]; rfl
        subst h4
        rcases j with _ | _ | _ | _ | j
        · cases hf; refine ⟨_, ?_, .temp (j := 0) (by omega) r hg hld⟩; exact ⟨fun _ h => h, by simp [sh]⟩
        · cases hf; refine ⟨_, ?_, .temp (j := 1) (by omega) r hg hld⟩; exact ⟨fun _ h => h, by simp [sh]⟩
        · cases hf; refine ⟨_, ?_, .temp (j := 2) (by omega) r hg hld⟩; exact ⟨fun _ h => h, by simp [sh]⟩
        · cases hf; refine ⟨_, ?_, .temp (j := 3) (by omega) r hg hld⟩; exact ⟨fun _ h => h, by simp [sh]⟩
        · simp at hf
    · rcases body_cases h1 with ⟨hE', rfl⟩ | h1 | ⟨j', hj', hk, rfl | ⟨hL, rfl⟩⟩ | ⟨hE', rfl | rfl | rfl | rfl⟩ | ⟨j', hj', hk, ⟨hL, rfl⟩ | rfl⟩
      all_goals first | (rw [hi] at h1; cases h1; done) | (cases hi; done) | skip
      · cases hi
        obtain ⟨rfl, rfl⟩ := one hf ha
        exact ⟨_, ⟨fun _ => mem_half W.set hk, by obtain ⟨f, hf, -⟩ := half_spec W.set hk; rw [hf]; simp⟩, .half hb hj' hk r hg hld⟩
      · cases hi
        obtain ⟨rfl, rfl⟩ := one hf ha
        refine ⟨_, ?_, .sum hb hE' r hg hld⟩; exact ⟨fun _ h => h, by simp [sh]⟩
      · cases hi
        obtain ⟨rfl, rfl⟩ := one hf ha
        refine ⟨_, ?_, .getOff hb hE' r hg hld⟩; exact ⟨fun _ h => h, by simp [sh]⟩
      · cases hi
        obtain ⟨rfl, rfl⟩ := one hf ha
        refine ⟨_, ?_, .getTile hb hj' hk hL r hg hld⟩; exact ⟨fun _ h => h, by simp [sh]⟩
    · rw [hi] at h1; cases h1
  | @st x fp n as hx hi hg =>
    have r := W.round_of hx (.inl hg)
    rcases trace_mem W.grid_pos hx with h1 | ⟨it, m, hb, h1⟩ | h1
    · rcases head_one h1 with ⟨_, _, _, h1⟩ | ⟨_, h1⟩ | h1 | ⟨hE', rfl⟩ | ⟨hq, rfl⟩ | rfl | ⟨hE', rfl⟩ | ⟨⟨hz, hw3⟩, hl', rfl⟩ | ⟨hE', _, rfl⟩
      all_goals first | (rw [hi] at h1; cases h1; done) | (cases hi; done) | skip
      · cases hi; refine ⟨_, ?_, .putTemp hq r hg⟩; exact ⟨fun _ h => h, by simp [sh]⟩
      · cases hi; refine ⟨_, ?_, .putOff hE' r hg⟩; exact ⟨fun _ h => h, by simp [sh]⟩
    · rcases body_cases h1 with ⟨hE', rfl⟩ | h1 | ⟨j', hj', hk, rfl | ⟨hL, rfl⟩⟩ | ⟨hE', rfl | rfl | rfl | rfl⟩ | ⟨j', hj', hk, ⟨hL, rfl⟩ | rfl⟩
      all_goals first | (rw [hi] at h1; cases h1; done) | (cases hi; done) | skip
      · cases hi; refine ⟨_, ?_, .clear hb hE' r hg⟩; exact ⟨fun _ h => h, by simp [sh]⟩
      · cases hi; refine ⟨_, ?_, .putTile hb hE' r hg⟩; exact ⟨fun _ h => h, by simp [sh]⟩
    · rw [hi] at h1; cases h1
  | @atom x fp n v a hx hi hg hld =>
    have r := W.round_of hx (.inl hg)
    have one {σ : Nat} (ha : A t σ = [a]) : a = ans (A t) σ := by rw [ans, ha]; rfl
    rcases trace_mem W.grid_pos hx with h1 | ⟨it, m, hb, h1⟩ | h1
    · rcases head_one h1 with ⟨_, _, _, h1⟩ | ⟨_, h1⟩ | h1 | ⟨hE', rfl⟩ | ⟨hq, rfl⟩ | rfl | ⟨hE', rfl⟩ | ⟨⟨hz, hw3⟩, hl', rfl⟩ | ⟨hE', _, rfl⟩
      all_goals first | (rw [hi] at h1; cases h1; done) | (cases hi; done) | skip
    · rcases body_cases h1 with ⟨hE', rfl⟩ | h1 | ⟨j', hj', hk, rfl | ⟨hL, rfl⟩⟩ | ⟨hE', rfl | rfl | rfl | rfl⟩ | ⟨j', hj', hk, ⟨hL, rfl⟩ | rfl⟩
      all_goals first | (rw [hi] at h1; cases h1; done) | (cases hi; done) | skip
      · simp only [Item.act.injEq, Act.atom.injEq] at hi
        obtain ⟨⟨rfl, rfl⟩, hi⟩ := hi
        rw [one hi] at hld; refine ⟨_, ?_, .tick hb hj' hk hL r hg hld⟩; exact ⟨fun _ h => h, by simp [sh]⟩
      · simp only [Item.act.injEq, Act.atom.injEq] at hi
        obtain ⟨⟨rfl, rfl⟩, hi⟩ := hi
        rw [one hi] at hld; exact ⟨_, hw hc0 (show _ < 2 * experts k by omega), .add hb hE' r hg hld⟩
    · rw [hi] at h1; cases h1

theorem use (hi : ¬G.IsInit e) (hm : G.IsMemOp e) (hl : G.In e l) {p} (hp : l.ByteAt p) :
    ∃ t i s fp o, G.ev e = .own t (t, i) 0 (.acc ⟨fp, o⟩) ∧ l ∈ fp ∧ (∀ l' ∈ fp, s.Has k l') ∧ Acc k A ts t i fp o ∧ Use k runs A ts t i s fp o := by
  obtain ⟨t, i, fp, o, hev, hl, hacc⟩ := W.access hi hm hl hp
  obtain ⟨s, ⟨hs, -⟩, hu⟩ := W.acc_use hacc
  exact ⟨t, i, s, fp, o, hev, hl, hs, hacc, hu⟩

end World
#print axioms World.use
end Lachesis.Llama4Routing

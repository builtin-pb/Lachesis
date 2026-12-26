import Kernels.MegaMoeEightGpus.Order
import Kernels.MegaMoeEightGpus.OrderPlaces

/-!
# Whose bytes an access can touch

A launch's parameters, shared and Tensor Memory and words are named by its own threads alone; and of global memory each launch reaches the memories that its allocations map, so that what a writer copies from is touched by that writer alone (`Run.source_alone`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

/-- The byte that a place names. -/
def byteOf (S : Launches) (l : Loc) : Loc := ((S.host.mapped.get rfl) l).1

theorem byteOf_heap {S : Launches} (κ : Fin S.launches.length) (j b : Nat) : byteOf S (some κ.val, .heap j b) = (none, .heap (S.launches[κ].memory j) b) := by
  show (match (some κ.val).bind (S.launches[·]?) with | some g => ((none, .heap (g.memory j) b), (g.ℓ.allocs[j]?).elim ((g.multi[j - g.ℓ.allocs.length]?).elim 0 (·.1)) (·.base)) | none => ((some κ.val, .heap j b), 0) : Loc × Nat).1 = _
  rw [show (some κ.val).bind (S.launches[·]?) = some S.launches[κ] from List.getElem?_eq_getElem κ.isLt]

theorem byteOf_own {S : Launches} {o : Option Nat} {l : Front.Loc} (h : ∀ j b, l ≠ .heap j b) : byteOf S (o, l) = (o, l) := by
  cases l with
  | heap j b => exact (h j b rfl).elim
  | _ => rfl

/-- A place that launch `n` names, whose allocations are `m`. -/
def Names (n m : Nat) (l : Loc) : Prop := l.1 = some n ∧ ∀ j b, l.2 = .heap j b → j < m

theorem locateIn_byte {V : Vars} {K : Clusters} {c u : Nat} {w : Win} {al n : Nat} {l : Front.Loc} (h : V.locateIn K c u w al n = some l) : ∀ j b, l ≠ .heap j b := by
  have key : ∀ {c u sp al n l}, V.locate c u sp al n = some l → ∀ j b, l ≠ .heap j b := fun {c u sp al n l} h j b e => by
    subst e
    unfold Vars.locate at h
    obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
    split at h <;> cases h
  unfold Vars.locateIn at h
  split at h
  · dsimp only at h
    split at h
    · exact key h
    · split at h <;> exact key h
  · split at h
    · exact key h
    · cases h
  · split at h
    · cases h; intro j b h; cases h
    · cases h
  · exact key h
  · split at h
    · exact key h
    · cases h

variable (k : Job) (t : Thread k)

theorem env_within (plain : k.g.multi = []) : Within (env k t) (Names k.κ.val k.ℓ.allocs.length) := by
  have named {l : Front.Loc} (h : ∀ j b, l ≠ .heap j b) : Names k.κ.val k.ℓ.allocs.length (k.own l) := ⟨rfl, fun j b e => (h j b e).elim⟩
  constructor
  · intro w al n l h
    rw [env_locate] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨rfl, fun j b e => ?_⟩
    obtain rfl : p = .heap j b := e
    have : k.ℓ.locate k.g.d t.1 t.2 w al n = some (.heap j b) := hp
    unfold KLaunch.locate at this
    split at this
    all_goals (try dsimp only at this)
    · split at this
      · rename_i h; cases this; exact (locateIn_byte h j b rfl).elim
      · obtain ⟨_, _, h1, -, -, h2⟩ := allocLoc_byte this
        cases h2; exact (List.getElem?_eq_some_iff.1 h1).1
    · split at this
      · rename_i h; cases this; exact (locateIn_byte h j b rfl).elim
      · obtain ⟨_, _, h1, -, -, h2⟩ := allocLoc_byte this
        cases h2; exact (List.getElem?_eq_some_iff.1 h1).1
    · exact (locateIn_byte this j b rfl).elim
  · intro f hf; rw [(env_multi t).2 plain] at hf; cases hf
  · intro b; rw [env_bar]; exact named (by intro _ _ h; cases h)
  · intro m; rw [env_round]; exact named (by intro _ _ h; cases h)
  · intro m n; rw [env_meet]; exact named (by intro _ _ h; cases h)
  · intro l h
    rw [env_alloc] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have : some (if k.g.d.paired then Front.Loc.alloc (evenCta k.ℓ.clusters t.1) 2 else .alloc t.1 1) = some p := hp
    cases this
    split <;> exact named (by intro _ _ h; cases h)
  · intro l h; rw [env_wg] at h; cases h; exact named (by intro _ _ h; cases h)
  all_goals
    intro p h
    rw [env_pair] at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    have : (if k.g.d.paired then some (pairOf k.ℓ.clusters t.1) else none) = some p := hp
    split at this <;> cases this
  · exact named (by intro _ _ h; cases h)
  · intro l l' h
    dsimp only at h
    split at h
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
      refine named fun j b e => ?_
      subst e
      cases hl : l.2 <;> rw [hl] at hq <;> simp [pairOf] at hq
    · cases h

namespace Run
variable {S : Launches} {C : Calls} {X : Run S C} {n m j r : Nat} {e : X.E} {l : Loc}

/-- **What an access can touch**: a place of its own launch's, or a byte of a memory that the launch maps. -/
theorem touch {κ : Fin S.launches.length} (h : X.Of κ.val e) (hm : X.H.IsMemOp e) (hl : X.H.In e l) :
    (∃ p, l = (some κ.val, p) ∧ ∀ j b, p ≠ .heap j b) ∨ ∃ j b, l = (none, .heap (S.launches[κ].memory j) b) ∧ j < S.launches[κ].ℓ.allocs.length := by
  have fin {l0 : Loc} (h0 : Names κ.val S.launches[κ].ℓ.allocs.length l0) (e0 : byteOf S l0 = l) : (∃ p, l = (some κ.val, p) ∧ ∀ j b, p ≠ .heap j b) ∨ ∃ j b, l = (none, .heap (S.launches[κ].memory j) b) ∧ j < S.launches[κ].ℓ.allocs.length := by
    obtain ⟨o, p⟩ := l0
    obtain ⟨rfl, h0⟩ : o = some κ.val ∧ _ := h0
    by_cases hp : ∃ j b, p = .heap j b
    · obtain ⟨j, b, rfl⟩ := hp
      rw [byteOf_heap] at e0
      exact .inr ⟨j, b, e0.symm, h0 j b rfl⟩
    · have hp : ∀ j b, p ≠ .heap j b := fun j b e => hp ⟨j, b, e⟩
      rw [byteOf_own hp] at e0
      exact .inl ⟨p, e0.symm, hp⟩
  obtain ⟨⟨κ', t⟩, ht, -, ⟨i, q, x, he⟩ | ⟨i, b, q, x, he, hi⟩⟩ := h.cases
  · obtain rfl : κ' = κ := Fin.ext ht
    have : ∃ a, x = .acc a := by
      cases x with
      | acc a => exact ⟨a, rfl⟩
      | _ =>
        rcases hm with hm | hm
        · simp [Reads, acc?, he] at hm
        · unfold Exec.Writes at hm; rw [he] at hm; simp [acc?, he] at hm
    obtain ⟨a, rfl⟩ := this
    obtain ⟨m, j, hm', hx⟩ := X.own_at he
    simp only [ownAt, Option.bind_eq_some_iff] at hx
    obtain ⟨rec, hr, st, hs, hj⟩ := hx
    obtain ⟨z, hz⟩ := X.issues ⟨κ', t⟩
    obtain ⟨_, _, -, h2, -⟩ := issues_at hz hr
    have hin := (next_within (env_within ⟨S, κ'⟩ t (X.plain κ')) h2).2 st (List.mem_of_getElem? hs) a (List.mem_of_getElem? hj)
    have : l ∈ a.fp.map (byteOf S) := by
      have : l ∈ X.H.fp e := hl
      simp only [fp, he] at this; exact this
    obtain ⟨l0, h1, h2⟩ := List.mem_map.1 this
    exact fin (hin l0 h1) h2
  · obtain rfl : κ' = κ := Fin.ext ht
    obtain ⟨t', m, u, j, rec, b0, _, _, hr, hb, hi', -, hbb⟩ := X.unit_at he
    rw [hi] at hi'
    obtain ⟨rfl, -⟩ := Event.own.inj hi'
    obtain ⟨z, hz⟩ := X.issues ⟨κ', t⟩
    obtain ⟨_, _, -, h2, -⟩ := issues_at hz hr
    obtain ⟨us, h3, h4⟩ := Option.bind_eq_some_iff.1 hb
    have hin := (next_within (env_within ⟨S, κ'⟩ t (X.plain κ')) h2).1 us (List.mem_of_getElem? h3) b0 (List.mem_of_getElem? h4)
    have hf : b.fp = b0.fp := congrArg Access.fp hbb
    have : l ∈ b.fp.map (byteOf S) := by
      have : l ∈ X.H.fp e := hl
      simp only [fp, he] at this; exact this
    obtain ⟨l0, h1, h2⟩ := List.mem_map.1 this
    exact fin (hin l0 (hf ▸ h1)) h2

theorem Of.fin (h : X.Of n e) : ∃ κ : Fin S.launches.length, κ.val = n := by obtain ⟨t, -, h⟩ := h; exact ⟨t.1, h⟩

/-- **A launch's own places are its own threads' alone.** -/
theorem own_alone {p : Front.Loc} (h : X.Of n e) (hm : X.H.IsMemOp e) (hl : X.H.In e (some m, p)) : n = m := by
  obtain ⟨κ, rfl⟩ := h.fin
  rcases touch h hm hl with ⟨_, e, -⟩ | ⟨_, _, e, -⟩ <;> cases e
  rfl

/-- **What a writer copies from is touched by that writer alone.** -/
theorem source_alone {b : Nat} (hr : r < 8) (h : X.Of n e) (hm : X.H.IsMemOp e) (hl : X.H.In e (none, .heap (source j r) b)) : n = writer j r := by
  obtain ⟨κ, rfl⟩ := h.fin
  rcases touch h hm hl with ⟨_, e, -⟩ | ⟨i, _, e, hi⟩
  · cases e
  have e : source j r = S.launches[κ].memory i := by injection e with _ e; injection e
  have h8 : rankOf κ.val < 8 := Nat.mod_lt _ (by decide)
  have hlen := fun g : Launched => (List.length_map (f := fun A : Alloc => A.size) (as := g.ℓ.allocs)).symm
  obtain ⟨-, -, ⟨hk, h⟩ | ⟨hk, _, h⟩⟩ := X.launches κ
  · rw [hlen, h.tensors] at hi
    have hi : i < 2 := hi
    rcases i with _ | _ | i
    · rw [h.memories.1] at e; unfold source own at e; omega
    · rw [h.memories.2] at e; unfold source own at e; omega
    · omega
  · rw [hlen, h.tensors] at hi
    have hi : i < 17 := by simpa [arrs] using hi
    rw [h.memories i hi] at e
    unfold source own writer kernel at *
    split at e <;> omega

end Run
end Lachesis.MegaMoeEightGpus

import LachesisAMD.Decode

namespace Lachesis.AMD

def guardedText : String := include_str "../kernels/guarded.hex"
def fillText : String := include_str "../kernels/fill.hex"

def guarded : List Instr :=
  [.orGroup, .saveExec, .delay, .cmpxZero, .branchEmpty 11, .clause,
   .loadValue, .loadPtr, .waitKM, .dualZero, .store, .halt]

def fill : List Instr :=
  [.clause, .loadValue, .loadPtr, .waitKM, .dualShift, .store, .halt]

set_option maxRecDepth 4096 in
theorem guarded_decoded : decode guardedText = some guarded := by decide +kernel

set_option maxRecDepth 4096 in
theorem fill_decoded : decode fillText = some fill := by decide +kernel

def kept (a : Launch) (g w : Nat) : Mask :=
  let s := start a w
  fun i => s.exec i && s.mapV0 (fun x => BitVec.ofNat 32 g ||| x) i == 0

private theorem kept_iff {a : Launch} (ha : a.Valid) {g w : Nat}
    (hg : g < a.groups) (i : Lane) :
    kept a g w i = true ↔ g = 0 ∧ w = 0 ∧ i.val = 0 := by
  rcases ha with ⟨_, hgrid, ht, hmax, _⟩
  by_cases hi : localId w i < a.threads
  · have h1 : BitVec.ofNat 32 g = 0#32 ↔ g = 0 := by
      rw [BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rfl
    have h2 : BitVec.ofNat 32 (localId w i) = 0#32 ↔ localId w i = 0 := by
      rw [BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rfl
    simp [kept, start, Wave.mapV0, hi, BitVec.or_eq_zero_iff, h1, h2]
    unfold localId
    omega
  · simp [kept, start, hi]
    unfold localId at hi
    omega

/-- Either a wave takes the branch, or it executes the store with the reduced
mask. In both cases each lane's trace is determined by its own mask bit. -/
private theorem guarded_mask (a : Launch) (g w : Nat) :
    execute guarded a g w = some (fun i =>
      if kept a g w i then [⟨a.base, a.value⟩] else []) := by
  let s : Wave := {start a w with
    v0 := (start a w).mapV0 (fun x => BitVec.ofNat 32 g ||| x)
    exec := kept a g w
    s2 := some (maskWord (start a w).exec)}
  change run a g [.clause, .loadValue, .loadPtr, .waitKM, .dualZero, .store, .halt]
    s (if (List.finRange 32).any (kept a g w) then 0 else 11) = _
  cases h : (List.finRange 32).any (kept a g w) with
  | false =>
    change some (fun _ : Lane => ([] : List Write)) = _
    apply congrArg some
    funext i
    simp [List.any_eq_false.mp h i (List.mem_finRange i)]
  | true =>
    change some (fun i : Lane => if kept a g w i then
      [Write.mk (a.base + (s.mapV0 (fun _ => 0) i).toNat) a.value] else []) = _
    apply congrArg some
    funext i
    by_cases hi : kept a g w i = true <;> simp [Wave.mapV0, s, hi]

theorem guarded_run {a : Launch} (ha : a.Valid) {g : Nat} (hg : g < a.groups) (w : Nat) :
    execute guarded a g w = some (fun i =>
      if g = 0 ∧ w = 0 ∧ i.val = 0 then [⟨a.base, a.value⟩] else []) := by
  rw [guarded_mask]
  apply congrArg some
  funext i
  simp only [kept_iff ha hg]

theorem fill_run {a : Launch} (ha : a.Valid) (g w : Nat) :
    execute fill a g w = some (fun i =>
      if localId w i < a.threads then [⟨a.base + 4 * localId w i, a.value⟩] else []) := by
  change some (fun i : Lane => if (start a w).exec i then
    [Write.mk (a.base + ((start a w).mapV0 (· <<< 2) i).toNat) a.value] else []) = _
  apply congrArg some
  funext i
  obtain ⟨_, _, _, ht, _, _⟩ := ha
  by_cases hi : localId w i < a.threads
  · simp [start, Wave.mapV0, hi, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show localId w i < 2^32 by omega)]
    omega
  · simp [start, hi]

theorem guarded_writes {a : Launch} (ha : a.Valid) (c : Coord) (e : Write) :
    Issued guarded a c e ↔ c = ⟨0, 0, 0⟩ ∧ e = ⟨a.base, a.value⟩ := by
  rcases c with ⟨g, w, i⟩
  have hgrid := ha.1
  have ht := ha.2.2.1
  by_cases hg : g < a.groups
  · simp only [Issued, guarded_run ha hg, Option.some.injEq, exists_eq_left']
    have hz : i.val = 0 ↔ i = 0 := by rw [Fin.ext_iff]; rfl
    split <;> simp only [List.mem_singleton, List.not_mem_nil, Coord.mk.injEq] <;> grind
  · simp [Issued, hg]
    omega

theorem guarded_safe {a : Launch} (ha : a.Valid) (size : 4 ≤ a.bytes) :
    Safe guarded a where
  completes g w hg _ := ⟨_, guarded_run ha hg w⟩
  bounds c e h := by
    obtain ⟨_, rfl⟩ := (guarded_writes ha c e).mp h
    obtain ⟨_, _, _, _, align, _⟩ := ha
    exact ⟨align, Nat.le_refl _, Nat.add_le_add_left size _⟩
  raceFree := by
    rintro ⟨c, d, x, y, hx, hy, hne, _⟩
    exact hne (((guarded_writes ha c x).mp hx).1.trans ((guarded_writes ha d y).mp hy).1.symm)

theorem fill_writes {a : Launch} (ha : a.Valid) (c : Coord) (e : Write) :
    Issued fill a c e ↔ c.group < a.groups ∧ localId c.wave c.lane < a.threads ∧
      e = ⟨a.base + 4 * localId c.wave c.lane, a.value⟩ := by
  simp only [Issued, fill_run ha, Option.some.injEq, exists_eq_left']
  split
  · have : 32 * c.wave < a.threads := by unfold localId at *; omega
    simp_all
  · simp_all; omega

/-- The output includes every word of the requested prefix, even in a partial
last wave. This supplies a writer rather than assuming there is a store. -/
theorem fill_covers {a : Launch} (ha : a.Valid) (j : Nat) (hj : j < a.threads) :
    ∃ c, Issued fill a c ⟨a.base + 4 * j, a.value⟩ := by
  refine ⟨⟨0, j / 32, ⟨j % 32, by omega⟩⟩, ?_⟩
  rw [fill_writes ha]
  have idx : 32 * (j / 32) + j % 32 = j := by omega
  simp [localId, idx, ha.1, hj]

theorem fill_safe {a : Launch} (ha : a.Valid) (one : a.groups = 1)
    (size : 4 * a.threads ≤ a.bytes) : Safe fill a where
  completes g w _ _ := ⟨_, fill_run ha g w⟩
  bounds c e h := by
    obtain ⟨_, hi, rfl⟩ := (fill_writes ha c e).mp h
    obtain ⟨_, _, _, _, align, _⟩ := ha
    simp only [Write.Fits]
    omega
  raceFree := by
    rintro ⟨⟨g, w, i⟩, ⟨k, u, j⟩, x, y, hx, hy, hne, hover⟩
    obtain ⟨hg, _, rfl⟩ := (fill_writes ha _ _).mp hx
    obtain ⟨hk, _, rfl⟩ := (fill_writes ha _ _).mp hy
    apply hne
    rw [Coord.mk.injEq, Fin.ext_iff]
    simp only [localId] at hg hk hover
    omega

/-- Equal payloads do not excuse a write/write race. -/
theorem fill_race {a : Launch} (ha : a.Valid) (many : 1 < a.groups) : Race fill a := by
  refine ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨a.base, a.value⟩, ⟨a.base, a.value⟩, ?_⟩
  simp [fill_writes ha, ha.1, many, localId, ha.2.2.1]

theorem fill_too_short {a : Launch} (ha : a.Valid) (small : a.bytes < 4 * a.threads) :
    ¬ Safe fill a := by
  intro h
  have ht := ha.2.2.1
  obtain ⟨c, hc⟩ := fill_covers ha (a.threads - 1) (by omega)
  have bound := (h.bounds c _ hc).2.2
  simp only at bound
  omega

/-! Both directions of the launch contracts, directly over decoded input. -/

theorem guarded_kernel {a : Launch} (ha : a.Valid) :
    ∃ p, decode guardedText = some p ∧ (Safe p a ↔ 4 ≤ a.bytes) ∧
      ∀ c e, Issued p a c e ↔ c = ⟨0, 0, 0⟩ ∧ e = ⟨a.base, a.value⟩ := by
  refine ⟨guarded, guarded_decoded, ⟨?_, guarded_safe ha⟩, guarded_writes ha⟩
  intro safe
  have h := (guarded_writes ha ⟨0, 0, 0⟩ ⟨a.base, a.value⟩).mpr ⟨rfl, rfl⟩
  exact Nat.le_of_add_le_add_left (safe.bounds _ _ h).2.2

theorem fill_kernel {a : Launch} (ha : a.Valid) :
    ∃ p, decode fillText = some p ∧ (Safe p a ↔ a.groups = 1 ∧ 4 * a.threads ≤ a.bytes) ∧
      ∀ c e, Issued p a c e ↔ c.group < a.groups ∧ localId c.wave c.lane < a.threads ∧
        e = ⟨a.base + 4 * localId c.wave c.lane, a.value⟩ := by
  refine ⟨fill, fill_decoded, ⟨?_, fun h => fill_safe ha h.1 h.2⟩, fill_writes ha⟩
  intro safe
  have pos := ha.1
  have single : ¬ 1 < a.groups := fun h => safe.raceFree (fill_race ha h)
  have size : ¬ a.bytes < 4 * a.threads := fun h => fill_too_short ha h safe
  omega

end Lachesis.AMD

import Kernels.TopK.Visits

/-! # What the memory's bytes say of an execution

`Past` are the events before a phase, `Later` the accesses from it on. A byte known in the memory (`Bsp`) is what the last of the past writes there left.
-/

namespace Lachesis.TopK
open Front Exec

variable {k : KLaunch} {d : KDecoded} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E}

/-- Write `w` left the number `b` in byte `l`. -/
def Byte (G : Exec (ids (Thread k) Nat Nat Loc) E) (w : E) (l : Loc) (b : Nat) : Prop := ∃ i m : Nat, (G.fp w)[i]? = some l ∧ G.wv w = .num m ∧ b = m / 256 ^ i % 256

section
variable (G) (Past Later : E → Prop)

/-- The past writes at `l` are no objects' and come before all that follows. -/
def Clean (l : Loc) : Prop := ∀ w, Past w → G.Writes w → G.In w l → (G.wv w).obj = false ∧ (G.IsInit w ∨ ∀ e, Later e → G.Cause w e)

/-- The last past write at `l` left `b`. -/
def Left (l : Loc) (b : Nat) : Prop := IsB l ∧ ∃ w, Past w ∧ G.Writes w ∧ G.In w l ∧ Byte G w l b ∧ ∀ w', Past w' → G.Writes w' → G.In w' l → w' = w ∨ G.co w' w

/-- The mbarrier at `fp`, of one arrival or more, begun by `w`. -/
structure Begun (fp : Fp) (cnt : MbCount) (w : E) : Prop where
  past : Past w
  ev : ∃ t i, G.ev w = .own t (t, i) 0 (.acc ⟨fp, .fresh cnt⟩)
  later : ∀ e, Later e → G.Cause w e

/-- Its one arrival `a`, in block `c`, for `tx` bytes that a copy's signal brings, if there are any. -/
structure Armed (c : Nat) (fp : Fp) (cnt : MbCount) (w a : E) : Prop extends Begun G Past Later fp cnt w where
  one : cnt.1 = 1
  src : ∀ w' l, G.rf w' l a → Past w'
  arr : ∃ t i v tx, G.ev a = .own t (t, i) 0 (.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .cta) (.mb 1 tx) (some .ret) v⟩) ∧ Past a ∧ (∀ e, Later e → G.Cause a e) ∧ G.ctaOf a = c ∧ G.Cause w a ∧
    (tx = 0 ∧ (∀ l ∈ fp, ∀ w', Past w' → G.Writes w' → G.In w' l → G.IsInit w' ∨ w' = w ∨ w' = a) ∨
      ∃ s j v' ij, G.ev s = .unit j (.signal fp (.mb 0 (-tx)) v') ∧ G.ev j = .own t (t, ij) 0 (.issue .bulkMb) ∧ Past s ∧ G.ctaOf s = c ∧ G.Cause w s ∧ 0 < tx ∧ tx < 2 ^ 20 ∧
        ∀ l ∈ fp, ∀ w', Past w' → G.Writes w' → G.In w' l → G.IsInit w' ∨ w' = w ∨ w' = a ∨ w' = s)

/-- What is known of a byte is so. -/
def CellOK (c : Nat) (l : Loc) : Cell → Prop
  | .obj => True
  | .any => IsB l ∧ Clean G Past Later l
  | .num b => Clean G Past Later l ∧ Left G Past l b
  | .mb fp n => ∃ cnt w, l ∈ fp ∧ cnt.1 = n ∧ Begun G Past Later fp cnt w ∧ ∀ l ∈ fp, ∀ w', Past w' → G.Writes w' → G.In w' l → G.IsInit w' ∨ w' = w
  | .armed fp => ∃ cnt w a, l ∈ fp ∧ Armed G Past Later c fp cnt w a
  | .pend mb b => IsB l ∧ ∃ w s j t i v tx rd, Past w ∧ Past s ∧ (∀ l' ∈ G.fp w, IsB l') ∧ G.In w l ∧ Byte G w l b ∧ G.ev w = .unit j ⟨G.fp w, .copy rd⟩ ∧ G.ev s = .unit j (.signal mb (.mb 0 tx) v) ∧ G.ev j = .own t (t, i) 0 (.issue .bulkMb) ∧
      ∀ w', Past w' → G.Writes w' → G.In w' l → w' = w ∨ G.co w' w ∧ (G.wv w').obj = false ∧ (G.IsInit w' ∨ ∀ e, Later e → G.Cause w' e)

def MemOK (c : Nat) (M : Mem) : Prop := ∀ l, CellOK G Past Later c l (M l)
end

theorem MemOK.clean {Past Later : E → Prop} {c : Nat} {M : Mem} (h : MemOK G Past Later c M) {l : Loc} (hp : (M l).plain) : IsB l ∧ Clean G Past Later l := by
  have := h l
  cases hc : M l <;> rw [hc] at this hp
  · exact this
  · exact ⟨this.2.1, this.1⟩
  all_goals exact hp.elim

/-- What a byte holds at first is no object. -/
theorem init_plain {l : Loc} (hl : IsB l) : ((k.prog d).init l).obj = false := by
  change (k.init d l).obj = false
  unfold KLaunch.init Loc.init
  cases l with
  | byte v p b =>
    cases p with
    | none => simp only; split <;> first | rfl | (split <;> rfl)
    | some q => rfl
  | heap i b => simp only; split <;> rfl
  | _ => exact hl.elim

theorem space_bits (h : Setup k d) (hs : G.space = (k.prog d).space) {l : Loc} (hl : IsB l) : (G.space l).bits = 8 := by
  rw [hs]
  change (d.V.spaceOf l).bits = 8
  unfold Vars.spaceOf
  cases l with
  | byte v p b => rcases p with _ | ⟨c, _ | t⟩ <;> simp only [Space.bits] <;> split <;> first | rfl | (split at * <;> simp_all)
  | heap => rfl
  | _ => exact hl.elim

/-- The number whose bytes are `bs`. -/
theorem foldr_bytes : ∀ {bs : List Nat} {m : Nat}, m < 256 ^ bs.length → (∀ (i : Nat) b, bs[i]? = some b → b = m / 256 ^ i % 256) → bs.foldr (fun b n => b + 256 * n) 0 = m
  | [], m, h, _ => by simp at h; simp [h]
  | b :: bs, m, h, hb => by
    have h0 := hb 0 b rfl
    rw [List.foldr_cons, foldr_bytes (bs := bs) (m := m / 256) (by rw [List.length_cons, pow_succ] at h; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)) fun i b' h' => by
      have := hb (i + 1) b' (by simpa using h')
      rw [this, pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]]
    simp at h0; omega

/-- **A read of known bytes** returns their number. -/
theorem word_read (ha : G.Admitted) {r : E} (hr : G.Reads r) {fp : Fp} (hf : G.fp r = fp) (hs : ∀ l ∈ fp, (G.space l).bits = 8) {f : Loc → Option Nat} {x : Nat} (hx : (fp.mapM f).map (List.foldr (fun b n => b + 256 * n) 0) = some x)
    (hsrc : ∀ l ∈ fp, ∀ b, f l = some b → ∀ w, G.rf w l r → Byte G w l b) : G.rv r = .num x ∧ x < 256 ^ fp.length := by
  obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.1 hx
  have hret := ha.wf.rv_wf r hr
  have each {i : Nat} {l : Loc} (hi : fp[i]? = some l) : ∃ b, bs[i]? = some b ∧ f l = some b := by
    obtain ⟨h1, h2⟩ := mapM_getElem? hbs
    have := h2 i
    rw [hi, Option.bind_some] at this
    have hlt : i < bs.length := by rw [h1]; exact (List.getElem?_eq_some_iff.1 hi).1
    rw [List.getElem?_eq_getElem hlt] at this
    exact ⟨_, List.getElem?_eq_getElem hlt, this⟩
  have src {l} (hl : l ∈ fp) : ∃ w b, f l = some b ∧ G.rf w l r ∧ Byte G w l b := by
    obtain ⟨w, hw⟩ := ha.wf.rf_total r l hr (by rw [Exec.In, hf]; exact hl)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl
    obtain ⟨b, -, h1⟩ := each hi
    exact ⟨w, b, h1, hw, hsrc l hl b h1 w hw⟩
  obtain ⟨m, hm⟩ := hret.number fun w l hw => by
    have hl : l ∈ fp := hf ▸ (ha.wf.rf_wf w l r hw).2.2.2
    obtain ⟨w', b, _, hw', i, m, _, hv, _⟩ := src hl
    rw [ha.wf.rf_unique w w' l r hw hw', hv]; rfl
  rcases hret with ⟨ho, -⟩ | ⟨⟨m', hm', hlt⟩, parts⟩
  · rw [hm] at ho; cases ho
  rw [hm] at hm'; cases hm'
  have hlen : bs.length = fp.length := by exact (mapM_getElem? hbs).1
  have hlt' : m < 256 ^ bs.length := by
    rw [hf, width_sum hs, pow_mul] at hlt; rw [hlen]; exact hlt
  have : bs.foldr (fun b n => b + 256 * n) 0 = m := by
    refine foldr_bytes hlt' fun i b hb => ?_
    have hi : i < fp.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hb).1
    have hl : fp[i]? = some fp[i] := List.getElem?_eq_getElem hi
    obtain ⟨b', hb', h1⟩ := each hl
    rw [hb] at hb'; cases hb'
    obtain ⟨w, b', h2, hrf, j, m', hj, hv, rfl⟩ := src (List.getElem_mem hi)
    rw [h1] at h2; cases h2
    have := (parts w _ hrf).2 i j (bits m' (8 * j) 8) (by rw [hf]; exact hl) hj (by rw [hv, hs _ (List.getElem_mem hi)]; rfl)
    rw [hm, hs _ (List.getElem_mem hi)] at this
    simp only [Val.part, Option.some.injEq, bits] at this
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← pow_mul, ← pow_mul, ← this]
  rw [this, hm, ← hlen]; exact ⟨rfl, hlt'⟩
end Lachesis.TopK

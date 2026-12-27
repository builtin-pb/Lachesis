import Kernels.GatedDelta.Code
import Kernels.GatedDelta.Host
import Proofs.Kit.Value.Final
import Proofs.Kit.Warp.Count

/-! # The registers at entry and the host's global bytes -/

namespace Lachesis.GatedDelta
open Front

variable {k : KLaunch} {d : KDecoded}

namespace Setup
variable (s : Setup k d) (t : Thread k)
include s

theorem lanes : (env k d t).lanes = full := by
  change (k.env d t.1 t.2).lanes = full
  rw [KLaunch.env_lanes, List.filter_eq_self.mpr]
  · decide +kernel
  · intro a ha
    have := s.tid t
    have := s.nthreads
    rw [List.mem_range] at ha
    rw [decide_eq_true_eq]
    omega

theorem peers : (env k d t).peers full = 32 :=
  Warp.peers (d := d) (by rw [s.nthreads]) t

theorem initial : (env k d t).start.regs =
    fun r => [t.2.val, t.1.val, k.nctas, 1, 1, 0, 0, 0][r]? := by
  have hx : k.grid.1 = k.nctas := by rw [s.host.grid, s.nctas]
  funext r
  have regs := (k.kenv d t.1 t.2).initial r
  rw [s.sregs] at regs
  change (k.env d t.1 t.2).initial r = _
  rw [regs]
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r
  · change some (t.2.val % k.block.1) = some t.2.val
    rw [s.host.block]
    exact congrArg some (Nat.mod_eq_of_lt (s.tid t))
  · change some (t.1.val % k.grid.1) = some t.1.val
    rw [hx, Nat.mod_eq_of_lt t.1.isLt]
  · exact congrArg some hx
  · change some k.grid.2.1 = some 1
    rw [s.host.grid]
  · change some k.grid.2.2 = some 1
    rw [s.host.grid]
  · change some (t.1.val / (k.grid.1 * k.grid.2.1)) = some 0
    rw [hx, show k.grid.2.1 = 1 by rw [s.host.grid], Nat.mul_one, Nat.div_eq_of_lt t.1.isLt]
  · change some (t.1.val / k.grid.1 % k.grid.2.1) = some 0
    rw [hx, Nat.div_eq_of_lt t.1.isLt, Nat.zero_mod]
  · exact congrArg some (s.rank t.1.val)
  · simp

theorem buffer (x : Arr) : k.Buffer (x.addr k) (x.size k) := by
  by_cases h : x ∈ [Arr.out, .pool, .work]
  · exact s.host.outputs x h
  · exact KLaunch.Written.buffer (s.host.written x h)

theorem below (x : Arr) : x.addr k + x.size k < 2 ^ 64 := by
  obtain ⟨a, ha, -, hl⟩ := s.buffer x
  exact lt_of_le_of_lt hl (s.admits.below a ha)

theorem allocAt {q n a al : Nat} (hb : k.Buffer q n) (hq : q ≤ a)
    (hn : a + al ≤ q + n) (h0 : 0 < al) (ha : a % al = 0) :
    ∃ l, k.allocLoc al a = some l ∧ k.allocLoc 1 a = some l ∧ ∃ i o, l = .heap i o := by
  obtain ⟨A, hA, hlo, hhi⟩ := hb
  obtain ⟨i, hidx⟩ := List.mem_iff_getElem?.1 hA
  have dis (b : Nat) (B : Alloc) (hB : k.allocs[b]? = some B) (hne : b ≠ i) :=
    s.admits.apart b i B A hB hidx hne
  exact ⟨_, allocLoc_eq k hidx (by omega) (by omega) ha h0 dis,
    allocLoc_eq k hidx (by omega) (by omega) (Nat.mod_one _) Nat.one_pos dis, _, _, rfl⟩

end Setup

/-- Global footprint in the action list. Its bytes exist by `gl_get`. -/
def gl (k : KLaunch) (a n : Nat) : List Loc := (bytesAt k a n).getD []

theorem mem_gl {a n : Nat} {l : Loc} (hl : l ∈ gl k a n) :
    ∃ j < n, k.allocLoc 1 (a + j) = some l := by
  unfold gl at hl
  cases hm : bytesAt k a n with
  | none => simp [hm] at hl
  | some ls =>
    rw [hm, Option.getD_some] at hl
    unfold bytesAt at hm
    obtain ⟨j, hj, hl⟩ := mapM_mem hm _ hl
    exact ⟨j, List.mem_range.1 hj, hl⟩

namespace Setup
variable (s : Setup k d) (t : Thread k)
include s

theorem gl_get {q n a w : Nat} (hb : k.Buffer q n) (hq : q ≤ a) (hn : a + w ≤ q + n) :
    bytesAt k a w = some (gl k a w) ∧ (gl k a w).length = w ∧
    ∀ j l, (gl k a w)[j]? = some l ↔ j < w ∧ k.allocLoc 1 (a + j) = some l := by
  have hs : (bytesAt k a w).isSome := by
    apply mapM_isSome
    intro j hj
    rw [List.mem_range] at hj
    obtain ⟨l, h1, -⟩ := s.allocAt hb (a := a + j) (al := 1) (by omega) (by omega) Nat.one_pos (Nat.mod_one _)
    rw [h1]
    rfl
  have h : bytesAt k a w = some (gl k a w) := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    rw [gl, hx, Option.getD_some]
  refine ⟨h, ?_⟩
  unfold bytesAt at h
  obtain ⟨h1, h2⟩ := Front.mapM_getElem? h
  rw [List.length_range] at h1
  refine ⟨h1, fun j l => ?_⟩
  rw [← h2 j]
  by_cases hj : j < w
  · simp [hj]
  · simp [hj]

theorem glBytes {q n a al w : Nat} (hb : k.Buffer q n) (hq : q ≤ a)
    (hn : a + w ≤ q + n) (hal : 0 < al) (hw : al ≤ w) (ha : a % al = 0) :
    (env k d t).bytes (.sp .global) al w a = some (gl k a w) := by
  obtain ⟨l, h1, -⟩ := s.allocAt hb hq (by omega) hal ha
  have he := (s.gl_get hb hq hn).1
  unfold bytesAt at he
  simp only [Env.bytes, s.global, h1, Option.isSome_some, guard, ↓reduceIte,
    Option.bind_eq_bind, Option.pure_def, Option.bind_some, he]

omit s in
private theorem digits4 {B : Nat} {f : Nat → Nat} (hf : ∀ j < 4, f j < B) : ∀ j < 4, ((List.range 4).map fun j => f j * B ^ j).sum / B ^ j % B = f j := by
  have h0 := hf 0 (by omega); have h1 := hf 1 (by omega); have h2 := hf 2 (by omega); have h3 := hf 3 (by omega)
  have hB : 0 < B := by omega
  have e : ((List.range 4).map fun j => f j * B ^ j).sum = f 0 + B * (f 1 + B * (f 2 + B * f 3)) := by simp [List.range_succ]; ring
  have d (x y : Nat) (hx : x < B) : (x + B * y) / B = y := by rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, Nat.zero_add]
  have m (x y : Nat) (hx : x < B) : (x + B * y) % B = x := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  intro j hj
  rw [e]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · rw [pow_zero, Nat.div_one, m _ _ h0]
  · rw [pow_one, d _ _ h0, m _ _ h1]
  · rw [pow_succ, pow_one, ← Nat.div_div_eq_div_mul, d _ _ h0, d _ _ h1, m _ _ h2]
  · rw [pow_succ, pow_succ, pow_one, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, d _ _ h0, d _ _ h1, d _ _ h2, Nat.mod_eq_of_lt h3]

/-- The number that the host wrote in four bytes is the word that the contract reads there. -/
theorem wordHolds {q n p : Nat} (hw : k.Written q n) (hq : q ≤ p) (hn : p + 4 ≤ q + n) : k.Holds p 4 (k.word p) := by
  obtain ⟨A, hA, h1, h2, hi⟩ := hw
  obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.1 hA
  obtain ⟨B, hB⟩ : ∃ B, k.allocs.find? (fun A => decide (A.base ≤ p ∧ p + 4 ≤ A.base + A.size)) = some B :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨A, hA, by simp; omega⟩)
  have hBp := List.find?_some hB
  simp only [decide_eq_true_eq] at hBp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hB)
  obtain rfl : A = B := by
    by_cases e : i = j
    · subst e; exact Option.some.inj (hi'.symm.trans hj)
    · rcases s.admits.apart i j A B hi' hj e with g | g <;> omega
  refine ⟨A, hA, hBp.1, hBp.2, fun j hj => ?_⟩
  have dig (j : Nat) (hj : j < 4) : ∃ x : Fin 256, A.init (p - A.base + j) = some x := by
    have := hi (p - q + j) (by omega)
    rw [show q - A.base + (p - q + j) = p - A.base + j by omega] at this
    exact Option.isSome_iff_exists.1 this
  obtain ⟨x, hx⟩ := dig j hj
  have hw : k.word p = ((List.range 4).map fun j => ((A.init (p - A.base + j)).map Fin.val).getD 0 * 256 ^ j).sum := by
    rw [KLaunch.word, hB, Option.map_some, Option.getD_some]
  rw [hw, digits4 (f := fun j => ((A.init (p - A.base + j)).map Fin.val).getD 0) (fun j hj => ?_) j hj, hx]
  · rfl
  · obtain ⟨y, hy⟩ := dig j hj; simp only [hy, Option.map_some, Option.getD_some]; exact y.isLt

end Setup
end Lachesis.GatedDelta

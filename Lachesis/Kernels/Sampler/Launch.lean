import Kernels.Sampler.State

/-! # The launch's facts every piece uses -/
namespace Lachesis.Sampler
open text (program decoded)
open Front.KLaunch (arg)
open Front Lockstep
open Sampling hiding V

variable {ℓ : KLaunch}

theorem shape_of (hc : ℓ.Admits program ∧ Contract ℓ program) : Shape ℓ := by
  obtain ⟨a, _, ⟨-, g⟩, b, cl, dy, -⟩ := hc
  exact ⟨a, b, g, cl, dy⟩

/-- **The bytes the outputs are decided from are written by nobody.** -/
theorem given_untouched (hc : ℓ.Admits program ∧ Contract ℓ program) {c : Nat} (hb : c < B ℓ) {l : Loc} (h : Given ℓ c l) :
    Untouched (ℓ := ℓ) fixed l := by
  have H := shape_of hc
  have grid : ℓ.nctas = B ℓ := by simp [KLaunch.nctas, B, PTX.vol, H.grid]
  have pos : 0 < B ℓ := by omega
  obtain ⟨x, hx, j, hj, hl⟩ := h
  have alloc : ∀ o ∈ outputs ℓ, ∀ j < o.2, ∃ A ∈ ℓ.allocs, o.1 + j < A.base + A.size := by
    obtain ⟨_, -, -, -, -, -, -, -, -, -, -, al, -⟩ := id hc
    intro o ho j hj
    obtain ⟨l, h⟩ := Option.isSome_iff_exists.mp (al o ho j hj)
    obtain ⟨q, A, hA, -, h, -⟩ := allocLoc_byte h
    exact ⟨A, List.mem_of_getElem? hA, h⟩
  have room := H.admits.below
  refine untouched H (fun nm pl b => by obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte hl; simp) ⟨?_, ?_⟩ fun c' => ⟨fun i hi e => ?_, fun e => ?_⟩
  · obtain ⟨A, hA, h⟩ := alloc _ out_token (4 * B ℓ - 1) (by change _ < 4 * B ℓ; omega)
    have := room A hA
    change arg ℓ 3 + _ ≤ _
    change arg ℓ 3 + _ < _ at h
    omega
  · obtain ⟨A, hA, h⟩ := alloc _ out_valid (B ℓ - 1) (by change _ < B ℓ; omega)
    have := room A hA
    change arg ℓ 4 + _ ≤ _
    change arg ℓ 4 + _ < _ at h
    omega
  · exact ((apart_out hc hb (grid ▸ c'.isLt)).2.2 x hx j hj).1 i hi (allocLoc_inj hl e)
  · exact ((apart_out hc hb (grid ▸ c'.isLt)).2.2 x hx j hj).2 0 (by omega) (allocLoc_inj hl e)

/-- What the pieces know of the launch and of the CTA. -/
structure Known (ℓ : KLaunch) (c : Fin ℓ.nctas) : Prop where
  shape : Shape ℓ
  inputs : Inputs ℓ c
  untouched : ∀ l, Given ℓ c l → Untouched (ℓ := ℓ) fixed l
  probs : ∀ j, prb ℓ c j < 2 ^ 32

theorem known_of (hc : ℓ.Admits program ∧ Contract ℓ program) (c : Fin ℓ.nctas) : Known ℓ c := by
  have H := shape_of hc
  have hb : c.val < B ℓ := by
    have : ℓ.nctas = B ℓ := by simp [KLaunch.nctas, B, PTX.vol, H.grid]
    omega
  exact ⟨H, inputs_of hc hb, fun l h => given_untouched hc hb h, fun j => number_lt _ 4⟩

variable {c : Fin ℓ.nctas} {b e p q : Nat} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} {u : Fin ℓ.nthreads}

/-- An address of the array or of a parameter names no global byte. -/
theorem not_global {t n : Nat} {w : Win} {l : Loc} (hw : w = .sp .shared ∨ w = .sp .param)
    (h : (ℓ.env program c t).locate w 1 n = some l) : program.V.spaceOf l ≠ .global := by
  change ℓ.locate program c t w 1 n = some l at h
  have var {sp al n l} (hsp : sp = .shared ∨ sp = .param) (h : (program.vars ℓ.dyn).locate c t sp al n = some l) :
      program.V.spaceOf l ≠ .global := by
    unfold Vars.locate at h
    obtain ⟨v, hv, h⟩ := List.exists_of_findSome?_eq_some h
    split_ifs at h
    cases h
    obtain ⟨mem, space⟩ := List.mem_filter.mp hv
    have space : v.space = sp := by simpa using space
    obtain ⟨v0, mem0, rfl⟩ := List.mem_map.mp mem
    rw [space]
    rcases hsp with rfl | rfl
    · simp [Vars.spaceOf]
    · have space0 : v0.space = .param := by split at space <;> simp_all
      have name : (if v0.space = .shared ∧ program.ext = some v0.name then { v0 with size := ℓ.dyn } else v0).name = v0.name := by
        split <;> rfl
      simp only [Vars.spaceOf, name]
      rw [ite_eq_left (List.any_eq_true.mpr ⟨v0, mem0, by simp [space0]⟩)]
      simp
  rcases hw with rfl | rfl
  · simp only [KLaunch.locate, Vars.locateIn] at h
    split_ifs at h
    exact var (.inl rfl) h
  · simp only [KLaunch.locate, Vars.locateIn] at h
    exact var (.inr rfl) h

/-- The lines of a stretch that access global memory. -/
noncomputable def globals (b e : Nat) : List Nat := (List.range' b (e - b)).filter fun p => (table.line p).any fun l => match l.2 with
  | .ld _ (.sp .global) .. | .st _ (.sp .global) .. | .atom _ (.sp .global) .. => true
  | _ => false

set_option maxRecDepth 8000 in
/-- A line that accesses global memory is one of these. -/
theorem acc_global (S : Sweep table c b e C r) {m : Nat} (h1 : p ≤ m) (h2 : m < q) (bp : b ≤ p) (qe : q ≤ e) (on : On C m u) {fp : List Loc}
    {k : Kind} (acc : Acc (r m u) fp k) {l : Loc} (hl : l ∈ fp) (hsp : program.V.spaceOf l = .global) : m ∈ globals p q ∧
      ∃ g i, table.line m = some (g, i) ∧ Act (C m) u g ∧ touches (ℓ.env program c u) (Lockstep.read ((C m).st u)) i fp k := by
  cases line : table.line m with
  | none =>
    have := (S.tick m (by omega) (by omega) ⟨u, on⟩).moved u on
    obtain ⟨hv, -⟩ := this
    unfold Valid at hv
    rw [show (ℓ.env program c u).code[((C m).st u).pc]? = none from by
      rw [show ((C m).st u).pc = m from on]; exact (table.at_ m).trans line] at hv
    exact hv.elim
  | some x =>
    obtain ⟨g, i⟩ := x
    obtain ⟨act, tc⟩ := (S.acc (by omega) (by omega) on line fp k).mp acc
    by_cases mem : m ∈ globals p q
    · exact ⟨mem, g, i, rfl, act, tc⟩
    -- the others stay in the array or the parameters
    exfalso
    have no : (table.line m).any (fun l => match l.2 with
      | .ld _ (.sp .global) .. | .st _ (.sp .global) .. | .atom _ (.sp .global) .. => true
      | _ => false) = false := by
      by_contra h
      exact mem (List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨m - p, by omega, by omega⟩, by simpa using h⟩)
    have ok := Table.lineOk_of line
    rw [line] at no
    have off {w k m a fps} (hw : w = .sp .shared ∨ w = .sp .param) (h : (ℓ.env program c u).elems w k m a = some fps)
        (hf : fp ∈ fps) : False := by
      obtain ⟨n, h⟩ := at_locate h hf hl
      exact not_global hw h hsp
    cases i <;> simp only [touches] at tc
    case ld sem w k xs a =>
      obtain ⟨-, fps, h, hf⟩ := tc
      cases sem <;> simp only [lineOk, Bool.false_eq_true] at ok
      unfold winOk at ok
      split at ok
      · exact off (.inl rfl) h hf
      · simp at no
      · exact off (.inr rfl) h hf
      · cases ok
    case st sem w k a xs =>
      obtain ⟨fps, h, i, x, at_, -⟩ := tc
      cases sem <;> simp only [lineOk, Bool.false_eq_true] at ok
      unfold winOk at ok
      split at ok
      · exact off (.inl rfl) h (List.mem_of_getElem? at_)
      · simp at no
      · simp at ok
      · simp at ok
    case atom sem w k o x a xs =>
      obtain ⟨h, -⟩ := tc
      have h' : (ℓ.env program c u).elems w k 1 (Lockstep.read ((C m).st u) a) = some [fp] := by rw [Env.elems_one, h]; rfl
      simp only [lineOk] at ok
      split at ok <;> simp_all only [Instr.atom.injEq, reduceCtorEq, Bool.false_eq_true]
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ‹_ ∧ _›
      unfold winOk at ok
      split at ok
      · exact off (.inl rfl) h' (List.mem_singleton_self _)
      · simp at no
      · simp at ok
      · simp at ok

/-- **What a stretch adds to the accesses of global memory** comes from its lines that access it. -/
theorem seen_on (S : Sweep table c b e C r) (hq : b ≤ q) (qe : q ≤ e) {fp : List Loc} {k : Kind} (hs : (C q).seen u fp k) {l : Loc}
    (hl : l ∈ fp) (hsp : program.V.spaceOf l = .global) : (C b).seen u fp k ∨ ∃ m ∈ globals b q, On C m u ∧
      ∃ g i, table.line m = some (g, i) ∧ Act (C m) u g ∧ touches (ℓ.env program c u) (Lockstep.read ((C m).st u)) i fp k := by
  rcases (S.seen le_rfl hq qe u fp k).mp hs with hs | ⟨m, h1, h2, on, acc⟩
  · exact .inl hs
  obtain ⟨mem, h⟩ := acc_global S h1 h2 le_rfl qe on acc hl hsp
  exact .inr ⟨m, mem, on, h⟩

/-- **Global memory stays only read, where it may be**, if each load of the stretch reads what is given. -/
theorem Legal.on (S : Sweep table c b e C r) (h : Legal ℓ c (C b)) (hq : b ≤ q) (qe : q ≤ e)
    (reads : ∀ m ∈ globals b q, ∀ u, On C m u → ∀ g i, table.line m = some (g, i) → Act (C m) u g → ∀ fp k,
      touches (ℓ.env program c u) (Lockstep.read ((C m).st u)) i fp k → k = .read ∧ ∀ l ∈ fp, Given ℓ c l) : Legal ℓ c (C q) := by
  intro u fp k hs l hl hsp
  rcases seen_on S hq qe hs hl hsp with hs | ⟨m, mem, on, g, i, line, act, tc⟩
  · exact h u fp k hs l hl hsp
  obtain ⟨h3, h4⟩ := reads m mem u on g i line act fp k tc
  exact ⟨h3, h4 l hl⟩

end Lachesis.Sampler

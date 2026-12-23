import Proofs.Snapshot.Sampling.Launch

/-!
# The kernel's reads of global memory

A line that loads what the output is decided from (`Reads`) is sound (`can_read`), gives the launch's numbers (`read_eq`), and
reads where it may (`read_given`, for `Legal.on`).
-/
namespace Lachesis.Samp
open Front Lockstep Lockstep.Read Flow
open Targets.FiTopkToppSampling hiding text V

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {b e p : Nat} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}

/-- **A load of the launch's numbers** is sound. -/
theorem can_read (K : Known ℓ c) {C : Cfg ℓ.nthreads}
    (snd : Sound (c := c) written fixed C) {g : Guard Nat} {sem : Strength Rd} {k : Nat} {xs : List Nat} {a : Src Nat}
    (line : table.line p = some (g, .ld sem (.sp .global) k xs a))
    (reads : ∀ u, (C.st u).pc = p → ∃ f, Reads ℓ c (arg C u a) k xs.length f) : Can program c p C := by
  refine can_ld_kept K.shape.flat reach snd line (L := (List.finRange ℓ.nthreads).flatMap fun v => reach.near (C.head v).pc)
    (fun v m hm => List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hm⟩) fun u on _ => ?_
  obtain ⟨f, R⟩ := reads u on
  refine ⟨_, R.elems u, fun fp m => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp m
  exact ⟨fun l hl => K.untouched l (R.given i (List.mem_range.mp hi) l hl), _, R.holds i (List.mem_range.mp hi)⟩

/-- Its registers hold them. -/
theorem read_eq (K : Known ℓ c) (S : Sweep table c b e C r)
    (snd : Sound (c := c) written fixed (C b)) (lo : b ≤ p) (hi : p < e) {u : Fin ℓ.nthreads} (on : On C p u) {g : Guard Nat}
    {sem : Strength Rd} {k : Nat} {xs : List Nat} {a : Src Nat} (line : table.line p = some (g, .ld sem (.sp .global) k xs a))
    (act : Act (C p) u g) {f : Nat → Nat} (R : Reads ℓ c (arg (C p) u a) k xs.length f) :
    ∀ y ∈ xs.zipIdx, V (C (p + 1)) u y.1 = f y.2 := by
  obtain ⟨fps, hf, all⟩ := S.ld lo hi on line act
  cases hf.symm.trans (R.elems u)
  intro y hy
  have lt := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hy)).1
  have h := all y hy (heap ℓ (Lockstep.arg (C p) u a + y.2 * k) k) (by simp [lt])
  have snd := S.sound snd lo hi.le
  refine Lockstep.Holds.unique h ⟨(R.holds _ lt).1, fun j l at_ => ?_⟩
  rw [(snd.kept l (K.untouched l (R.given _ lt l (List.mem_of_getElem? at_)))).1]
  exact (R.holds _ lt).2 j l at_

/-- And its reads are where the output may read. -/
theorem read_given {C : Cfg ℓ.nthreads} {u : Fin ℓ.nthreads} {sem : Strength Rd} {k : Nat} {xs : List Nat} {a : Src Nat} {f : Nat → Nat}
    (R : Reads ℓ c (Lockstep.arg C u a) k xs.length f) {fp : List Loc} {kd : Kind}
    (h : touches (ℓ.env program c u) (Lockstep.read (C.st u)) (.ld sem (.sp .global) k xs a) fp kd) : kd = .read ∧ ∀ l ∈ fp, Given ℓ c l := by
  obtain ⟨rfl, fps, hf, m⟩ := h
  cases hf.symm.trans (R.elems u)
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp m
  exact ⟨rfl, R.given j (List.mem_range.mp hj)⟩

/-- **Tokens of the CTA's row**, from token `j` on, at the address the kernel computes in 64 bits. -/
theorem Known.address (K : Known ℓ c) {j a : Nat} (hj : j < voc ℓ)
    (ha : a = (ℓ.args.getD 0 0 + (voc ℓ * Targets.FiTopkToppSampling.row ℓ program c + j) % 2 ^ 64 * 4 % 2 ^ 64) % 2 ^ 64) :
    a = Targets.FiTopkToppSampling.probs ℓ + 4 * (voc ℓ * Targets.FiTopkToppSampling.row ℓ program c + j) := by
  have h := K.inputs.place j hj
  change _ + 4 * (voc ℓ * _ + j) + 4 ≤ _ at h
  change _ = ℓ.args.getD 0 0 + _
  change ℓ.args.getD 0 0 + _ + 4 ≤ _ at h
  generalize voc ℓ * Targets.FiTopkToppSampling.row ℓ program c = m at *
  omega

/-- The number of chunks is register 144. -/
theorem r144 (K : Known ℓ c) (u : Fin ℓ.nthreads) : fixed.val c u 144 = chunks ℓ := by
  rw [fixed% fixed c u 144, r11 K.shape, Nat.mod_mod]; rfl

/-- Four times the thread's number is register 145. -/
theorem r145 (K : Known ℓ c) (u : Fin ℓ.nthreads) : fixed.val c u 145 = 4 * u := by
  have := K.shape.lt u
  rw [fixed% fixed c u 145, r1 K.shape]; omega

/-- The address the kernel computes for token `j` of the row, at line `m`, from its registers at lines before. -/
theorem token_address (K : Known ℓ c) {b e m : Nat} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}
    (S : Sweep table c b e C r) (snd : Sound (c := c) written fixed (C b)) (lo : b ≤ m) (hi : m ≤ e) {u : Fin ℓ.nthreads} (on : On C m u)
    (known : (Nat.blt m program.body.length && (written.known m).testBit 20) = true) {j k k' a a' ad : Nat} (hj : j < voc ℓ) (hk : k = j)
    (h1 : k' = k % 4294967296 % 18446744073709551616) (place : V (C m) u 146 = voc ℓ * Targets.FiTopkToppSampling.row ℓ program c)
    (h2 : a = (V (C m) u 146 + k') % 18446744073709551616) (h3 : a' = a * 4 % 18446744073709551616)
    (h4 : ad = (V (C m) u 20 + a') % 18446744073709551616) :
    ad = Targets.FiTopkToppSampling.probs ℓ + 4 * (voc ℓ * Targets.FiTopkToppSampling.row ℓ program c + j) := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at known
  have small : voc ℓ < 2 ^ 32 := K.inputs.small
  rw [(S.sound snd lo hi).value (x := 20) on known.1 (by by_reduction) known.2, fixed% fixed c u 20, r3 K.shape] at h4
  refine K.address hj ?_
  rw [h4, h3, h2, place, h1, hk, show j % 4294967296 = j from Nat.mod_eq_of_lt (by omega), show j % 18446744073709551616 = j from Nat.mod_eq_of_lt (by omega)]
  rfl

/-! ## Four tokens at a time

`@past bra m+1; …; ld {x₀, x₁, x₂, x₃}, [ad]` at lines `p` to `m`: the thread's four tokens from `j` on, or the zeros the
registers held where they are past the row. -/

section
variable (K : Known ℓ c) (S : Sweep table c b e C r) (snd : Sound (c := c) written fixed (C b)) {m past ad x₀ x₁ x₂ x₃ j : Nat}
  {o : Int} {sem : Strength Rd} {u : Fin ℓ.nthreads} (lo : b ≤ p) (pm : p < m)
  (branch : table.line p = some (some (past, true), .bra (m + 1))) (within : table.inner (p + 1) m = true) (on : On C p u)
  (h4 : j % 4 = 0) (isPast : V (C p) u past = if voc ℓ ≤ j then 1 else 0)
  (address : j < voc ℓ → V (C m) u ad + o.toNat = Targets.FiTopkToppSampling.probs ℓ + 4 * (voc ℓ * Targets.FiTopkToppSampling.row ℓ program c + j))
include K S lo pm branch within on h4 isPast address

/-- Who loads, reads its row. -/
theorem quad_reads (hi : m ≤ e) (here : On C m u) (ho : 0 ≤ o := by decide) : Reads ℓ c (Lockstep.arg (C m) u (.disp ad 64 o)) 4 4 fun i => prb ℓ c (j + i) := by
  have act := (S.skip lo on branch pm (Nat.lt_succ_self m) hi within).mp here
  rw [act_pos, not_not, isPast] at act
  have lt : j < voc ℓ := by by_contra h; rw [ite_eq_left (by omega)] at act; cases act
  have h := K.inputs.place j lt
  rw [arg_disp ho, address lt]
  convert K.inputs.probs4 j lt h4 using 1
  exact Nat.mod_eq_of_lt (by change _ + 4 * (voc ℓ * _ + j) + 4 ≤ _ at h; omega)

include snd in
/-- **The four probabilities**, 0 past the row's end. -/
theorem quad_eq (hi : m < e) (load : table.line m = some (none, .ld sem (.sp .global) 4 [x₀, x₁, x₂, x₃] (.disp ad 64 o)))
    (zero : ∀ x ∈ [x₀, x₁, x₂, x₃], V (C p) u x = 0) (kept : ∀ x ∈ [x₀, x₁, x₂, x₃], table.free x p m = true) (ho : 0 ≤ o := by decide) :
    V (C (m + 1)) u x₀ = Samp.row (prb ℓ c) (voc ℓ) j ∧ V (C (m + 1)) u x₁ = Samp.row (prb ℓ c) (voc ℓ) (j + 1) ∧
      V (C (m + 1)) u x₂ = Samp.row (prb ℓ c) (voc ℓ) (j + 2) ∧ V (C (m + 1)) u x₃ = Samp.row (prb ℓ c) (voc ℓ) (j + 3) := by
  have four : voc ℓ % 4 = 0 := K.inputs.four
  have skip := S.skip lo on branch pm (Nat.lt_succ_self m) hi.le within
  by_cases here : On C m u
  · have R := quad_reads K S lo pm branch within on h4 isPast address hi.le here ho
    have eq := read_eq K S snd (by omega) hi here load trivial R
    have act := skip.mp here
    rw [act_pos, not_not, isPast] at act
    have lt : j < voc ℓ := by by_contra h; rw [ite_eq_left (by omega)] at act; cases act
    unfold Samp.row
    rw [ite_eq_left lt, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    exact ⟨eq (x₀, 0) (by simp), eq (x₁, 1) (by simp), eq (x₂, 2) (by simp), eq (x₃, 3) (by simp)⟩
  · have act : ¬V (C p) u past = 0 := fun h => here (skip.mpr (by rw [act_pos, not_not]; exact h))
    rw [isPast] at act
    have ge : voc ℓ ≤ j := by by_contra h; exact act (ite_eq_right h)
    have zero : ∀ x ∈ [x₀, x₁, x₂, x₃], V (C (m + 1)) u x = 0 := fun x hx => by
      have := S.kept (kept x hx) lo pm.le hi.le u
      rw [V, S.stay (by omega) hi here, ← V, this]
      exact zero x hx
    unfold Samp.row
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨zero _ (by simp), zero _ (by simp), zero _ (by simp), zero _ (by simp)⟩

end

variable (ℓ c) in
/-- The CTA's row, 0 past the vocabulary. -/
noncomputable abbrev line_ : Nat → Nat := Samp.row (prb ℓ c) (voc ℓ)

section
open Lean
set_option hygiene false in
/-- `row_quad name p id past ad x₀ x₁ x₂ x₃`: the eleven lines from `p` on that load the four tokens from the one register `id` names,
where that is in the row, to registers `x₀` to `x₃`; with `early`, the address is computed before the registers are zeroed. `name_reads`: who loads, reads the row; `name_quad`: the registers then
hold the four probabilities, 0 past the row. -/
macro "row_quad " name:ident p:num id_:num past:num ad:num x0:num x1:num x2:num x3:num early:(" early")? : command => do
  let line := fun k => Syntax.mkNumLit (toString (p.getNat + k))
  let (z, a, br, there) := if early.isSome then (5, 1, 9, mkIdent `on) else (1, 6, 5, mkIdent `in_)
  let named := fun s => mkIdentFrom name (name.getId.appendAfter s)
  `(section
    variable (K : Known ℓ c) (S : Sweep table c b e C r) (snd : Sound (c := c) written fixed (C b)) (lo : b ≤ $p) {u : Fin ℓ.nthreads}
      (on : On C $p u) {j : Nat} (four : j % 4 = 0) (small : j < 2 ^ 32) (is : V (C $p) u $id_ = j)
      (place : V (C $p) u 146 = voc ℓ * Targets.FiTopkToppSampling.row ℓ program c) (voc_ : V (C $p) u 11 = voc ℓ)
    include K S lo on small is voc_

    theorem $(named "_past") (hi : $(line br) ≤ e) : V (C $(line br)) u $past = if voc ℓ ≤ j then 1 else 0 := by
      have a := line% S on $p $(line br) [voc_, is]
      rw [keep32 (v := voc ℓ) (Known.inputs K).small, keep32 small] at a
      exact a

    include snd place
    theorem $(named "_address") (hi : $(line 10) ≤ e) (hj : j < voc ℓ) : V (C $(line 10)) u $ad =
        Targets.FiTopkToppSampling.probs ℓ + 4 * (voc ℓ * Targets.FiTopkToppSampling.row ℓ program c + j) := by
      have past := $(named "_past") K S lo on small is voc_ (by omega)
      have in_ : On C $(line (br + 1)) u := fall% S on $(line br) (show V (C $(line br)) u $past = 0 by rw [past, ite_eq_right (by omega)])
      exact token_address K S snd (by omega) hi (at% S in_ $(line 10)) (by by_reduction) hj (kept% S is $(line 10)) (line% S $there $(line a) $(line 10))
        (kept% S place $(line 10)) (line% S $there $(line (a + 1)) $(line 10)) (line% S $there $(line (a + 2)) $(line 10)) (line% S $there $(line (a + 3)) $(line 10))

    include four
    theorem $(named "_reads") (hi : $(line 10) ≤ e) (here : On C $(line 10) u) :
        Reads ℓ c (Lockstep.arg (C $(line 10)) u (.disp $ad 64 0)) 4 4 fun k => prb ℓ c (j + k) :=
      quad_reads K S (p := $(line br)) (by omega) (by omega) rfl (by by_reduction) (at% S on $(line br)) four
        ($(named "_past") K S lo on small is voc_ (by omega)) ($(named "_address") K S snd lo on small is place voc_ hi) hi here

    theorem $(named "_quad") (hi : $(line 11) ≤ e) : V (C $(line 11)) u $x0 = line_ ℓ c j ∧ V (C $(line 11)) u $x1 = line_ ℓ c (j + 1) ∧
        V (C $(line 11)) u $x2 = line_ ℓ c (j + 2) ∧ V (C $(line 11)) u $x3 = line_ ℓ c (j + 3) := by
      refine quad_eq K S snd (p := $(line br)) (m := $(line 10)) (o := 0) (by omega) (by omega) rfl (by by_reduction) (at% S on $(line br)) four
        ($(named "_past") K S lo on small is voc_ (by omega)) ($(named "_address") K S snd lo on small is place voc_ (by omega)) (by omega) rfl ?_ ?_
      · have a0 := line% S on $(line z) $(line br)
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨(line% S on $(line (z + 3)) $(line br)).trans a0, (line% S on $(line (z + 2)) $(line br)).trans a0, (line% S on $(line (z + 1)) $(line br)).trans a0, a0⟩
      · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨by by_reduction, by by_reduction, by by_reduction, by by_reduction⟩
    end)
end

end Lachesis.Samp

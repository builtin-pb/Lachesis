import Proofs.Snapshot.Sampling.Draw

/-! # The prologue: what the CTA was given, and the generator's first block (lines 0 to 184) -/
namespace Lachesis.Samp
open Front Lockstep.Read
open Lockstep hiding arg
open Targets.FiTopkToppSampling hiding text V

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {n b e p m x y ad k : Nat} {Q : Cfg ℓ.nthreads → Prop}
  {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} {u : Fin ℓ.nthreads}

set_option maxRecDepth 8000

/-! ## The optional tensors

`@absent bra m+1; …; ld x, [ad]` at lines `p` to `m`: a number for each output, or the parameter's for all. -/

section
variable (S : Sweep table c b e C r) (lo : b ≤ p) (pm : p < m) (on : On C p u)
  (branch : table.line p = some (some (y, true), .bra (m + 1))) (within : table.inner (p + 1) m = true) {base : Nat}
  (absent : V (C p) u y = if base = 0 then 1 else 0)
include S lo pm on branch within absent

theorem present (hi : m ≤ e) : On C m u ↔ base ≠ 0 := by
  rw [S.skip lo on branch pm (Nat.lt_succ_self m) hi within, act_pos, not_not, absent]
  split_ifs <;> simp_all

theorem optional (K : Known ℓ c) (snd : Sound (c := c) written fixed (C b)) (hi : m < e) {sem : Strength Rd}
    (load : table.line m = some (none, .ld sem (.sp .global) k [x] (.disp ad 64 0))) {v w : Nat}
    (kept : table.free x p m = true) (before : V (C p) u x = v)
    (reads : On C m u → Reads ℓ c (Lockstep.arg (C m) u (.disp ad 64 0)) k 1 fun _ => w) :
    V (C (m + 1)) u x = if base = 0 then v else w := by
  have here := present S lo pm on branch within absent hi.le
  by_cases h : base = 0
  · have off : ¬On C m u := fun h' => here.mp h' h
    rw [ite_eq_left h, V, S.stay (by omega) hi off, ← V, S.kept kept lo pm.le hi.le, before]
  · rw [ite_eq_right h]
    exact read_eq K S snd (by omega) hi (here.mpr h) load trivial (reads (here.mpr h)) (x, 0) (by simp)

end

/-- The address a thread loads from, where nothing wraps. -/
theorem Known.at_ (K : Known ℓ c) {base i v : Nat} {f : Nat → Nat} (R : Reads ℓ c (base + i) k 1 f) (hk : 0 < k)
    {C : Cfg ℓ.nthreads} (hv : V C u ad = v) (h : v % 18446744073709551616 = (base + i) % 18446744073709551616) :
    Reads ℓ c (Lockstep.arg C u (.disp ad 64 0)) k 1 f := by
  have lt : base + i < 18446744073709551616 := R.lt K.shape.admits hk (by omega)
  rw [arg_disp le_rfl, hv, Int.toNat_zero, Nat.add_zero]
  change Reads ℓ c (v % 18446744073709551616) k 1 f
  rw [h, Nat.mod_eq_of_lt lt]
  exact R

theorem wide {x k : Nat} (hx : x < 2 ^ 32) (hk : k < 2 ^ 32) : ofInt 64 (product 32 false x k) = x * k := by
  have lt : x * k < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hx hk
  have : product 32 false x k = ((x % 2 ^ 32 * (k % 2 ^ 32) : Nat) : Int) := by simp [product]
  rw [this, ofInt_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)]

theorem Known.cta (K : Known ℓ c) : c.val < 2 ^ 31 := by
  have := K.shape.admits.1.1
  have e : ℓ.grid.1 = ℓ.nctas := by simp [KLaunch.nctas, PTX.vol, K.shape.grid]
  have := c.isLt
  omega

/-! ## The numbers given to the CTA -/

section
variable (K : Known ℓ c) (S : Sweep table c 0 e C r) (snd : Sound (c := c) written fixed (C 0)) (on : On C 0 u)
include K S snd on

omit K on in
theorem fix {p x : Nat} (hi : p ≤ e) (hp : p ≤ 185) (on : On C p u) (h : fixed.set.testBit x = true) (h' : (written.known p).testBit x = true) :
    V (C p) u x = fixed.val c u x := (S.sound snd (Nat.zero_le _) hi).value on (by rw [size]; omega) h h'

omit S snd on in
theorem pointer {i : Nat} (h : (program.params.map (·.size))[i]? = some 8) : arg ℓ i % 18446744073709551616 = arg ℓ i :=
  Nat.mod_eq_of_lt ((arg_lt K.shape.admits i 8 h).trans_eq (by norm_num))

omit S snd on in
/-- The test of whether a tensor is given. -/
theorem absent_of {i v : Nat} (h : v = if ℓ.args.getD i 0 % 18446744073709551616 = 0 then 1 else 0) (h8 : (program.params.map (·.size))[i]? = some 8) :
    v = if arg ℓ i = 0 then 1 else 0 := by
  rwa [show ℓ.args.getD i 0 % _ = _ from pointer K h8] at h

/-- A parameter, where the prologue has loaded it. -/
theorem given (i : Nat) (q : Nat) (ok : loads i = true) (free : table.free (i + 3) (i + 1) q = true) (in_ : (Nat.ble (i + 1) q && table.inner 0 i) = true)
    (hi : q ≤ e) : V (C q) u (i + 3) = ℓ.args.getD i 0 := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at in_
  exact (S.kept free (by omega) in_.1 hi u).trans (loaded K.shape c u ok S snd (Nat.zero_le _) (by omega) (S.join le_rfl (Nat.zero_le _) (by omega) in_.2 on))

theorem seeds_at (hi : 21 ≤ e) : V (C 21) u 23 = if seeds ℓ = 0 then 1 else 0 :=
  absent_of K (line% S on 20 21 [(fix% S snd on 12 21).trans (param K.shape c u (i := 9) (by by_reduction))]) (by rw [sizes]; rfl)

theorem seed_at (hi : 26 ≤ e) (on' : On C 26 u) : Reads ℓ c (Lockstep.arg (C 26) u (.disp 27 64 0)) 8 1 fun _ => seed ℓ program c := by
  have on21 := at% S on 21
  have h := (present (p := 21) (m := 26) S (Nat.zero_le _) (by omega) on21 rfl (by by_reduction) (seeds_at K S snd on (by omega)) hi).mp on'
  refine K.at_ (K.inputs.seed h) (by omega) (fix S snd hi (by omega) on' (by by_reduction) (by by_reduction)) ?_
  have := K.cta
  have st := K.inputs.strides.1
  have le : arg ℓ 13 * c.val ≤ c.val := by simpa using Nat.mul_le_mul_right c.val st
  rw [fixed% fixed c u 27, param K.shape c u (i := 9) (by by_reduction), param K.shape c u (i := 13) (by by_reduction), r0 K.shape]
  change (arg ℓ 9 + ofInt 64 (product 32 false (arg ℓ 13 * c % 4294967296) 8)) % _ % _ = (arg ℓ 9 + 8 * (arg ℓ 13 * c)) % _
  rw [Nat.mod_eq_of_lt (a := arg ℓ 13 * c) (by omega), wide (by omega) (by omega), Nat.mod_mod, Nat.mul_comm 8]

theorem seed_eq (hi : 27 ≤ e) : V (C 27) u 13 = seed ℓ program c := by
  rw [optional (p := 21) (m := 26) S (Nat.zero_le _) (by omega) (at% S on 21) rfl (by by_reduction) (seeds_at K S snd on (by omega)) K snd (by omega) (load := rfl)
    (by by_reduction) (given K S snd on 10 21 (by by_reduction) (by by_reduction) (by by_reduction) (by omega)) (seed_at K S snd on (by omega))]
  unfold seed; split <;> rfl

theorem offsets_at (hi : 28 ≤ e) : V (C 28) u 28 = if offsets ℓ = 0 then 1 else 0 :=
  absent_of K (line% S on 27 28 [(fix% S snd on 14 28).trans (param K.shape c u (i := 11) (by by_reduction))]) (by rw [sizes]; rfl)

theorem offset_at (hi : 33 ≤ e) (on' : On C 33 u) : Reads ℓ c (Lockstep.arg (C 33) u (.disp 32 64 0)) 8 1 fun _ => offset ℓ program c := by
  have h := (present (p := 28) (m := 33) S (Nat.zero_le _) (by omega) (at% S on 28) rfl (by by_reduction) (offsets_at K S snd on (by omega)) hi).mp on'
  refine K.at_ (K.inputs.offset h) (by omega) (fix S snd hi (by omega) on' (by by_reduction) (by by_reduction)) ?_
  have := K.cta
  have st := K.inputs.strides.2
  have le : arg ℓ 14 * c.val ≤ c.val := by simpa using Nat.mul_le_mul_right c.val st
  rw [fixed% fixed c u 32, param K.shape c u (i := 11) (by by_reduction), param K.shape c u (i := 14) (by by_reduction), r0 K.shape]
  change (arg ℓ 11 + ofInt 64 (product 32 false (arg ℓ 14 * c % 4294967296) 8)) % _ % _ = (arg ℓ 11 + 8 * (arg ℓ 14 * c)) % _
  rw [Nat.mod_eq_of_lt (a := arg ℓ 14 * c) (by omega), wide (by omega) (by omega), Nat.mod_mod, Nat.mul_comm 8]

theorem offset_eq (hi : 34 ≤ e) : V (C 34) u 15 = offset ℓ program c := by
  rw [optional (p := 28) (m := 33) S (Nat.zero_le _) (by omega) (at% S on 28) rfl (by by_reduction) (offsets_at K S snd on (by omega)) K snd (by omega) (load := rfl)
    (by by_reduction) (given K S snd on 12 28 (by by_reduction) (by by_reduction) (by by_reduction) (by omega)) (offset_at K S snd on (by omega))]
  unfold offset; split <;> rfl

theorem indices_at (hi : 61 ≤ e) : V (C 61) u 59 = if indices ℓ = 0 then 1 else 0 :=
  absent_of K (line% S on 59 61 [(fix% S snd on 8 61).trans (param K.shape c u (i := 5) (by by_reduction))]) (by rw [sizes]; rfl)

theorem row_at (hi : 65 ≤ e) (on' : On C 65 u) :
    Reads ℓ c (Lockstep.arg (C 65) u (.disp 63 64 0)) 4 1 fun _ => Targets.FiTopkToppSampling.row ℓ program c := by
  have h := (present (p := 61) (m := 65) S (Nat.zero_le _) (by omega) (at% S on 61) rfl (by by_reduction) (indices_at K S snd on (by omega)) hi).mp on'
  refine K.at_ (K.inputs.index h) (by omega) (fix S snd hi (by omega) on' (by by_reduction) (by by_reduction)) ?_
  have := K.cta
  rw [fixed% fixed c u 63, param K.shape c u (i := 5) (by by_reduction), r0 K.shape]
  change (arg ℓ 5 + ofInt 64 (product 32 false c 4)) % _ % _ = (arg ℓ 5 + 4 * c) % _
  rw [wide (by omega) (by omega), Nat.mod_mod, Nat.mul_comm 4]

theorem row_eq (hi : 66 ≤ e) : V (C 66) u 60 = Targets.FiTopkToppSampling.row ℓ program c := by
  rw [optional (p := 61) (m := 65) S (Nat.zero_le _) (by omega) (at% S on 61) rfl (by by_reduction) (indices_at K S snd on (by omega)) K snd (by omega) (load := rfl)
    (by by_reduction) (v := c) ((line% S on 60 61).trans (by
      rw [fix (p := 61) S snd (by omega) (by omega) (at% S on 61) (x := 21) (by by_reduction) (by by_reduction), fixed% fixed c u 21, r0 K.shape]))
    (row_at K S snd on (by omega))]
  unfold Targets.FiTopkToppSampling.row; split <;> rfl

open Lean in
set_option hygiene false in
/-- `threshold_ f p y ad i j x`: the threshold `f`, one number a row, its tensor parameter `i` and the number for all parameter `j`. Line `p` branches
on `y`, whether there is a tensor; the four lines after it load the row's number from address `ad` into `x`. `f`'s three facts: that test,
what the load reads, and what `x` then holds. -/
local macro "threshold_ " f:ident p:num y:num ad:num i:num j:num x:num : command => do
  let line := fun k => Syntax.mkNumLit (toString (p.getNat + k))
  let named := fun s => mkIdentFrom f (f.getId.appendAfter s)
  let base := Syntax.mkNumLit (toString (i.getNat + 3))
  let source := mkIdentFrom f (`K.inputs ++ f.getId)
  `(section
    theorem $(named "s_at") (hi : $p ≤ e) : V (C $p) u $y = if $(named "s") ℓ = 0 then 1 else 0 :=
      absent_of K (line% S on ($p - 1) $p [(fix% S snd on $base $p).trans (param K.shape c u (i := $i) (by by_reduction))]) (by rw [sizes]; rfl)

    theorem $(named "_at") (hi : $(line 4) ≤ e) (on' : On C $(line 4) u) :
        Reads ℓ c (Lockstep.arg (C $(line 4)) u (.disp $ad 64 0)) 4 1 fun _ => $f ℓ program c := by
      have none_ := $(named "s_at") K S snd on (by omega)
      have h := (present (p := $p) (m := $(line 4)) S (Nat.zero_le _) (by omega) (at% S on $p) rfl (by by_reduction) none_ hi).mp on'
      have in_ : On C $(line 1) u := fall% S on $p (none_.trans (ite_eq_right h))
      have a0 := line% S in_ $(line 1) $(line 4)
      have a1 := line% S in_ $(line 2) $(line 4) [row_eq K S snd on (by omega)]
      have a2 := line% S in_ $(line 3) $(line 4) [a0, a1, (fix% S snd on' $base $(line 4)).trans (param K.shape c u (i := $i) (by by_reduction))]
      rw [wide K.inputs.rows (by omega)] at a2
      refine K.at_ ($source h) (by omega) a2 ?_
      change (arg ℓ $i + _) % _ % _ = (arg ℓ $i + _) % _
      rw [Nat.mod_mod, Nat.mul_comm 4]

    theorem $(named "_eq") (hi : $(line 5) ≤ e) : V (C $(line 5)) u $x = $f ℓ program c := by
      rw [optional (p := $p) (m := $(line 4)) S (Nat.zero_le _) (by omega) (at% S on $p) rfl (by by_reduction) ($(named "s_at") K S snd on (by omega)) K snd (by omega)
        (load := rfl) (by by_reduction) (given K S snd on $j $p (by by_reduction) (by by_reduction) (by by_reduction) (by omega)) ($(named "_at") K S snd on (by omega))]
      unfold $f; split <;> rfl
    end)

threshold_ topK 67 64 67 1 6 9
threshold_ topP 73 68 71 2 7 10

/-- Each of the five loads reads what is given. -/
theorem reads_at (hi : m ≤ e) (hm : m ∈ [26, 33, 65, 71, 77]) (on' : On C m u) :
    ∃ ad k x sem f, table.line m = some (none, .ld sem (.sp .global) k [x] (.disp ad 64 0)) ∧
      Reads ℓ c (Lockstep.arg (C m) u (.disp ad 64 0)) k 1 f := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, _, rfl, seed_at K S snd on hi on'⟩
  · exact ⟨_, _, _, _, _, rfl, offset_at K S snd on hi on'⟩
  · exact ⟨_, _, _, _, _, rfl, row_at K S snd on hi on'⟩
  · exact ⟨_, _, _, _, _, rfl, topK_at K S snd on hi on'⟩
  · exact ⟨_, _, _, _, _, rfl, topP_at K S snd on hi on'⟩

omit K snd in
/-- **The generator's first block** (lines 41 to 178). -/
theorem first_words (hi : 185 ≤ e) (hk : V (C 185) u 33 = bits (seed ℓ program c) 0 32) (hl : V (C 185) u 35 = bits (seed ℓ program c) 32 32)
    (h0 : V (C 185) u 38 < 2 ^ 32) (h1 : V (C 185) u 40 < 2 ^ 32) (h2 : V (C 185) u 21 < 2 ^ 32) :
    philox (seed ℓ program c) (V (C 185) u 38 + 2 ^ 32 * V (C 185) u 40 + 2 ^ 64 * V (C 185) u 21 + 2 ^ 96 * 0) =
      [V (C 185) u 170, V (C 185) u 171, V (C 185) u 166, V (C 185) u 172] := by
  have on78 := at% S on 78
  have on34 := at% S on 34
  have a := line% S on78 78 185
  have b := line% S on78 82 185
  have t0 := Drawn.rounds (seed := seed ℓ program c) h0 h1 h2 (c3 := 0) (by omega)
  have t1 := Rounds.first_zero t0 hk hl (hi_of a (line% S on78 79 185)) (lo_of (line% S on78 86 185)) (xo_of (line% S on78 80 185))
    (xo_of (line% S on78 81 185)) (hi_of b (line% S on78 83 185)) (lo_of (line% S on78 90 185)) (xo_of (line% S on78 84 185))
  have t2 := round% t1 hk hl (ad_of (line% S on34 41 185)) (ad_of (line% S on34 42 185)) a b S on78 185 85 94 87 88 89 98 91 92
  have t3 := round% t2 hk hl (ad_of (line% S on34 43 185)) (ad_of (line% S on34 44 185)) a b S on78 185 93 102 95 96 97 106 99 100
  have t4 := round% t3 hk hl (ad_of (line% S on34 45 185)) (ad_of (line% S on34 46 185)) a b S on78 185 101 110 103 104 105 114 107 108
  have t5 := round% t4 hk hl (ad_of (line% S on34 47 185)) (ad_of (line% S on34 48 185)) a b S on78 185 109 118 111 112 113 122 115 116
  have t6 := round% t5 hk hl (ad_of (line% S on34 49 185)) (ad_of (line% S on34 50 185)) a b S on78 185 117 126 119 120 121 130 123 124
  have t7 := round% t6 hk hl (ad_of (line% S on34 51 185)) (ad_of (line% S on34 52 185)) a b S on78 185 125 134 127 128 129 138 131 132
  have t8 := round% t7 hk hl (ad_of (line% S on34 53 185)) (ad_of (line% S on34 54 185)) a b S on78 185 133 142 135 136 137 146 139 140
  have t9 := round% t8 hk hl (ad_of (line% S on34 55 185)) (ad_of (line% S on34 56 185)) a b S on78 185 141 174 143 144 145 170 147 148
  have t10 := round% t9 hk hl (ad_of (line% S on34 57 185)) (ad_of (line% S on34 58 185)) a b S on78 185 173 177 175 176 169 178 171 172
  exact t10.done

end

/-- **The prologue** leads to the first round: no token excluded yet, the whole weight 1 to draw from. -/
theorem prologue (K : Known ℓ c) (rest : ∀ C', Round ℓ c 0 0 0x3F800000 0x3F800000 C' → Wins program c Q n C') :
    Wins program c Q (n + (185 - 0)) (Lockstep.first program c) := by
  have H := K.shape
  have small := K.inputs.small
  have b31 := K.cta
  have on {C : Nat → Cfg ℓ.nthreads} (h0 : C 0 = Lockstep.first program c) (u) : On C 0 u := by rw [On, h0]; rfl
  refine Wins.run H.flat written fixed (by omega) (by rw [size]; omega) (by by_reduction)
    (fun u => Nat.zero_le _) Sound.first (fun C r h0 p hp S snd _ => ?_) (fun C r h0 S snd => ?_)
  · have snd0 : Sound (c := c) written fixed (C 0) := h0 ▸ Sound.first
    rw [show table.busy 0 185 = List.range 15 ++ [26, 33, 65, 71, 77] by by_reduction, List.mem_append] at hp
    rcases hp with hp | hp
    · refine can_param H c ?_ snd
      exact List.all_eq_true.mp (by by_reduction : (List.range 15).all loads = true) p hp
    · rcases isEmpty_or_nonempty (Fin ℓ.nthreads) with empty | ⟨⟨v⟩⟩
      · exact absurd H.threads (by have := Fin.isEmpty_iff.mp empty; omega)
      have line : ∃ ad k x sem, table.line p = some (none, .ld sem (.sp .global) k [x] (.disp ad 64 0)) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, rfl⟩
      obtain ⟨ad, k, x, sem, line⟩ := line
      refine can_read K snd line fun u on' => ?_
      obtain ⟨_, _, _, _, f, line', R⟩ := reads_at K S snd0 (on h0 u) le_rfl hp on'
      cases line.symm.trans line'
      exact ⟨f, R⟩
  · have on := on h0
    have snd0 : Sound (c := c) written fixed (C 0) := h0 ▸ Sound.first
    have legal : Legal ℓ c (C 185) := Legal.on S (fun u fp k h => by rw [h0] at h; exact h.elim) (by omega) le_rfl
      fun m hm u on' g i line act fp k tc => by
        rw [show globals 0 185 = [26, 33, 65, 71, 77] from by by_reduction] at hm
        obtain ⟨_, _, _, _, f, line', R⟩ := reads_at K S snd0 (on u) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega) hm on'
        cases line.symm.trans line'
        exact read_given R tc
    have clear : Clear ℓ c 2060 (reach.near 0) (C 185) := Clear.on S (by omega) snd0
      ⟨fun v fp k h => by rw [h0] at h; exact h.elim, fun v m hm => by rw [h0] at hm; exact hm⟩ (by by_reduction) (by by_reduction)
    have mv : ∀ {x p : Nat}, table.free x p 185 = true → p ≤ 185 → ∀ u, V (C 185) u x = V (C p) u x := fun h hp =>
      S.kept h (Nat.zero_le _) hp le_rfl
    have cta (u) : V (C 185) u 21 = c := by
      rw [fix S snd0 le_rfl le_rfl (at% S (on u) 185) (x := 21) (by by_reduction) (by by_reduction), fixed% fixed c u 21, r0 H]
    have k13 (u) : V (C 185) u 13 = seed ℓ program c := (mv (by by_reduction) (by omega) u).trans (seed_eq K S snd0 (on u) (by omega))
    have k15 (u) : V (C 185) u 15 = offset ℓ program c := (mv (by by_reduction) (by omega) u).trans (offset_eq K S snd0 (on u) (by omega))
    have fits := K.inputs.wide
    have k33 (u) : V (C 185) u 33 = bits (seed ℓ program c) 0 32 := by
      have h := line% S (on u) 34 185
      rw [k13] at h; unfold bits; omega
    have k35 (u) : V (C 185) u 35 = bits (seed ℓ program c) 32 32 := by
      have h := (line% S (on u) 35 185).2
      rwa [k13] at h
    have k38 (u) : V (C 185) u 38 = offset ℓ program c / 4 % 2 ^ 32 := by
      have h := line% S (on u) 38 185
      have h' := line% S (on u) 37 185
      rw [k15] at h'; omega
    have k40 (u) : V (C 185) u 40 = offset ℓ program c / 2 ^ 34 := by
      have h := line% S (on u) 40 185
      have h' := line% S (on u) 39 185
      rw [k15] at h'; omega
    have k173 (u) : V (C 185) u 173 = offset ℓ program c % 4 := by
      have h := line% S (on u) 179 185
      have h' := line% S (on u) 36 185
      rw [Nat.and_two_pow_sub_one_eq_mod _ 2] at h
      rw [k15] at h'; omega
    have h174 (u) := line% S (on u) 180 185
    refine rest _ {
      sound := snd
      legal
      k := fun u => (mv (by by_reduction) (by omega) u).trans (topK_eq K S snd0 (on u) (by omega))
      p := fun u => (mv (by by_reduction) (by omega) u).trans (topP_eq K S snd0 (on u) (by omega))
      keys := fun u => ⟨k33 u, k35 u, line% S (on u) 52 185, line% S (on u) 53 185, line% S (on u) 54 185, line% S (on u) 55 185⟩
      place := fun u => ?_
      here := fun u => at% S (on u) 185
      clear := ⟨_, clear⟩
      isLow := fun u => line% S (on u) 182 185
      isHigh := fun u => (line% S (on u) 184 185).trans (h174 u)
      isQ := h174
      drawn := fun u => ?_ }
    · have h := line% S (on u) 152 185
      rw [mv (p := 66) (x := 60) (by by_reduction) (by omega), row_eq K S snd0 (on u) (by omega), wide K.inputs.rows (by
        rw [fix S snd0 le_rfl le_rfl (at% S (on u) 185) (x := 11) (by by_reduction) (by by_reduction), r11 H]; exact small),
        fix S snd0 le_rfl le_rfl (at% S (on u) 185) (x := 11) (by by_reduction) (by by_reduction), r11 H, Nat.mul_comm] at h
      exact h
    · rw [line% S (on u) 183 185, line% S (on u) 181 185, cta]
      refine .start K.inputs.wide (by omega) (k173 u) (k38 u) (k40 u) ?_
      have := K.inputs.wide
      have w := first_words S (on u) le_rfl (k33 u) (k35 u) (by rw [k38]; omega) (by rw [k40]; omega) (by rw [cta]; omega)
      rwa [cta] at w

end Lachesis.Samp

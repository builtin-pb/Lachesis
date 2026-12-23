import Proofs.Snapshot.Sampling.Sites
import Proofs.Snapshot.Sampling.Halves
import Proofs.Snapshot.Sampling.Trees.Running

/-! # Reading the scan: registers by thread, the warps' words, and one step of a warp's sum -/

namespace Lachesis.Samp
open Front Lockstep Lockstep.Read
open Targets.FiTopkToppSampling (Less Weigh)

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} {b e : Nat}

/-- Register `x` by thread number. -/
def col {N : Nat} (C : Cfg N) (x t : Nat) : Nat := if h : t < N then V C ⟨t, h⟩ x else 0

theorem col_eq {N : Nat} {C : Cfg N} {x : Nat} (u : Fin N) : V C u x = col C x u.val := by simp [col, u.isLt]
theorem col_mate {N : Nat} {C : Cfg N} {x j : Nat} (warps : N % 32 = 0) (u : Fin N) (hj : j < 32) :
    V C (mate u j) x = col C x (32 * (u.val / 32) + j) := by rw [col_eq, mate_val warps u hj]

/-- What a chunk's reading starts from: the row `P` of `n` tokens, the threshold `x`, the target `q` and the chunk `i`. -/
structure Task where
  (P : Nat → Nat)
  (n x q i : Nat)

/-- A token's probability, 0 if not above the threshold. -/
abbrev Task.kept (K : Task) (j : Nat) : Nat := adds (row K.P K.n) K.x j

/-- One step of a warp's sum: the shuffle at `p` brings the word of the lane `k` further, and the next line adds it where there
is such a lane. `k` and `k31` give the shuffle's amount and its last lane, `src` the word each lane offers; `N` is the CTA's
threads. -/
macro "halving " N:term:max S:term:max on:term:max p:term:max p':term:max q:term:max k:term:max k31:term:max src:term:max : tactic => `(tactic| (
  intro t ht lt
  have h1 := line% $S ($on ⟨t, by omega⟩) $p $q
  have h2 := line% $S ($on ⟨t, by omega⟩) $p' $q
  have k1 := line% $S ($on ⟨t, by omega⟩) $k $q
  have k2 := line% $S ($on ⟨t, by omega⟩) $k31 $q
  rw [k1, k2, shfl_down _ (by omega), ite_eq_left lt] at h1
  have h3 := h2.1 (by rw [h1.2]; exact one_ne_zero)
  have : (mate (⟨t, by omega⟩ : Fin $N) (t % 32 + _)).val = _ := mate_val (by omega) _ lt
  rw [h1.1] at h3
  simp only [$src:term, col_eq, this] at h3
  convert (weighs (P := id) (x := 0) (k := 0)).comm (.of h3) using 3
  all_goals first | rfl | omega))

/-- One step of a scan's way up: the shuffle at `p` brings the word `m` lanes before, the next line adds it and the one after
chooses by the predicate of line `f`, on a number of the lane that `mask` gives. `rx` and `ra` are the word's and the sum's
registers, `D` the CTA at line `q`, `on` places the threads. -/
macro "way_up " m:term:max N:term:max S:term:max on:term:max D:term:max p:term:max q:term:max rx:term:max ra:term:max f:term:max mask:term:max :
    tactic => `(tactic| (
  refine Up.of (x := col $D $rx) (a := col $D $ra) (by simp) (fun t ht le => ?_) (fun t ht => ?_) (fun t ht => ?_)
  · have h := (line% $S ($on ⟨t, by omega⟩ ht) $p $q).1
    rw [shfl_up _ (by omega), ite_eq_left le] at h
    have : (mate (⟨t, by omega⟩ : Fin $N) (t % 32 - $m)).val = _ := mate_val (by omega) _ (by omega)
    simp only [col_eq, this] at h
    convert h using 3
    omega
  · have h := line% $S ($on ⟨t, by omega⟩ ht) ($p + 1) $q
    simp only [col_eq] at h
    exact .of h
  · have h := line% $S ($on ⟨t, by omega⟩ ht) ($p + 2) $q
    have h' := line% $S ($on ⟨t, by omega⟩ ht) $f $q
    have m := $mask t (by omega)
    simp only [col_eq] at h h'
    rw [m] at h'
    split_ifs at h h' ⊢ <;> omega))

/-- One step of its way down: the shuffle at `p` brings the word of the lane that differs in the step's bit, the next line adds
it, and the two after choose, the first by line `f`, the second by line `f'`. -/
macro "way_down " m:term:max N:term:max S:term:max on:term:max D:term:max p:term:max q:term:max rx:term:max ra:term:max f:term:max f':term:max
    mask:term:max : tactic => `(tactic| (
  refine Down.of (x := col $D $rx) (a := col $D $ra) (by simp) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
  · have h := (line% $S ($on ⟨t, by omega⟩ ht) $p $q).1
    have small : t % 32 ^^^ $m < 32 := Nat.xor_lt_two_pow (n := 5) (by omega) (by omega)
    rw [shfl_bfly _ (by omega)] at h
    have : (mate (⟨t, by omega⟩ : Fin $N) (t % 32 ^^^ $m)).val = _ := mate_val (by omega) _ small
    simp only [col_eq, this] at h
    rw [ht] at h
    exact h
  · have h := line% $S ($on ⟨t, by omega⟩ ht) ($p + 1) $q
    simp only [col_eq] at h
    exact .of h
  · have h := line% $S ($on ⟨t, by omega⟩ ht) ($p + 2) $q
    have g := line% $S ($on ⟨t, by omega⟩ ht) ($p + 3) $q
    have h' := line% $S ($on ⟨t, by omega⟩ ht) $f $q
    have g' := line% $S ($on ⟨t, by omega⟩ ht) $f' $q
    have m := $mask t (by omega)
    simp only [col_eq] at h h' g g'
    rw [m] at h' g'
    split_ifs at h h' g g' ⊢ <;> omega))

/-- The last step down, whose lanes all move: the odd ones take the sum, the others the word. -/
macro "way_out " N:term:max S:term:max on:term:max D:term:max p:term:max q:term:max rx:term:max ra:term:max f:term:max mask:term:max :
    tactic => `(tactic| (
  refine Down.of (x := col $D $rx) (a := col $D $ra) (by simp) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
  · have h := (line% $S ($on ⟨t, by omega⟩ ht) $p $q).1
    have small : t % 32 ^^^ 1 < 32 := Nat.xor_lt_two_pow (n := 5) (by omega) (by omega)
    rw [shfl_bfly _ (by omega)] at h
    have : (mate (⟨t, by omega⟩ : Fin $N) (t % 32 ^^^ 1)).val = _ := mate_val (by omega) _ small
    simp only [col_eq, this] at h
    rw [ht] at h
    exact h
  · have h := line% $S ($on ⟨t, by omega⟩ ht) ($p + 1) $q
    simp only [col_eq] at h
    exact .of h
  · have h := line% $S ($on ⟨t, by omega⟩ ht) ($p + 2) $q
    have h' := line% $S ($on ⟨t, by omega⟩ ht) $f $q
    have m := $mask t (by omega)
    simp only [col_eq] at h h'
    rw [m] at h'
    split_ifs at h h' ⊢ <;> omega))

/-- Who runs the body of a branch whose predicate the launch fixes: `who H S snd on c u a p x`, for the branch at `a`, line `p`
in its body and the predicate's register `x`. -/
macro "who " H:term:max S:term:max snd:term:max on:term:max c:term:max u:term:max a:term:max p:term:max x:term:max : tactic => `(tactic| (
  rw [skip% $S ($on $u) $a $p, fix% $S $snd ($on $u) $x $a, fixed% fixed $c $u $x]
  simp only [r1 $H, r2]
  have := Shape.lt $H $u
  split <;> first | omega | grind))

/-- The words the 32 warps left in the array, `v w` at `o + s w`. -/
def Words (c : Fin ℓ.nctas) (C : Cfg ℓ.nthreads) (s o : Nat) (v : Nat → Nat) : Prop := ∀ w < 32, Holds C.mem (cells c table 4 (o + s * w)) (v w)

/-- A load of the warps' words by thread 0 finds numbers. -/
theorem Words.full {C : Cfg ℓ.nthreads} {v f : Nat → Nat} (words : Words c C 4 32 v) {n len : Nat}
    (at_ : (Nat.ble 1056 n && Nat.ble (n + 4 * len) 1184 && Nat.beq (n % 4) 0) = true) :
    ∀ i < len, ∃ v, Holds C.mem (cells c table 4 (valueOf f (.shared n) - 1024 + i * 4)) v := by
  intro i hi
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at at_
  rw [value_shared]
  refine ⟨v ((n - 1056) / 4 + i), ?_⟩
  have := words ((n - 1056) / 4 + i) (by omega)
  rwa [show 32 + 4 * ((n - 1056) / 4 + i) = n - 1024 + i * 4 by omega] at this

/-- What thread 0 reads of the warps' words. -/
theorem Words.read {A B : Cfg ℓ.nthreads} {s o m y : Nat} {v : Nat → Nat} (words : Words c A s o v) (same : B.mem = A.mem) (w : Nat)
    (h : Holds B.mem (cells c table 4 m) y) (hw : w < 32) (hm : m = o + s * w) : y = v w := (hm ▸ same ▸ h).unique (words w hw)

/-- One more warp's word added, by the addition `A`: `join` takes the sum `G w` of the warps before warp `w` past it. -/
theorem next (G : Nat → Nat → Prop) (A : Nat → Nat → Nat → Prop) {v : Nat → Nat} (join : ∀ {w s z}, 0 < w → w < 32 → G w s → A s (v w) z → G (w + 1) z)
    {w s y z : Nat} (pos : 0 < w) (hw : w < 32) (h : G w s) (e : y = v w) (a : A s y z) : G (w + 1) z := join pos hw h (e ▸ a)

/-- Memory as the phase's start left it, at each line of it. -/
theorem during (S : Sweep table c b e C r) {p z : Nat} (none' : table.open_ p z = true) (lo : b ≤ p) (hi : z ≤ e) (q : Nat) (pq : p ≤ q) (qz : q ≤ z) :
    (C q).mem = (C p).mem :=
  S.mem (Table.open_iff.mpr fun a m lo => by have := Table.open_iff.mp none' a m lo; omega) lo pq (by omega)

open Lean in
/-- Thread 0 adds the other warps' words, one by one with `A`: from `h`, the first warp's, to the whole CTA's. Its loads `line n warp` each
fill `n` registers, from that warp's on, and the lines after a load add them. A warp has `each` registers, and the `side`-th counts. -/
macro "gather_ " each:num side:num G:term:max A:term:max join:term:max words:term:max same:term:max add:term:max S:term:max on:term:max q:term:max h:ident
    "[" loads:(ppSpace term:max num num),* "]" : tactic => do
  let num := fun k => Syntax.mkNumLit (toString k)
  let mut out : Array (TSyntax `tactic) := #[]
  for l in loads.getElems do
    let line : Lean.Term := ⟨l.raw[0]!⟩
    let width := l.raw[1]!.toNat
    let warp := l.raw[2]!.toNat
    for j in [0:width / each.getNat] do
      let k := each.getNat * j + side.getNat
      let mut got ← `(line% $S $on $line $q)
      for _ in [0:k] do got ← `(And.right $got)
      if k + 1 < width then got ← `(And.left $got)
      out := out.push (← `(tactic| have $h := next $G $A $join (w := $(num (warp + j))) (by omega) (by omega) $h
        (Words.read $words ($same $line (by omega) (by omega)) $(num (warp + j)) $got (by omega) rfl) ($add (line% $S $on ($line + $(num (1 + k))) $q))))
  `(tactic| ($[$out]*))

/-- The numbers of one list are among another's. -/
theorem among {xs ys : List Nat} (h : xs.all (fun p => ys.any (Nat.beq p)) = true) {p : Nat} (hp : p ∈ xs) : p ∈ ys := by
  simpa using List.all_eq_true.mp h p hp

/-- `lines_ h [p, …] => t`: from `h : p = … ∨ … ∨ rest`, runs `t` for each of these lines, `here_` in it standing for the line. -/
syntax "lines_ " ident " [" term,* "]" " => " tactic : tactic
open Lean in
macro_rules
  | `(tactic| lines_ $h [$ps,*] => $t) => do
    let mut out : Array (TSyntax `tactic) := #[]
    for p in ps.getElems do
      let t' ← t.raw.replaceM fun s => return if s.isIdent && s.getId == `here_ then some p.raw else none
      out := out.push (← `(tactic| (rcases $h:ident with e | $h:ident; · subst e; $(⟨t'⟩):tactic)))
    `(tactic| ($[$out]*))

end Lachesis.Samp

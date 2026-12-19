import Proofs.FA4.Output.Block.Exponent
import Proofs.FA4.Output.Block.Sum
import Proofs.Kit.Value.Round.Convert

/-!
# Equality through the row reductions

Scalar arithmetic factors through the model's exact values. Two choices of
NaN payload need only agree after decoding, whereas a finite result gives
equality of words, including the sign bit of zero. Apply this observation
to the very same max and sum trees as the accuracy theorem.
-/

namespace Lachesis.FA4.Out.Exact

open Lachesis.Float (f16 f32 Fmt Ex)
open Softmax

variable {o : Float.Arith} {m : Float.Mode} {xs ys : List Nat} {x y : Nat}

theorem nan_of_none
    (h : (AluOp.flt o f32 1 m false false).gives xs x)
    (hr : f32.round m false false (o.eval m (xs.map (f32.ex false))) = none) :
    f32.ex false x = .nan false := by
  have hn := ((AluOp.gives_flt_none (o := o) (f := f32) (m := m) (xs := xs)
    (ftz := false) (sat := false) hr).mp h).2
  simp [Fmt.ex,Fmt.decode,hn]

theorem scalar
    (h : (AluOp.flt o f32 1 m false false).gives xs x)
    (h' : (AluOp.flt o f32 1 m false false).gives ys y)
    (he : xs.map (f32.ex false) = ys.map (f32.ex false)) :
    x = y ∨ f32.ex false x = .nan false ∧ f32.ex false y = .nan false := by
  cases hr : f32.round m false false (o.eval m (xs.map (f32.ex false))) with
  | none =>
    refine .inr ⟨nan_of_none h hr,nan_of_none h' ?_⟩
    rwa [← he]
  | some w =>
    refine .inl ((Float.f32_scalar h hr).trans (Float.f32_scalar h' ?_).symm)
    rwa [← he]

theorem decoded
    (h : (AluOp.flt o f32 1 m false false).gives xs x)
    (h' : (AluOp.flt o f32 1 m false false).gives ys y)
    (he : xs.map (f32.ex false) = ys.map (f32.ex false)) :
    f32.ex false x = f32.ex false y := by
  rcases scalar h h' he with rfl|⟨a,b⟩
  · rfl
  exact a.trans b.symm

theorem finite
    (h : (AluOp.flt o f32 1 m false false).gives xs x)
    (h' : (AluOp.flt o f32 1 m false false).gives ys y)
    (he : xs.map (f32.ex false) = ys.map (f32.ex false))
    (hf : (f32.ex false x).fin = true) : x = y := by
  rcases scalar h h' he with eq|⟨a,-⟩
  · exact eq
  rw [a] at hf
  contradiction

/-- Equal finite inputs on one lane give identical half words there.
The other lane's inputs can differ. -/
theorem half {i h l h' l' : Nat}
    (a : convert.gives [h,l] x) (b : convert.gives [h',l'] y) (hi : i < 2)
    (he : f32.ex false (if i = 0 then l else h) = f32.ex false (if i = 0 then l' else h'))
    (hf : (f32.ex false (if i = 0 then l else h)).fin = true) :
    bits x (16*i) 16 = bits y (16*i) 16 := by
  obtain ⟨v,hv⟩ := Float.Fmt.round_fin (f := f16) (.inl rfl) hf
  exact ((Float.half_words a).2 hi hv).trans
    ((Float.half_words b).2 hi (he ▸ hv : f16.round .rn false false _ = some v)).symm

/-! The relations below only compare values that the two trees actually give.
The reduction inputs are needed at indices below 128 only. -/

private def Same (read : Nat → Ex) (s t : Set Nat) : Prop :=
  ∀ ⦃u v⦄, u ∈ s → v ∈ t → read u = read v

variable {R : Nat → Ex} {s t u s' t' u' : Set Nat}

private theorem leaf (read : Nat → Ex) (h : x = y) : Same read {x} {y} := by
  rintro _ _ rfl rfl
  rw [h]

/-- A pointwise agreement on possible operands passes through an
instruction whose decoded result depends only on those operands. -/
private theorem image {op : AluOp} {A B : List (Set Nat)}
    (args : List.Forall₂ (Same R) A B)
    (respects : ∀ xs ys x y, op.gives xs x → op.gives ys y →
      xs.map R = ys.map R → R x = R y) : Same R (op.image A) (op.image B) := by
  rintro x y ⟨xs,hx,hg⟩ ⟨ys,hy,hg'⟩
  apply respects xs ys x y hg hg'
  clear hg hg'
  induction args generalizing xs ys with
  | nil => cases hx; cases hy; rfl
  | cons h _ ih =>
    cases hx with | cons a ax =>
      cases hy with | cons b bx =>
        refine congrArg₂ List.cons (h a b) ?_
        apply ih <;> assumption

private theorem Same.two (a : Same (f32.ex false) s s') (b : Same (f32.ex false) t t') (op : Float.Arith) :
    Same (f32.ex false) ((single op).image [s,t]) ((single op).image [s',t']) :=
  image (.cons a (.cons b .nil)) (fun _ _ _ _ h h' => decoded h h')

private theorem Same.three (a : Same (f32.ex false) s s') (b : Same (f32.ex false) t t')
    (c : Same (f32.ex false) u u') :
    Same (f32.ex false) ((pick 3).image [s,t,u]) ((pick 3).image [s',t',u']) :=
  image (.cons a (.cons b (.cons c .nil))) (fun _ _ _ _ h h' => decoded h h')

theorem peak {p : Bool} {a : Nat} {S S' : Nat → Nat}
    (h : Peak p a S x) (h' : Peak p a S' y)
    (hs : ∀ j < 128, S j = S' j) (hf : (f32.ex false x).fin = true) : x = y := by
  have input (j) (hj : j < 128) := leaf (f32.ex false) (hs j hj)
  have branch (k) (hk : k < 4) (j) (hj : j ≤ 15) :
      Same (f32.ex false) (arm AluOp.image p {a} (fun i => {S i}) k j)
        (arm AluOp.image p {a} (fun i => {S' i}) k j) := by
    induction j with
    | zero =>
      rw [arm,arm]
      split
      · exact (leaf _ (rfl : a = a)).three (input _ (by omega)) (input _ (by omega))
      · exact (input _ (by omega)).two (input _ (by omega)) _
    | succ j ih =>
      rw [arm,arm]
      exact (ih (by omega)).three (input _ (by omega)) (input _ (by omega))
  have r k hk := branch k hk 15 le_rfl
  have ex : f32.ex false x = f32.ex false y :=
    ((r 0 (by decide)).two (r 1 (by decide)) (.pick true false 2)).three
      (r 2 (by decide)) (r 3 (by decide)) h h'
  have small {S : Nat → Nat} {w} (hw : Peak p a S w) : w < 2^32 := by
    obtain ⟨_,-,hg⟩ := hw
    exact AluOp.gives_f32_lt hg
  exact Option.some.inj ((Float.f32_round_ex .rn (small h) hf).symm.trans
    (by rw [ex]; exact Float.f32_round_ex .rn (small h') (ex ▸ hf)))

private theorem Same.add {i : Nat} (hi : i < 2)
    (a : Same (fun z => f32.ex false (element z i)) s s')
    (b : Same (fun z => f32.ex false (element z i)) t t') :
    Same (fun z => f32.ex false (element z i))
      ((packed .add).image [s,t]) ((packed .add).image [s',t']) := by
  apply image (.cons a (.cons b .nil))
  intro xs ys x y hg hg' eq
  apply decoded (Float.packed_lane hg hi) (Float.packed_lane hg' hi)
  simpa only [element,List.map_map,Function.comp_def] using eq

theorem sum {p : Bool} {a b : Nat} {P P' : Nat → Nat}
    (h : RowSum p a b P x) (h' : RowSum p a b P' y)
    (hp : ∀ j < 128, P j = P' j) (hf : (f32.ex false x).fin = true) : x = y := by
  obtain ⟨z,hz,hx⟩ := h
  obtain ⟨z',hz',hy⟩ := h'
  have lane (i) (hi : i < 2) : f32.ex false (element z i) = f32.ex false (element z' i) := by
    let read := fun v => f32.ex false (element v i)
    let seed := Sum.initial AluOp.image {a} {b} {0}
    have start : Same read seed seed := by
      intro v v' hv hv'
      simp [seed,Sum.initial,AluOp.image,List.forall₂_cons_left_iff] at hv hv'
      obtain ⟨m,hm,hv⟩ := hv
      obtain ⟨n,hn,hv'⟩ := hv'
      dsimp only [read,element]
      rw [Flow.Origin.determined rfl hv,Flow.Origin.determined rfl hv',AluOp.apply,AluOp.apply,
        bits_cat hi (AluOp.gives_f32_lt hm) (by decide),bits_cat hi (AluOp.gives_f32_lt hn) (by decide)]
      split
      · exact decoded hm hn rfl
      rfl
    let pairs := fun (Q : Nat → Nat) k => ({cat 32 (Q (2*k+1)) (Q (2*k))} : Set Nat)
    have pair (k) (hk : k < 64) : Same read (pairs P k) (pairs P' k) :=
      leaf read (congrArg₂ (cat 32) (hp _ (by omega)) (hp _ (by omega)))
    have arm (k) (hk : k < 4) (j) (hj : j ≤ 15) :
        Same read (Sum.chain AluOp.image p seed (pairs P) k j)
          (Sum.chain AluOp.image p seed (pairs P') k j) := by
      induction j with
      | zero =>
        rw [Sum.chain,Sum.chain]
        split
        · exact Same.add hi start (pair _ (by omega))
        exact pair _ (by omega)
      | succ j ih =>
        rw [Sum.chain,Sum.chain]
        exact Same.add hi (ih (by omega)) (pair _ (by omega))
    have r k hk := arm k hk 15 le_rfl
    exact Same.add hi (Same.add hi (r 0 (by decide)) (r 1 (by decide)))
      (Same.add hi (r 2 (by decide)) (r 3 (by decide))) hz hz'
  exact finite hx hy (by simp only [List.map_cons,List.map_nil,lane 0 (by decide),lane 1 (by decide)]) hf

end Lachesis.FA4.Out.Exact

import Proofs.FourBitCache.Uniform

/-! # Two distinct positions have independent masks

Translation by a fixed tensor permutes the mask assignments. It translates
each row by the expansion of that same tensor. One differing position bit
and the constant mask suffice to prescribe two translations arbitrarily.
-/
namespace Dither
open MeasureTheory ProbabilityTheory
variable {n : ℕ}

abbrev Both := Bool → Bytes

private lemma xor_val (a b : Fin 256) : (a ^^^ b).val = a.val ^^^ b.val :=
  Fin.xor_val_of_two_pow (w := 8) a b

private lemma xor_cancel (a b : Fin 256) : a ^^^ b ^^^ b = a := by
  apply Fin.ext
  simp only [xor_val, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private def translate (v : Masks n) : Equiv.Perm (Masks n) :=
  Function.Involutive.toPerm (fun m i r j => m i r j ^^^ v i r j)
    (fun _ => funext fun _ => funext fun _ => funext fun _ => xor_cancel _ _)

private lemma expand_translate (v m : Masks n) (i : Fin n) (r : Bool) (j : Coord) :
    expand (translate v m) i r j = expand m i r j ^^^ expand v i r j := by
  let run := fun (l : List (Fin (Nat.clog 2 n))) (m : Masks n) (a : Fin 256) =>
    l.foldl (fun d b => if i.val.testBit b.val then d ^^^ m b.succ r j else d) a
  suffices ∀ l a b, run l (translate v m) (a ^^^ b) = run l m a ^^^ run l v b from
    this _ (m 0 r j) (v 0 r j)
  intro l
  induction l with
  | nil => intros; rfl
  | cons k l ih =>
    intro a b
    simp only [run, List.foldl_cons] at *
    split
    · rw [show a ^^^ b ^^^ translate v m k.succ r j =
          a ^^^ m k.succ r j ^^^ (b ^^^ v k.succ r j) by
        change a ^^^ b ^^^ (m k.succ r j ^^^ v k.succ r j) = _
        apply Fin.ext
        simp only [xor_val, ← Nat.xor_assoc]
        rw [Nat.xor_right_comm a.val b.val]]
      exact ih _ _
    · exact ih _ _

private def setMasks (a : Both) (f : Fin (Nat.clog 2 n) → Both) : Masks n :=
  Fin.cases a f

private lemma expand_sparse (a : Both) (f : Fin (Nat.clog 2 n) → Both)
    (i : Fin n) (r : Bool) (j : Coord) :
    expand (setMasks a f) i r j =
      (List.finRange (Nat.clog 2 n)).foldl
        (fun d b => if i.val.testBit b.val then d ^^^ f b r j else d) (a r j) := by
  simp [expand, setMasks]

private lemma zero_byte (x : Fin 256) : x ^^^ 0 = x := by
  apply Fin.ext; simp

private lemma constant_shift (a : Both) (i : Fin n) :
    expand (setMasks a (fun _ _ _ => 0)) i = a := by
  funext r j
  rw [expand_sparse]
  simp [zero_byte]

private lemma single_shift (a b : Both) (k : Fin (Nat.clog 2 n)) (i : Fin n) (r : Bool) (j : Coord) :
    expand (setMasks a (fun l => if l = k then b else fun _ _ => 0)) i r j =
      if i.val.testBit k.val then a r j ^^^ b r j else a r j := by
  rw [expand_sparse]
  let run := fun (l : List (Fin (Nat.clog 2 n))) (x : Fin 256) =>
    l.foldl (fun d l => if i.val.testBit l.val then
      d ^^^ (if l = k then b else fun _ _ => 0) r j else d) x
  have h (l) (hl : l.Nodup) (x) :
      run l x = if k ∈ l ∧ i.val.testBit k.val then x ^^^ b r j else x := by
    induction l generalizing x with
    | nil => simp [run]
    | cons c cs ih =>
      obtain ⟨hc, ht⟩ := List.nodup_cons.mp hl
      simp only [run, List.foldl_cons, List.mem_cons] at *
      rw [ih ht]
      by_cases hck : c = k
      · subst c; simp [hc]
      · simp [hck, Ne.symm hck, zero_byte]
  simpa using h _ (List.nodup_finRange _) (a r j)

private lemma prescribed {i j : Fin n} (hij : i ≠ j) (a b : Both) :
    ∃ v : Masks n, expand v i = a ∧ expand v j = b := by
  have : ∃ k : Fin (Nat.clog 2 n), i.val.testBit k.val ≠ j.val.testBit k.val := by
    by_contra! h
    apply hij
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < Nat.clog 2 n
    · exact h ⟨k, hk⟩
    · have hu : n ≤ 2 ^ k := (Nat.le_pow_clog (by decide : 1 < 2) n).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow (i.isLt.trans_le hu), Nat.testBit_lt_two_pow (j.isLt.trans_le hu)]
  obtain ⟨k,hk⟩ := this
  let z : Both := fun r t => a r t ^^^ b r t
  refine ⟨setMasks (if i.val.testBit k.val then b else a) (fun l => if l = k then z else fun _ _ => 0), ?_⟩
  constructor <;> funext r t <;> rw [single_shift] <;>
    cases hi : i.val.testBit k.val <;> cases hj : j.val.testBit k.val <;>
    simp [hi, hj, z] at hk ⊢
  all_goals apply Fin.ext; simp only [xor_val]; grind [Nat.xor_assoc, Nat.xor_comm]

private lemma shift_iff (m v : Masks n) (i : Fin n) (x y : Both)
    (h : expand v i = fun r j => x r j ^^^ y r j) :
    expand (translate v m) i = y ↔ expand m i = x := by
  constructor
  · intro hy
    funext r j
    have hh := congrFun (congrFun hy r) j
    rw [expand_translate, h] at hh
    have e := congrArg (fun d => d ^^^ (x r j ^^^ y r j)) hh
    dsimp at e
    rw [xor_cancel] at e
    rw [e]
    apply Fin.ext; simp only [xor_val, ← Nat.xor_assoc]
    rw [Nat.xor_right_comm, Nat.xor_self, Nat.zero_xor]
  · intro hx
    funext r j
    rw [expand_translate, h, hx]
    apply Fin.ext; simp only [xor_val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem mask_uniform (i : Fin n) :
    MeasurePreserving (fun m => expand m i) (uniform (Masks n)) (uniform Both) := by
  apply uniform_of_symmetry
  intro x y
  let v : Masks n := setMasks (fun r j => x r j ^^^ y r j) (fun _ _ _ => 0)
  exact ⟨translate v, fun m => shift_iff m v i x y (constant_shift _ _)⟩

theorem mask_pair {i j : Fin n} (hij : i ≠ j) :
    IndepFun (fun m => expand m i) (fun m => expand m j) (uniform (Masks n)) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable, (mask_uniform i).map_eq,
    (mask_uniform j).map_eq, ← uniform_prod]
  refine (uniform_of_symmetry _ ?_).map_eq
  intro x y
  obtain ⟨v,hi,hj⟩ := prescribed hij (fun r t => x.1 r t ^^^ y.1 r t) (fun r t => x.2 r t ^^^ y.2 r t)
  refine ⟨translate v, fun m => ?_⟩
  simp only [Prod.ext_iff, shift_iff m v i _ _ hi, shift_iff m v j _ _ hj]

end Dither

import Kernels.TopkMask.Spec
import Kernels.TopkMask.RangeBase
import Proofs.Kit.Realizable.Values

namespace Lachesis.TopkMask
open Front

variable {S : Launches} {κ : Fin S.launches.length} {ds : List KDecoded} {state : Nat}

/-! # Host initialization of the input words -/

private theorem pack (d n : Nat) (g : Nat → Nat) :
    ((List.range n).map fun i => g i * d ^ i).sum =
      ((List.range n).map g).foldr (fun w v => w + d * v) 0 := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have scale (l : List Nat) :
        (l.map fun i => g (i + 1) * d ^ (i + 1)).sum =
          d * (l.map fun i => g (i + 1) * d ^ i).sum := by
      induction l with
      | nil => simp
      | cons i l hi =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hi, Nat.mul_add,
          Nat.pow_succ', Nat.mul_left_comm (g (i + 1)) d]
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.map_map, Function.comp_def,
      Nat.pow_zero, Nat.mul_one]
    rw [← ih (fun i => g (i + 1))]
    exact congrArg (g 0 + ·) (scale _)

/-- The host packs four bytes in the order of the execution's value parts. -/
private theorem byte_of_sum (f : Nat → Option (Fin 256)) (hw : ∀ i < 4, (f i).isSome)
    {b : Nat} (hb : b < 4) :
    (f b).map Fin.val = some (bits (((List.range 4).map fun i =>
      ((f i).map Fin.val).getD 0 * 256 ^ i).sum) (8 * b) 8) := by
  let g := fun i => ((f i).map Fin.val).getD 0
  let ws := (List.range 4).map g
  have h : ∀ w ∈ ws, w < 2 ^ 8 := by
    intro w h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hw _ (List.mem_range.mp hi))
    unfold g; rw [ha]; exact a.isLt
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hw b hb)
  have hv : ws[b]? = some a.val := by simp [ws, g, hb, ha]
  have hx := congrArg (fun n => bits n (8 * b) 8) (pack 256 4 g)
  exact (congrArg (Option.map Fin.val) ha).trans
    (congrArg some (hx.trans (Realizable.slice _ _ h _ _ hv)).symm)

private theorem word_alloc {l : KLaunch} {A : Alloc} {o : Nat}
    (h : l.allocs.find? (fun B =>
      B.base ≤ A.base + o ∧ A.base + o + 4 ≤ B.base + B.size) = some A) :
    l.word (A.base + o) = ((List.range 4).map fun i =>
      ((A.init (o + i)).map Fin.val).getD 0 * 256 ^ i).sum := by
  unfold KLaunch.word
  rw [h, Option.map_some, Option.getD_some, Nat.add_sub_cancel_left]

private theorem word_byte {l : KLaunch} {d : KDecoded} (ha : l.Admits d)
    {i p n o : Nat} {A : Alloc} (hA : l.allocs[i]? = some A) (hp : A.base = p)
    (hn : A.size = n) (hw : l.Written p n) (hb : o + 4 ≤ n) (b : Nat) (h : b < 4) :
    (A.init (o + b)).map Fin.val = some (bits (l.word (p + o)) (8 * b) 8) := by
  subst p n
  obtain ⟨B, hB, hlo, hhi, hs⟩ := hw
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hB
  have he : j = i := by
    by_contra ne
    rcases ha.apart j i B A hj hA ne with _ | _ <;> omega
  rw [he, hA] at hj; cases hj
  rw [Nat.sub_self] at hs
  have f : l.allocs.find? (fun B => B.base ≤ A.base + o ∧ A.base + o + 4 ≤ B.base + B.size) = some A := by
    obtain ⟨B, hB⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (xs := l.allocs) (p := fun B =>
        B.base ≤ A.base + o ∧ A.base + o + 4 ≤ B.base + B.size)).mpr
        ⟨A, List.mem_of_getElem? hA, by simp; omega⟩)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hB)
    have e := List.find?_some hB
    simp only [decide_eq_true_eq] at e
    obtain rfl : j = i := by
      by_contra ne
      rcases ha.apart j i B A hj hA ne with _ | _ <;> omega
    exact hB.trans (hj.symm.trans hA)
  rw [word_alloc f]
  exact byte_of_sum (fun i => A.init (o + i)) (fun i hi => by
    simpa using hs (o+i) (by omega)) h

theorem Call.init_word (hc : Call state κ.val S.launches[κ]) (ha : S.Admits ds) {i p n o : Nat}
    (hs : S.launches[κ].ℓ.allocs[i]?.map (fun a => (a.base, a.size)) = some (p, n)) (hw : S.launches[κ].ℓ.Written p n)
    (hb : o + 4 ≤ n) {b : Nat} (h : b < 4) :
    S.prog.init (none, .heap (memory κ.val i) (o + b)) =
      .num (bits (S.launches[κ].ℓ.word (p + o)) (8 * b) 8) := by
  obtain ⟨A, hA, e⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨hp, hn⟩ := Prod.mk.inj e
  obtain ⟨_, hl, _, hm, _⟩ := ha.2.1 _ (List.getElem_mem κ.isLt)
  have q := word_byte hl hA hp hn hw hb b h
  have mem : S.launches[κ.val].memory = memory κ.val := hc.ordinary.2
  rw [hm i _ hA, mem] at q
  obtain ⟨v, hv, hv'⟩ := Option.map_eq_some_iff.mp q
  simp only [Launches.prog, hv, hv']
  rfl

theorem Call.init_k (hc : Call state κ.val S.launches[κ]) (ha : S.Admits ds)
    {r b : Nat} (hr : r < rows S.launches[κ].ℓ) (hb : b < 4) :
    S.prog.init (none, .heap (memory κ.val 1) (4 * r + b)) = .num (bits (k S.launches[κ].ℓ r) (8 * b) 8) :=
  hc.init_word ha (o := 4 * r) hc.slots.2.1 hc.gathered (by omega) hb

theorem Call.init_logit (hc : Call state κ.val S.launches[κ]) (ha : S.Admits ds)
    {r x b : Nat} (hr : r < rows S.launches[κ].ℓ) (hx : x < vocab S.launches[κ].ℓ) (hb : b < 4) :
    S.prog.init (none, .heap (memory κ.val 2) (offset S.launches[κ].ℓ r x + b)) =
      .num (bits (logit S.launches[κ].ℓ r x) (8 * b) 8) :=
  hc.init_word ha (o := offset S.launches[κ].ℓ r x) hc.slots.2.2.1 hc.logits (hc.word_bounds hr hx).2.2 hb

theorem Contract.init_state (hc : Contract S ds) {b : Nat} (hb : b < 2 ^ 20) :
    S.prog.init (none, .heap 0 b) = .num 0 := by
  simp [Launches.prog, hc.1 b hb]

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Call.init_logit

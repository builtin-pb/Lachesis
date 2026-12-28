import Kernels.GemmListener.Words

/-! # Where on the lists each barrier is set up, reached and waited at -/

namespace Lachesis.GemmListener
open Front

/-- The lines at which a block's barriers are set up, each with its warp: the `n`-th is the barrier at `8 n`. Nobody uses those from 128 to 207. -/
def setAt : List (Nat × Nat) :=
  [(0, 74), (0, 78), (0, 82), (0, 86), (0, 90), (0, 94), (0, 98), (0, 102), (0, 76), (0, 80), (0, 84), (0, 88), (0, 92), (0, 96), (0, 100), (0, 104),
   (1, 128), (1, 133), (1, 137), (1, 141), (1, 131), (1, 135), (1, 139), (1, 143), (3, 159), (3, 161), (4, 178), (4, 183), (4, 181), (4, 185),
   (5, 202), (5, 207), (5, 211), (5, 215), (5, 205), (5, 209), (5, 213), (5, 217), (3, 234), (3, 238), (3, 236), (3, 240), (0, 249)]

/-- The meetings of the storing warps in one square, in order. -/
def laps (k : KLaunch) : List Nat := (if field k 1304 1 = 1 then [1369] else []) ++ [1513, 1523, 1623, 1634, 1734, 1745, 1851, 1864]
theorem mem_laps {k : KLaunch} {i : Nat} : i ∈ laps k ↔ field k 1304 1 = 1 ∧ i = 1369 ∨ i ∈ [1513, 1523, 1623, 1634, 1734, 1745, 1851, 1864] := by
  unfold laps; rw [List.mem_append]; exact or_congr_left (by split <;> simp_all)

/-- The number of a step among all of the thread's. -/
def Entry.g (k : KLaunch) (x : Entry) : Nat := (x.v - 1) * steps k + (x.j - 1)

/-- An entry in a square before the end; and in a step. -/
def Entry.InSq (x : Entry) (V : Nat) : Prop := 0 < x.v ∧ x.v ≤ V
def Entry.InStep (k : KLaunch) (x : Entry) (V : Nat) : Prop := x.InSq V ∧ 0 < x.j ∧ x.j ≤ steps k

section
variable (k : KLaunch) (c w l W V : Nat)

/-- Where on a thread's list an entry stands that has to do with a barrier. -/
def Stand (x : Entry) : Prop :=
  let r := rk k c; let S := steps k
  match x.act with
  | .init o _ => x.v = 0 ∧ x.j = 0 ∧ (x.lead = true ∨ l = W) ∧ o % 8 = 0 ∧ setAt[o / 8]? = some (w, x.i)
  | .arrive r' o tx _ _ =>
    w = 2 ∧ l = W ∧ r' = r ∧ tx = 24576 ∧ x.InStep k V ∧ o = fullAt (x.g k % 8) ∧ x.i = (if x.j ≤ 8 then 446 else 503) ∨
    w = 2 ∧ r = 0 ∧ r' = 0 ∧ tx = 0 ∧ x.InSq V ∧ x.j = 0 ∧ x.i = 412 ∧ o = goAt ((x.v - 1) % 2) ∨
    w = 1 ∧ r = 0 ∧ r' = 0 ∧ tx = 0 ∧ x.InSq V ∧ x.j = 0 ∧ x.i = 735 ∧ o = askedAt ((x.v - 1) % 2) ∨
    w = 1 ∧ r = 0 ∧ l < 4 ∧ r' = l ∧ tx = 16 ∧ x.InSq V ∧ x.j = 0 ∧ x.i = 746 ∧ o = ansAt ((x.v - 1) % 2) ∨
    r' = 0 ∧ tx = 0 ∧ x.InSq V ∧ o = backAt ((x.v - 1) % 2) ∧ (w = 2 ∧ x.j = S + 1 ∧ x.i = 563 ∨ w = 1 ∧ r = 0 ∧ x.j = 0 ∧ x.i = 787 ∨ w = 0 ∧ x.j = 0 ∧ x.i = 872 ∨ 4 ≤ w ∧ x.j = 0 ∧ x.i = 1160 ∨ w = 3 ∧ l = W ∧ r % 2 = 1 ∧ x.j = S + 1 ∧ x.i = 1949) ∨
    4 ≤ w ∧ r' = lead r ∧ tx = 0 ∧ x.InSq V ∧ x.j = 0 ∧ x.i = 1762 ∧ o = temptyAt ((x.v - 1) % 4) ∨
    w = 0 ∧ r' = mate r ∧ tx = 0 ∧ x.v = V + 1 ∧ x.j = 0 ∧ x.i = (if r % 2 = 0 then 1086 else 1073) ∧ o = doneAt ∨
    w = 3 ∧ l = W ∧ r % 2 = 1 ∧ tx = 0 ∧ x.InStep k V ∧ (r' = lead r ∧ x.i = 1907 ∧ o = fullAt (x.g k % 8) ∨ (r' = 1 ∧ x.i = 1912 ∨ r' = 3 ∧ x.i = 1917) ∧ o = emptyAt (x.g k % 8))
  | .load ds o o' _ _ _ _ => 352 ≤ o ∧ w = 2 ∧ x.lead = true ∧ x.InStep k V ∧ o' = fullAt (x.g k % 8) ∧
      (x.i = (if x.j ≤ 8 then 471 else 529) ∧ ds = [r % 2, r % 2 + 2] ∨ x.i = (if x.j ≤ 8 then 477 else 535) ∧ ds = [r])
  | .put o _ _ _ => 352 ≤ o
  | .query o _ _ => 0 < x.v ∧ o % 8 = 0 ∧ o < 344
  | .clu arr => x.v = 0 ∧ x.j = 0 ∧ x.i = (if arr then 252 else 362)
  | .ask s => w = 1 ∧ r = 0 ∧ x.lead = true ∧ x.InSq V ∧ x.j = 0 ∧ x.i = 757 ∧ s = (x.v - 1) % 2
  | .commit o ds => w = 0 ∧ r % 2 = 0 ∧ x.lead = true ∧
      (x.InStep k V ∧ x.i = 1005 ∧ o = emptyAt (x.g k % 8) ∧ ds = [0, 1, 2, 3] ∨ x.InSq V ∧ x.j = S + 1 ∧ x.i = 1021 ∧ o = tfullAt ((x.v - 1) % 4) ∧ ds = [r, r + 1])
  | .barArr id n => id = 6 ∧ n = 160 ∧ w = 0 ∧ x.v = 0 ∧ x.j = 0 ∧ x.i = 822
  | .barSync id n => 4 ≤ w ∧ x.j = 0 ∧ (id = 6 ∧ n = 160 ∧ x.v = 0 ∧ x.i = 1094 ∨
      id = 1 ∧ n = 128 ∧ x.InSq V ∧ (field k 1304 1 = 1 ∧ x.i = 1369 ∨ x.i ∈ [1513, 1523, 1623, 1634, 1734, 1745, 1851, 1864]))
  | .wait o q _ _ =>
    w = 0 ∧ r % 2 = 0 ∧ x.InStep k V ∧ (x.i = 901 ∨ x.i = 903) ∧ o = fullAt (x.g k % 8) ∧ q = odd (x.g k / 8 + 1) ∨
    w = 2 ∧ x.InStep k V ∧ x.i = (if x.j ≤ 8 then 442 else 499) ∧ o = emptyAt (x.g k % 8) ∧ q = odd (x.g k / 8) ∨
    w = 2 ∧ x.v = V + 1 ∧ x.j = 0 ∧ (∃ i < 8, x.i = 649 + 9 * i ∧ o = emptyAt ((V * S + i) % 8) ∧ q = odd ((V * S + i) / 8)) ∨
    4 ≤ w ∧ x.InSq V ∧ x.j = 0 ∧ x.i = 1423 ∧ o = tfullAt ((x.v - 1) % 4) ∧ q = odd ((x.v - 1) / 4 + 1) ∨
    w = 0 ∧ r % 2 = 0 ∧ x.InSq V ∧ x.j = 0 ∧ x.i = 890 ∧ o = temptyAt ((x.v - 1) % 4) ∧ q = odd ((x.v - 1) / 4) ∨
    w = 0 ∧ r % 2 = 0 ∧ x.v = V + 1 ∧ x.j = 0 ∧ (∃ i < 4, x.i = 1041 + 9 * i ∧ o = temptyAt ((V + i) % 4) ∧ q = odd ((V + i) / 4)) ∨
    x.InSq V ∧ (w = 2 ∨ w = 1 ∧ r = 0 ∨ w = 0 ∨ 4 ≤ w ∨ w = 3 ∧ l = W ∧ r % 2 = 1) ∧ o = ansAt ((x.v - 1) % 2) ∧ q = odd ((x.v - 1) / 2 + 1) ∨
    w = 1 ∧ r = 0 ∧ x.InSq V ∧ x.j = 0 ∧ x.i = 740 ∧ o = backAt ((x.v - 1) % 2) ∧ q = odd ((x.v - 1) / 2) ∨
    w = 1 ∧ r = 0 ∧ x.v = V + 1 ∧ x.j = 0 ∧ x.i = 802 ∧ o = backAt (V % 2) ∧ q = odd (V / 2) ∨
    w = 1 ∧ r = 0 ∧ x.v = V + 1 ∧ x.j = 0 ∧ x.i = 811 ∧ o = backAt ((V + 1) % 2) ∧ q = odd ((V + 1) / 2) ∨
    w = 1 ∧ r = 0 ∧ x.InSq V ∧ x.j = 0 ∧ x.i = 731 ∧ o = goAt ((x.v - 1) % 2) ∧ q = odd ((x.v - 1) / 2 + 1) ∨
    w = 2 ∧ r = 0 ∧ x.InSq V ∧ x.j = 0 ∧ x.i = 410 ∧ o = askedAt ((x.v - 1) % 2) ∧ q = odd ((x.v - 1) / 2) ∨
    w = 0 ∧ x.v = V + 1 ∧ x.j = 0 ∧ x.i = 1078 ∧ o = doneAt ∧ q = odd 1 ∨
    w = 3 ∧ l = W ∧ r % 2 = 1 ∧ x.InStep k V ∧ x.i = 1904 ∧ o = fullAt (x.g k % 8) ∧ q = odd (x.g k / 8 + 1)
  | _ => True

variable {k c w l W V} {a : Nat → Nat}

theorem forall_loop {P : Entry → Prop} {st : Nat → List Entry} {n : Nat} (h : ∀ j < n, ∀ x ∈ st j, P x) : ∀ x ∈ loop st n 0, P x := fun x hx => by
  obtain ⟨j, -, hj, hx⟩ := mem_loop.1 hx; exact h j (by omega) x hx

theorem stand_inits : ∀ p ∈ inits0 k c, p.2.1 % 8 = 0 ∧ setAt[p.2.1 / 8]? = some (0, p.1) := by
  intro p hp
  obtain ⟨s, -, hs, h⟩ := mem_loop.1 hp
  simp only [Nat.zero_add, List.mem_cons, List.not_mem_nil, or_false] at hs h
  interval_cases s <;> rcases h with rfl | rfl <;> simp [fullAt, emptyAt, setAt]

theorem stand_setUp {i m : Nat} {xs : List (Nat × Nat × Nat)} (h : ∀ p ∈ xs, p.2.1 % 8 = 0 ∧ setAt[p.2.1 / 8]? = some (w, p.1)) : ∀ x ∈ setUp i m xs, Stand k c w l W V x := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · trivial
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact ⟨rfl, rfl, .inl rfl, h p hp⟩

theorem stand_opening : ∀ x ∈ opening k c w l W, Stand k c w l W V x := by
  unfold opening
  simp only [List.forall_mem_append]
  and_intros
  all_goals first
    | (simp [op, initFence, Stand]; done)
    | (split
       · rename_i h
         first
           | (obtain ⟨rfl, h⟩ := h; simp [op, Stand, h, doneAt, setAt]; done)
           | (subst h; exact stand_setUp stand_inits)
           | (subst h; exact stand_setUp (by decide))
       · simp)

theorem stand_before : ∀ x ∈ before w, Stand k c w l W V x := by
  unfold before
  split
  · rename_i h; subst h; simp [op, Stand]
  · split
    · rename_i h; simp [op, Stand, h]
    · simp

theorem stand_reading {v j m : Nat} {i : Fin 5 → Nat} (hv : v < V) (h : w = 2 ∧ j = steps k + 1 ∧ i 4 = 563 ∨ w = 1 ∧ rk k c = 0 ∧ j = 0 ∧ i 4 = 787 ∨ w = 0 ∧ j = 0 ∧ i 4 = 872 ∨ 4 ≤ w ∧ j = 0 ∧ i 4 = 1160 ∨ w = 3 ∧ l = W ∧ rk k c % 2 = 1 ∧ j = steps k + 1 ∧ i 4 = 1949) :
    ∀ x ∈ reading v j m i, Stand k c w l W V x := by
  unfold reading
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Stand, Entry.InSq, Nat.add_sub_cancel, true_and]
  have e2 : v + 1 ≤ V := hv
  have e3 : w = 2 ∨ w = 1 ∧ rk k c = 0 ∨ w = 0 ∨ 4 ≤ w ∨ w = 3 ∧ l = W ∧ rk k c % 2 = 1 := by omega
  exact ⟨by simp [e2, e3], by simp only [Nat.zero_lt_succ, true_and, Nat.succ_le_of_lt hv, h, or_true, true_or, true_and]⟩

theorem stand_loading {v : Nat} (hv : v < V) (hw : w = 2) : ∀ x ∈ loading k c w l W a v, Stand k c w l W V x := by
  unfold loading
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨⟨?_, by simp [Stand, emptyAt]; omega⟩, ?_⟩, by simp [Stand]⟩, stand_reading hv (.inl ⟨hw, rfl, rfl⟩)⟩
  · split
    · rename_i h; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Stand, Entry.InSq, Nat.add_sub_cancel]
      constructor <;> simp [h, hw] <;> omega
    · simp
  · refine forall_loop fun j hj => ?_
    unfold load1
    simp only [List.forall_mem_append]
    have e0 : 0 < j + 1 := Nat.succ_pos _
    have e1 : j + 1 ≤ steps k := hj
    have e2 : v + 1 ≤ V := hv
    have e3 : 0 < v + 1 := Nat.succ_pos _
    by_cases h8 : j < 8 <;> have h9 : (j + 1 ≤ 8) = (j < 8) := rfl <;> by_cases hl : l = W <;> and_intros <;>
      simp [Stand, Entry.InSq, Entry.InStep, Entry.g, hw, hl, h8, h9, e0, e1, e2, rowsAt, colsAt, fullAt, emptyAt] <;> omega

theorem stand_listening {v : Nat} (hv : v < V) (hw : w = 3 ∧ rk k c % 2 = 1 ∧ l = W) : ∀ x ∈ listening k c w v, Stand k c w l W V x := by
  unfold listening
  simp only [List.forall_mem_append]
  refine ⟨forall_loop fun j hj => ?_, stand_reading hv (.inr (.inr (.inr (.inr ⟨hw.1, hw.2.2, hw.2.1, rfl, rfl⟩))))⟩
  have e1 : j + 1 ≤ steps k := hj
  have e2 : v + 1 ≤ V := hv
  simp [hear1, Stand, Entry.InSq, Entry.InStep, Entry.g, hw, e1, e2]

theorem stand_asking {v : Nat} (hv : v < V) (hw : w = 1 ∧ rk k c = 0) : ∀ x ∈ asking w l v, Stand k c w l W V x := by
  unfold asking
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, stand_reading hv (.inr (.inl ⟨hw.1, hw.2, rfl, rfl⟩))⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Stand, Entry.InSq, Nat.add_sub_cancel]
    refine ⟨?_, ?_, ?_⟩ <;> simp [hw] <;> omega
  · split
    · rename_i h
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Stand, Entry.InSq, Nat.add_sub_cancel]
      simp [hw, h]; omega
    · simp
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Stand, Entry.InSq, Nat.add_sub_cancel]
    simp [hw]; omega

theorem stand_multiplying {v : Nat} (hv : v < V) (hw : w = 0) : ∀ x ∈ multiplying k c w v, Stand k c w l W V x := by
  unfold multiplying
  dsimp only
  split
  · rename_i h
    simp only [List.forall_mem_append]
    refine ⟨⟨⟨stand_reading hv (.inr (.inr (.inl ⟨hw, rfl, rfl⟩))), ?_⟩, ?_⟩, ?_⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, Stand, Entry.InSq, Nat.add_sub_cancel]
      refine ⟨by unfold fullAt; omega, by simp [hw, h]; omega⟩
    · refine forall_loop fun j hj => ?_
      unfold mul1
      have e1 : j + 1 ≤ steps k := hj
      have e2 : v + 1 ≤ V := hv
      simp only [List.forall_mem_append]
      refine ⟨⟨?_, by split <;> simp [Stand, fullAt]; omega⟩, ?_⟩ <;> simp [Stand, Entry.InSq, Entry.InStep, Entry.g, hw, h, e1, e2]
    · have e2 : v + 1 ≤ V := hv
      simp [Stand, Entry.InSq, Entry.InStep, hw, h, e2]
  · exact stand_reading hv (.inr (.inr (.inl ⟨hw, rfl, rfl⟩)))

theorem stand_storing {v : Nat} (hv : v < V) (hw : 4 ≤ w) : ∀ x ∈ storing k c w l a v, Stand k c w l W V x := by
  have bar {i m : Nat} (h : field k 1304 1 = 1 ∧ i = 1369 ∨ i ∈ [1513, 1523, 1623, 1634, 1734, 1745, 1851, 1864]) : Stand k c w l W V ⟨v + 1, 0, i, m, .barSync 1 128, false⟩ :=
    ⟨hw, rfl, .inr ⟨rfl, rfl, ⟨Nat.succ_pos _, hv⟩, h⟩⟩
  have sc {q m i : Nat} : ∀ x ∈ scales k v q m i, Stand k c w l W V x := by
    unfold scales; split
    · intro x hx; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; trivial
    · simp
  have cp {q m i i' : Nat} (h : i' ∈ [1513, 1523, 1623, 1634, 1734, 1745, 1851, 1864]) : ∀ x ∈ copied k c w a v q m i i', Stand k c w l W V x := by
    unfold copied; simp only [List.forall_mem_append]
    refine ⟨?_, ?_⟩
    · split <;> simp [Stand]
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact bar (.inr h)
  have sd {q m i i' i'' : Nat} (h : i'' ∈ [1513, 1523, 1623, 1634, 1734, 1745, 1851, 1864]) : ∀ x ∈ scaled k c w l a v q m i i' i'', Stand k c w l W V x := by
    unfold scaled; simp only [List.forall_mem_append]
    refine ⟨⟨⟨⟨?_, by simp [Stand]⟩, ?_⟩, ?_⟩, ?_⟩
    · split
      · simp [Stand, Entry.InSq, hw]; omega
      · simp
    · split
      · simp [Stand, Entry.InSq, hw]; omega
      · simp
    · intro x hx; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; simp only [Stand, bufAt]; omega
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨trivial, bar (.inr h)⟩
  unfold storing; dsimp only
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨stand_reading hv (.inr (.inr (.inr (.inl ⟨hw, rfl, rfl⟩)))), ?_⟩, ?_⟩, by simp [Stand, tfullAt]; omega⟩, sc⟩, sd (by decide)⟩, cp (by decide)⟩, sc⟩, sd (by decide)⟩, cp (by decide)⟩, sc⟩, sd (by decide)⟩, cp (by decide)⟩, sc⟩, sd (by decide)⟩, cp (by decide)⟩
  · unfold scaleRow; split
    · split <;> simp [Stand]
    · simp [Stand]
  · unfold scaleCol; split
    · rename_i h
      simp only [List.forall_mem_append]
      refine ⟨by split <;> simp [Stand], ?_⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact bar (.inl ⟨h, rfl⟩)
    · simp [Stand]

theorem stand_closing : ∀ x ∈ closing k c w V, Stand k c w l W V x := by
  unfold closing; dsimp only
  split
  · rename_i h; intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact .inr (.inr (.inl ⟨h, rfl, rfl, i, List.mem_range.1 hi, rfl, rfl, rfl⟩))
  split
  · rename_i h; simp [Stand, h]
  split
  · rename_i h
    simp only [List.forall_mem_append]
    refine ⟨⟨⟨⟨by simp [Stand], ?_⟩, by simp [Stand, h]⟩, ?_⟩, by simp [Stand]⟩
    · split
      · rename_i hr; intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h, hr, rfl, rfl, i, List.mem_range.1 hi, rfl, rfl, rfl⟩)))))
      · rename_i hr; simp [Stand, h, hr]
    · split
      · rename_i hr; simp [Stand, h, hr]
      · simp
  · simp

/-- **Every entry of a list that has to do with a barrier stands in its place.** -/
theorem stand : ∀ x ∈ acts k c w l W a V, Stand k c w l W V x := by
  unfold acts
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨stand_opening, stand_before⟩, fun x hx => ?_⟩, stand_closing⟩
  obtain ⟨v, -, hv, hx⟩ := mem_loop.1 hx
  rw [Nat.zero_add] at hv
  unfold visit at hx
  split at hx
  · exact stand_loading hv ‹_› x hx
  split at hx
  · exact stand_listening hv ‹_› x hx
  split at hx
  · exact stand_asking hv ‹_› x hx
  split at hx
  · exact stand_multiplying hv ‹_› x hx
  split at hx
  · exact stand_storing hv ‹_› x hx
  · cases hx
end
end Lachesis.GemmListener

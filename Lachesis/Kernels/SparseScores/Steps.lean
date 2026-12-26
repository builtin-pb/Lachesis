import Kernels.SparseScores.Asc

/-! # What each step has a thread do, and where in it -/

namespace Lachesis.SparseScores.Pf
open Front

section
variable (k : KLaunch) (c w l : Nat) (e : Prop)

/-- What an entry of a task's head, of a split, of a tail is, warp by warp; but for the meetings, whose lines do not matter. -/
def H12 (i : Nat) (y : Entry) : Prop := y.ph = 1 ∧ match y.act with
  | .elect _ => True
  | .wbar _ => y.n = 128 * hd k c i + 2
  | .wait o q => e ∧ y.n = 128 * hd k c i + 1 ∧ o = qE (i % 3) ∧ q = odd (i / 3)
  | .load n o o' => e ∧ ((y.n = 128 * hd k c i + 4 ∧ n = 512 ∧ o = sfqAt (i % 3) ∧ o' = sfqF (i % 3)) ∨ (y.n = 128 * hd k c i + 6 ∧ n = 16384 ∧ o = qAt (i % 3) ∧ o' = qF (i % 3)) ∨ (y.n = 128 * hd k c i + 7 ∧ n = 256 ∧ o = wtAt (i % 3) ∧ o' = qF (i % 3)))
  | .arrive o n tx => e ∧ n = 1 ∧ ((y.n = 128 * hd k c i + 5 ∧ o = sfqF (i % 3) ∧ tx = 512) ∨ (y.n = 128 * hd k c i + 8 ∧ o = qF (i % 3) ∧ tx = 16640))
  | _ => False
def S12 (i j : Nat) (y : Entry) : Prop := y.ph = 1 ∧ match y.act with
  | .elect _ => True
  | .wbar _ => y.n = 128 * sj i j + 8
  | .wait o q => e ∧ q = odd (j / 3) ∧ ((y.n = 128 * sj i j + 1 ∧ o = kvE (j % 3)) ∨ (y.n = 128 * sj i j + 2 ∧ o = kvF (j % 3)))
  | .fence f => e ∧ y.n = 128 * sj i j + 3 ∧ f = .proxy (.sp .shared)
  | .load n o o' => e ∧ n = 512 ∧ o' = sfkF (j % 3) ∧ ∃ a < 3, y.n = 128 * sj i j + 4 + a ∧ o = sfkAt (j % 3) + 512 * a
  | .arrive o n tx => e ∧ n = 1 ∧ y.n = 128 * sj i j + 7 ∧ o = sfkF (j % 3) ∧ tx = 1536
  | _ => False
def S13 (i j : Nat) (y : Entry) : Prop := y.ph = 1 ∧ match y.act with
  | .elect _ => True
  | .wbar _ => y.n = 128 * sj i j + 8
  | .wait o q => e ∧ q = odd (j / 3) ∧ ((y.n = 128 * sj i j + 1 ∧ o = kvE (j % 3)) ∨ (y.n = 128 * sj i j + 2 ∧ o = kvF (j % 3)))
  | .load n o o' => e ∧ n = 16384 ∧ o' = kvF (j % 3) ∧ ∃ a < 3, y.n = 128 * sj i j + 4 + a ∧ o = kvAt (j % 3) + 16384 * a
  | .arrive o n tx => e ∧ n = 1 ∧ y.n = 128 * sj i j + 7 ∧ o = kvF (j % 3) ∧ tx = 49152
  | _ => False
def H14 (i : Nat) (y : Entry) : Prop := y.ph = 1 ∧ match y.act with
  | .elect _ => True
  | .wbar _ => y.n = 128 * hd k c i + 5 ∨ y.n = 128 * hd k c i + 20
  | .wait o q => y.n = 128 * hd k c i ∧ o = sfqF (i % 3) ∧ q = odd (i / 3 + 1)
  | .ld o => ∃ b < 4, y.n = 128 * hd k c i + 1 + b ∧ o = fun q => sfqAt (i % 3) + 128 * b + 4 * q
  | .stv o => y.n = 128 * hd k c i + 6 ∧ o = fun q => sfqAt (i % 3) + 16 * q
  | .fence f => y.n = 128 * hd k c i + 19 ∧ f = .proxy (.sp .shared)
  | .arrive o n tx => e ∧ n = 1 ∧ y.n = 128 * hd k c i + 22 ∧ o = qF (i % 3) ∧ tx = 0
  | _ => False
def S14 (i j : Nat) (y : Entry) : Prop := y.ph = 1 ∧ match y.act with
  | .elect _ => True
  | .wbar _ => (∃ a < 3, y.n = 128 * sj i j + 6 * a + 5) ∨ y.n = 128 * sj i j + 20
  | .wait o q => y.n = 128 * sj i j ∧ o = sfkF (j % 3) ∧ q = odd (j / 3 + 1)
  | .ld o => ∃ a < 3, ∃ b < 4, y.n = 128 * sj i j + 6 * a + 1 + b ∧ o = fun q => sfkAt (j % 3) + 512 * a + 128 * b + 4 * q
  | .stv o => ∃ a < 3, y.n = 128 * sj i j + 6 * a + 6 ∧ o = fun q => sfkAt (j % 3) + 512 * a + 16 * q
  | .fence f => y.n = 128 * sj i j + 19 ∧ f = .proxy (.sp .shared)
  | .arrive o n tx => e ∧ n = 1 ∧ y.n = 128 * sj i j + 22 ∧ o = kvF (j % 3) ∧ tx = 0
  | _ => False
def H15 (i : Nat) (y : Entry) : Prop := y.ph = 1 ∧ match y.act with
  | .wait o q => y.n = 128 * hd k c i ∧ o = qF (i % 3) ∧ q = odd (i / 3 + 1)
  | .fence f => y.n = 128 * hd k c i + 1 ∧ f = .tcAfter
  | .cp o col => 0 < sp k c i ∧ y.n = 128 * hd k c i + 2 ∧ o = sfqAt (i % 3) ∧ col = 384 + 4 * (i % 3)
  | _ => False
def S15 (i j : Nat) (y : Entry) : Prop := y.ph = 1 ∧ match y.act with
  | .wait o q => (y.n = 128 * sj i j ∧ o = kvF (j % 3) ∧ q = odd (j / 3 + 1)) ∨ ∃ g < 3, y.n = 128 * sj i j + 10 * g + 1 ∧ o = tE g ∧ q = odd j
  | .fence f => (∃ g < 3, y.n = 128 * sj i j + 10 * g + 2) ∧ f = .tcAfter
  | .cp o col => ∃ a < 3, y.n = 128 * sj i j + 3 + a ∧ o = sfkAt (j % 3) + 512 * a ∧ col = 396 + 12 * (j % 3) + 4 * a
  | .mma sq sk g acc => sq = i % 3 ∧ sk = j % 3 ∧ g < 3 ∧ ∃ b < 4, y.n = 128 * sj i j + 10 * g + 6 + b ∧ acc = decide (b ≠ 0)
  | .commit o => (∃ g < 3, y.n = 128 * sj i j + 10 * g + 10 ∧ o = tF g) ∨ (y.n = 128 * sj i j + 31 ∧ o = kvE (j % 3))
  | _ => False
def T15 (i : Nat) (y : Entry) : Prop := y.ph = 1 ∧ match y.act with
  | .arrive o n tx => y.n = 128 * tl k c i ∧ o = qE (i % 3) ∧ n = 32 ∧ tx = 0
  | _ => False
def H0 (i : Nat) (y : Entry) : Prop := y.ph = 1 ∧ match y.act with
  | .wait o q => y.n = 128 * hd k c i ∧ o = qF (i % 3) ∧ q = odd (i / 3 + 1)
  | .ld o => ∃ x < 64, y.n = 128 * hd k c i + 1 + x ∧ o = fun _ => wtAt (i % 3) + 4 * x
  | _ => False
def S0 (i j : Nat) (y : Entry) : Prop := y.ph = 1 ∧ match y.act with
  | .wait o q => y.n = 128 * sj i j ∧ o = tF (w / 4) ∧ q = odd (j + 1)
  | .fence f => (y.n = 128 * sj i j + 1 ∧ f = .tcAfter) ∨ (y.n = 128 * sj i j + 20 ∧ f = .tcBefore)
  | .tcld _ A => ∃ a < 8, y.n = 128 * sj i j + 2 + 2 * a + a / 4 ∧ A = 128 * (w / 4) + 16 * a
  | .tcwait _ => ∃ a < 8, y.n = 128 * sj i j + 3 + 2 * a + a / 4
  | .arrive o n tx => y.n = 128 * sj i j + 21 ∧ o = tE (w / 4) ∧ n = 1 ∧ tx = 0
  | .put x => ∃ h < 2, y.n = 128 * sj i j + 10 + 12 * h ∧ first k (rowOf k (c + 148 * i) h) ≤ keyOf k c w l i j ∧ keyOf k c w l i j < last k (rowOf k (c + 148 * i) h) ∧ x = cellOf k c w l i j h
  | _ => False
def T0 (i : Nat) (y : Entry) : Prop := y.ph = 1 ∧ match y.act with
  | .fence f => y.n = 128 * tl k c i ∧ f = .proxy (.sp .shared)
  | .arrive o n tx => y.n = 128 * tl k c i + 1 ∧ o = qE (i % 3) ∧ n = 1 ∧ tx = 0
  | _ => False

/-- What an entry before the loops is, and after them. -/
def BS (y : Entry) : Prop := y.ph = 0 ∧ match y.act with
  | .shfl .. => y.n = 0
  | .elect _ => w = 13 ∨ w = 15
  | .init o cnt => w = 13 ∧ e ∧ ∃ i < 24, y.n = 4 + i ∧ inits[i]? = some (o, cnt)
  | .fence f => w = 13 ∧ e ∧ y.n = 40 ∧ f = .restricted .mbarInit
  | .wbar _ => y.n = 50
  | .alloc _ => w = 14 ∧ y.n = 51
  | .bar p b n => p = 115 ∧ b = 0 ∧ n = 0 ∧ y.n = 52
  | .regs p => y.n = 53 ∧ p = if 12 ≤ w then 118 else 797
  | .ptr => (w = 14 ∨ w = 15) ∧ y.n = 54
  | _ => False
def BF (y : Entry) : Prop := y.ph = 2 ∧ match y.act with
  | .bar p b n => p = 1840 ∧ b = 8 ∧ n = 384 ∧ y.n = 0
  | .dealloc _ => w = 0 ∧ y.n = 1
  | _ => False

macro "each" : tactic => `(tactic| simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, ↓reduceIte, *])
theorem all_only {P : Entry → Prop} [Decidable e] {F : List Entry} (h : e → ∀ y ∈ F, P y) : ∀ y ∈ only e F, P y := by unfold only; split <;> [exact h ‹_›; simp]
theorem all_if {P : Entry → Prop} {q : Prop} [Decidable q] {F G : List Entry} (h : q → ∀ y ∈ F, P y) (h' : ¬q → ∀ y ∈ G, P y) : ∀ y ∈ (if q then F else G), P y := by split <;> [exact h ‹_›; exact h' ‹_›]

variable [Decidable e]
theorem h12 (i : Nat) : ∀ y ∈ head12 k c e i, H12 k c e i y := by
  unfold head12
  simp only [List.forall_mem_append, List.forall_mem_cons, List.cons_append]
  refine ⟨by simp [H12], ⟨all_only _ fun he => by simp [H12, he], by simp [H12]⟩, all_only _ fun he => by simp [H12, he]⟩
theorem s12 (i j : Nat) : ∀ y ∈ split12 e i j, S12 e i j y := by
  unfold split12
  simp only [List.forall_mem_append, List.forall_mem_cons, List.cons_append]
  refine ⟨by simp [S12], all_only _ fun he => ?_, by simp [S12]⟩
  refine List.forall_mem_cons.2 ⟨by simp [S12, he], List.forall_mem_cons.2 ⟨by simp [S12, he], List.forall_mem_cons.2 ⟨by simp [S12, he], ?_⟩⟩⟩
  exact List.forall_mem_cons.2 ⟨⟨rfl, he, rfl, rfl, 0, by decide, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨rfl, he, rfl, rfl, 1, by decide, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨rfl, he, rfl, rfl, 2, by decide, rfl, rfl⟩, by simp [S12, he]⟩⟩⟩
theorem s13 (i j : Nat) : ∀ y ∈ split13 e i j, S13 e i j y := by
  unfold split13
  simp only [List.forall_mem_append, List.forall_mem_cons, List.cons_append]
  refine ⟨by simp [S13], all_only _ fun he => ?_, by simp [S13]⟩
  refine List.forall_mem_cons.2 ⟨by simp [S13, he], List.forall_mem_cons.2 ⟨by simp [S13, he], ?_⟩⟩
  exact List.forall_mem_cons.2 ⟨⟨rfl, he, rfl, rfl, 0, by decide, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨rfl, he, rfl, rfl, 1, by decide, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨rfl, he, rfl, rfl, 2, by decide, rfl, rfl⟩, by simp [S13, he]⟩⟩⟩
theorem h14 (i : Nat) : ∀ y ∈ head14 k c e i, H14 k c e i y := by
  have t : ∀ y ∈ turn (128 * hd k c i) 1 (5 + 3 * i + 5 * pre k c i) (sfqAt (i % 3)) 690, H14 k c e i y := by
    unfold turn
    exact List.forall_mem_cons.2 ⟨⟨rfl, 0, by decide, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨rfl, 1, by decide, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨rfl, 2, by decide, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨rfl, 3, by decide, rfl, rfl⟩, by simp [H14]⟩⟩⟩⟩
  unfold head14
  simp only [List.forall_mem_append, List.forall_mem_cons, List.cons_append]
  exact ⟨by simp [H14], ⟨t, by simp [H14]⟩, all_only _ fun he => by simp [H14, he]⟩
theorem s14 (i j : Nat) : ∀ y ∈ split14 e i j, S14 e i j y := by
  have t (a : Nat) (ha : a < 3) (n m o site : Nat) (hn : n = 6 * a + 1) (ho : o = sfkAt (j % 3) + 512 * a) : ∀ y ∈ turn (128 * sj i j) n m o site, S14 e i j y := by
    subst hn ho
    unfold turn
    exact List.forall_mem_cons.2 ⟨⟨rfl, a, ha, 0, by decide, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨rfl, a, ha, 1, by decide, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨rfl, a, ha, 2, by decide, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨rfl, a, ha, 3, by decide, rfl, rfl⟩,
      List.forall_mem_cons.2 ⟨⟨rfl, .inl ⟨a, ha, rfl⟩⟩, List.forall_mem_cons.2 ⟨⟨rfl, a, ha, rfl, rfl⟩, by simp⟩⟩⟩⟩⟩⟩
  unfold split14
  simp only [List.forall_mem_append, List.forall_mem_cons, List.cons_append]
  exact ⟨by simp [S14], ⟨⟨⟨t 0 (by decide) _ _ _ _ rfl rfl, t 1 (by decide) _ _ _ _ rfl rfl⟩, t 2 (by decide) _ _ _ _ rfl rfl⟩, by simp [S14]⟩, all_only _ fun he => by simp [S14, he]⟩
theorem h15 (i : Nat) : ∀ y ∈ head15 k c i, H15 k c i y := by
  unfold head15
  exact List.forall_mem_append.2 ⟨by simp [H15], all_if (by simp) fun h => by simp [H15]; omega⟩
theorem s15 (i j : Nat) : ∀ y ∈ split15 i j, S15 i j y := by
  have third (a : Nat) (ha : a < 3) : ∀ y ∈ third (128 * sj i j) (i % 3) j a, S15 i j y := by
    unfold Pf.third
    refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨⟨rfl, .inr ⟨a, ha, rfl, rfl, rfl⟩⟩, List.forall_mem_cons.2 ⟨⟨rfl, ⟨a, ha, rfl⟩, rfl⟩, by simp⟩⟩, all_if (fun h => ?_) (by simp)⟩, ?_⟩
    · subst h
      refine List.forall_mem_cons.2 ⟨⟨rfl, 0, by decide, rfl, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨rfl, 1, by decide, rfl, rfl, by omega⟩, List.forall_mem_cons.2 ⟨⟨rfl, 2, by decide, rfl, rfl, by omega⟩, by simp⟩⟩⟩
    · exact List.forall_mem_cons.2 ⟨⟨rfl, rfl, rfl, ha, 0, by decide, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨rfl, rfl, rfl, ha, 1, by decide, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨rfl, rfl, rfl, ha, 2, by decide, rfl, rfl⟩, List.forall_mem_cons.2 ⟨⟨rfl, rfl, rfl, ha, 3, by decide, rfl, rfl⟩,
        List.forall_mem_cons.2 ⟨⟨rfl, .inl ⟨a, ha, rfl, rfl⟩⟩, by simp⟩⟩⟩⟩⟩
  unfold split15
  simp only [List.forall_mem_append, List.forall_mem_cons, List.cons_append]
  exact ⟨by simp [S15], ⟨⟨third 0 (by decide), third 1 (by decide)⟩, third 2 (by decide)⟩, by simp [S15], by simp⟩
theorem t15 (i : Nat) : ∀ y ∈ tail15 k c i, T15 k c i y := by unfold tail15; simp [T15]
theorem h0 (i : Nat) : ∀ y ∈ head0 k c i, H0 k c i y := by
  unfold head0
  refine List.forall_mem_cons.2 ⟨by simp [H0], fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact ⟨rfl, x, List.mem_range.1 hx, rfl, rfl⟩
theorem s0 (i j : Nat) : ∀ y ∈ split0 k c w l i j, S0 k c w l i j y := by
  have tk (n m a p : Nat) (ha : a < 8) (hn : n = 2 + 2 * a + a / 4) : ∀ y ∈ take_ w (128 * sj i j) n m a p, S0 k c w l i j y := by
    unfold take_
    simp only [List.forall_mem_cons, S0, true_and]
    exact ⟨⟨a, ha, by omega, rfl⟩, ⟨a, ha, by omega⟩, by simp⟩
  have sc (n m h : Nat) (hh : h < 2) (hn : n = 10 + 12 * h) : ∀ y ∈ score k c w (128 * sj i j) n m l i j h, S0 k c w l i j y := by
    unfold score
    refine all_if (fun hk => ?_) (by simp)
    simp only [List.forall_mem_cons, S0, true_and]
    exact ⟨⟨h, hh, by omega, hk.1, hk.2, rfl⟩, by simp⟩
  unfold split0
  simp only [List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by simp [S0], tk 2 _ 0 _ (by decide) rfl⟩, tk 4 _ 1 _ (by decide) rfl⟩, tk 6 _ 2 _ (by decide) rfl⟩, tk 8 _ 3 _ (by decide) rfl⟩, sc 10 _ 0 (by decide) rfl⟩, tk 11 _ 4 _ (by decide) rfl⟩, tk 13 _ 5 _ (by decide) rfl⟩, tk 15 _ 6 _ (by decide) rfl⟩, tk 17 _ 7 _ (by decide) rfl⟩, by simp [S0]⟩, sc 22 _ 1 (by decide) rfl⟩
theorem t0 (i : Nat) : ∀ y ∈ tail0 k c i, T0 k c i y := by unfold tail0; simp [T0]
theorem bS : ∀ y ∈ start w e, BS w e y := by
  unfold start
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨⟨by simp [BS], all_if (fun hw => ?_) (by simp)⟩, by simp [BS]⟩, all_if (fun _ => by simp [BS, *]) (by simp)⟩, by simp [BS]⟩, all_if (fun _ => by simp [BS, *]) (by simp)⟩, all_if (fun _ => by simp [BS, *]) (by simp)⟩
  subst hw
  refine List.forall_mem_cons.2 ⟨by simp [BS], all_only _ fun he => List.forall_mem_append.2 ⟨fun y hy => ?_, by simp [BS, he]⟩⟩
  obtain ⟨⟨p, i⟩, hi, rfl⟩ := List.mem_map.1 hy
  have := List.mem_zipIdx_iff_getElem?.1 hi
  exact ⟨rfl, rfl, he, i, by have := (List.getElem?_eq_some_iff.1 this).1; exact this, rfl, this⟩
theorem bF (m : Nat) : ∀ y ∈ fin0 w m, BF w y := by
  unfold fin0; exact List.forall_mem_cons.2 ⟨by simp [BF], all_if (fun _ => by simp [BF, *]) (by simp)⟩

theorem mem_steps {st : Nat → List Entry} {y : Entry} : ∀ {n g : Nat}, y ∈ steps st n g ↔ ∃ j, g ≤ j ∧ j < g + n ∧ y ∈ st j
  | 0, g => ⟨fun h => (by cases h), fun ⟨j, _, _, _⟩ => (by omega)⟩
  | n + 1, g => by
    change y ∈ st g ++ steps st n (g + 1) ↔ _
    rw [List.mem_append, mem_steps]
    constructor
    · rintro (h | ⟨j, h1, h2, h3⟩)
      · exact ⟨g, by omega, by omega, h⟩
      · exact ⟨j, by omega, by omega, h3⟩
    · rintro ⟨j, h1, h2, h3⟩
      by_cases h : j = g
      · subst h; exact .inl h3
      · exact .inr ⟨j, by omega, by omega, h3⟩

theorem mem_task {h t : Nat → List Entry} {s : Nat → Nat → List Entry} {i : Nat} {y : Entry} : y ∈ task k c h s t i ↔ y ∈ h i ∨ (∃ j, Of k c i j ∧ y ∈ s i j) ∨ y ∈ t i := by
  unfold task Of
  rw [List.mem_append, List.mem_append, mem_steps, pre_succ, or_assoc]
  simp only [and_assoc]

/-- Where an entry stands, and so what it is. -/
inductive Stands (y : Entry) : Prop
  | start (h : BS w e y)
  | h0 (hw : w < 12) (i : Nat) (hi : i < its k c) (h : H0 k c i y)
  | s0 (hw : w < 12) (i j : Nat) (hi : i < its k c) (hj : Of k c i j) (h : S0 k c w l i j y)
  | t0 (hw : w < 12) (i : Nat) (hi : i < its k c) (h : T0 k c i y)
  | h12 (hw : w = 12) (i : Nat) (hi : i < its k c) (h : H12 k c e i y)
  | s12 (hw : w = 12) (i j : Nat) (hi : i < its k c) (hj : Of k c i j) (h : S12 e i j y)
  | s13 (hw : w = 13) (i j : Nat) (hi : i < its k c) (hj : Of k c i j) (h : S13 e i j y)
  | h14 (hw : w = 14) (i : Nat) (hi : i < its k c) (h : H14 k c e i y)
  | s14 (hw : w = 14) (i j : Nat) (hi : i < its k c) (hj : Of k c i j) (h : S14 e i j y)
  | h15 (hw : w = 15) (he : e) (i : Nat) (hi : i < its k c) (h : H15 k c i y)
  | s15 (hw : w = 15) (he : e) (i j : Nat) (hi : i < its k c) (hj : Of k c i j) (h : S15 i j y)
  | t15 (hw : w = 15) (he : e) (i : Nat) (hi : i < its k c) (h : T15 k c i y)
  | fin (hw : w < 12) (h : BF w y)
theorem stands (hw : w < 16) {y : Entry} (hy : y ∈ prog k c w e l) : Stands k c w l e y := by
  unfold prog at hy
  rcases List.mem_append.1 hy with hy | hy
  swap
  · split at hy
    · exact .fin ‹_› (bF _ _ y hy)
    · cases hy
  rcases List.mem_append.1 hy with hy | hy
  · exact .start (bS _ _ y hy)
  obtain ⟨i, -, hi, hy⟩ := mem_steps.1 hy
  rw [Nat.zero_add] at hi
  unfold job at hy
  split at hy
  · rcases (mem_task k c).1 hy with hy | ⟨j, hj, hy⟩ | hy
    · exact .h0 ‹_› i hi (h0 k c i y hy)
    · exact .s0 ‹_› i j hi hj (s0 k c w l i j y hy)
    · exact .t0 ‹_› i hi (t0 k c i y hy)
  split at hy
  · rcases (mem_task k c).1 hy with hy | ⟨j, hj, hy⟩ | hy
    · exact .h12 ‹_› i hi (h12 k c e i y hy)
    · exact .s12 ‹_› i j hi hj (s12 e i j y hy)
    · cases hy
  split at hy
  · rcases (mem_task k c).1 hy with hy | ⟨j, hj, hy⟩ | hy
    · cases hy
    · exact .s13 ‹_› i j hi hj (s13 e i j y hy)
    · cases hy
  split at hy
  · rcases (mem_task k c).1 hy with hy | ⟨j, hj, hy⟩ | hy
    · exact .h14 ‹_› i hi (h14 k c e i y hy)
    · exact .s14 ‹_› i j hi hj (s14 e i j y hy)
    · cases hy
  · unfold only at hy; split at hy
    · rename_i he
      rcases (mem_task k c).1 hy with hy | ⟨j, hj, hy⟩ | hy
      · exact .h15 (by omega) he i hi (h15 k c i y hy)
      · exact .s15 (by omega) he i j hi hj (s15 i j y hy)
      · exact .t15 (by omega) he i hi (t15 k c i y hy)
    · cases hy

/-- A step's entries are the trace's. -/
theorem in_job {i : Nat} (hi : i < its k c) {y : Entry} (h : y ∈ job k c w e l i) : y ∈ prog k c w e l :=
  List.mem_append_left _ (List.mem_append_right _ (mem_steps.2 ⟨i, Nat.zero_le _, by omega, h⟩))
theorem in_start {y : Entry} (h : y ∈ start w e) : y ∈ prog k c w e l := List.mem_append_left _ (List.mem_append_left _ h)

/-! ## Offsets -/

/-- A barrier's offset. -/
def Bar (o : Nat) : Prop := o % 8 = 0 ∧ 203520 ≤ o ∧ o < 203712

/-- Where an entry's accesses of shared memory lie. -/
def Off (y : Entry) : Prop := match y.act with
  | .ld o => ∀ l < 32, 196608 ≤ o l ∧ o l + 4 ≤ 203520
  | .stv o => ∀ l < 32, 196608 ≤ o l ∧ o l + 16 ≤ 202752
  | .load n o o' => o + n ≤ 203520 ∧ Bar o'
  | .cp o col => 196608 ≤ o ∧ o + 512 ≤ 202752 ∧ 384 ≤ col ∧ col + 4 ≤ 432
  | .mma sq sk g _ => sq < 3 ∧ sk < 3 ∧ g < 3
  | .init o cnt => (o, cnt) ∈ inits
  | .wait o _ | .commit o | .arrive o _ _ => Bar o
  | .tcld _ a => a + 16 ≤ 384
  | .bar p b n => (p = 115 ∧ b = 0 ∧ n = 0) ∨ (p = 1840 ∧ b = 8 ∧ n = 384)
  | _ => True

theorem off_ok (hw : w < 16) {y : Entry} (hy : y ∈ prog k c w e l) : Off y := by
  unfold Off
  cases stands k c w l e hw hy with
  | start h =>
    unfold BS at h; split <;> simp_all
    obtain ⟨_, _, h⟩ := h.2.2.2; exact List.mem_of_getElem? h.2
  | fin hw h => unfold BF at h; split <;> simp_all
  | h0 hw i hi h =>
    unfold H0 at h; split <;> simp_all [Bar, qF]
    · obtain ⟨-, x, hx, -, rfl⟩ := h; intro l hl; simp only [wtAt]; omega
    · omega
  | s0 hw i j hi hj h =>
    unfold S0 at h; split <;> simp_all [Bar, tF, tE] <;> try omega
  | t0 hw i hi h => unfold T0 at h; split <;> simp_all [Bar, qE]; omega
  | h12 hw i hi h => unfold H12 at h; split <;> simp_all [Bar, qE, sfqAt, sfqF, qAt, qF, wtAt] <;> omega
  | s12 hw i j hi hj h =>
    unfold S12 at h; split <;> rename_i heq <;> first | trivial | (rw [heq] at h; simp only [Bar, kvE, kvF, sfkAt, sfkF] at h ⊢; try exact h.2.elim) <;> try omega
  | s13 hw i j hi hj h =>
    unfold S13 at h; split <;> rename_i heq <;> first | trivial | (rw [heq] at h; simp only [Bar, kvE, kvF, kvAt] at h ⊢; try exact h.2.elim) <;> try omega
  | h14 hw i hi h =>
    unfold H14 at h; split <;> rename_i heq <;> first | trivial | (rw [heq] at h; simp only [Bar, sfqF, qF, sfqAt] at h ⊢; try exact h.2.elim) <;> try omega
    · obtain ⟨-, a, ha, -, rfl⟩ := h; intro l hl; dsimp only; omega
    · obtain ⟨-, -, rfl⟩ := h; intro l hl; dsimp only; omega
  | s14 hw i j hi hj h =>
    unfold S14 at h; split <;> rename_i heq <;> first | trivial | (rw [heq] at h; simp only [Bar, sfkF, kvF, sfkAt] at h ⊢; try exact h.2.elim) <;> try omega
    · obtain ⟨-, a, ha, b, hb, -, rfl⟩ := h; intro l hl; dsimp only; omega
    · obtain ⟨-, a, ha, -, rfl⟩ := h; intro l hl; dsimp only; omega
  | h15 hw he i hi h => unfold H15 at h; split <;> rename_i heq <;> first | trivial | (rw [heq] at h; simp only [Bar, qF, sfqAt] at h ⊢; first | exact h.2.elim | omega)
  | s15 hw he i j hi hj h =>
    unfold S15 at h; split <;> rename_i heq <;> first | trivial | (rw [heq] at h; simp only [Bar, kvF, tE, tF, kvE, sfkAt] at h ⊢; try exact h.2.elim) <;> try omega
    · rcases h.2 with h | ⟨g, hg, -, h, -⟩ <;> omega
    · rcases h.2 with ⟨g, hg, -, h⟩ | h <;> omega
  | t15 hw he i hi h => unfold T15 at h; split <;> rename_i heq <;> first | trivial | (rw [heq] at h; simp only [Bar, qE] at h ⊢; first | exact h.2.elim | omega)
end
end Lachesis.SparseScores.Pf

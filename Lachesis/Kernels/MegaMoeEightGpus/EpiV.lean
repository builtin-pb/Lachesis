import Kernels.MegaMoeEightGpus.EpiU

/-! # Who touches a byte of the block's shared array -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {ρ : Valuation} {s s' : State} {r : Rec}

theorem mid_num {A a b o : Nat} (h1 : 1024 + 47104 ≤ A) (h2 : A < 1024 + 228352) (h : a % 2 * 2 ^ 24 + 1024 + (A - 1024) = b % 2 * 2 ^ 24 + 1024 + o) (h3 : o < 229764) : 47104 ≤ o ∧ o < 228352 := by omega
theorem bind_at {β : Type} {f : Nat → Option (Win × Nat)} {g : Win → Nat → Option β} {x a : Nat} {w : Win} {y : Option β} (hf : f x = some (w, a)) (h0 : (do let (w, a) ← f (x + 0); g w a) = y) : g w a = y := by
  rw [Nat.add_zero, hf] at h0; exact h0
/-- A byte that a side reads at place `A` of its block's window. -/
theorem side_mid (h : Setup k C) {f : Nat → Option (Win × Nat)} {i A c o : Nat} (hf : ∀ q, 1024 ≤ q → q < 1024 + smBytes → f ((env k t).window + q) = some ((.cluster : Win), adr (ld t.1 + i) (q - 1024))) (h1 : 1024 + 47104 ≤ A) (h2 : A < 1024 + 228352)
    (h0 : (do let (w, a) ← f ((env k t).window + A + 0); (env k t).locate w 1 a) = some (sm k c o)) : 47104 ≤ o ∧ o < 228352 ∧ ld c = ld t.1 := by
  have hs : smBytes = 229764 := rfl
  have h3 := bind_at (g := fun w a => (env k t).locate w 1 a) (hf A (by omega) (by omega)) h0
  clear h0 hf
  obtain ⟨V, hV⟩ : ∃ V, V = adr (ld t.1 + i) (A - 1024) := ⟨_, rfl⟩
  rw [← hV] at h3
  obtain ⟨c', o', g1, g2, g3, g4, g5⟩ := h.both_inv t h3
  obtain ⟨rfl, rfl⟩ := sm_inj g5
  rw [hV, adr_def, adr_def] at g4
  rw [hs] at g3
  have := mid_num h1 h2 g4 g3
  exact ⟨this.1, this.2, g1⟩
/-- What a side reads of a matrix lies where its descriptor's rows do. -/
theorem sh_mid (h : Setup k C) {c0 : Lachesis.Side Loc} (hc : ∃ i < 2, ∀ q, 1024 ≤ q → q < 1024 + smBytes → c0.sh ((env k t).window + q) = some ((.cluster : Win), adr (ld t.1 + i) (q - 1024))) {v m e K : Nat} {P : Nat → Bool} (he : e = 1) (hK : K = 32) (hv : rowsMid v 128 = true) (hm : m ≤ 128) {ls : List Loc}
    (hls : ((Desc.of v).bind fun dc => ((List.range m).flatMap fun r => ((List.range K).filter P).flatMap fun q => (List.range e).map fun j => (env k t).window + dc.address false e r q + j).mapM fun a => do let (w, a) ← c0.sh a; (env k t).locate w 1 a) = some ls) {c o : Nat} (hl : sm k c o ∈ ls) : 47104 ≤ o ∧ o < 228352 ∧ ld c = ld t.1 := by
  subst he hK
  obtain ⟨i, hi, hc⟩ := hc
  unfold rowsMid at hv
  split at hv
  swap
  · cases hv
  rename_i dc hdc
  rw [hdc, Option.bind_some] at hls
  obtain ⟨x, hx, h0⟩ := mapM_mem hls _ hl
  obtain ⟨r, h1, h2⟩ := List.mem_flatMap.1 hx
  obtain ⟨q, h3, h4⟩ := List.mem_flatMap.1 h2
  obtain ⟨j, h5, rfl⟩ := List.mem_map.1 h4
  obtain rfl : j = 0 := Nat.lt_one_iff.1 (List.mem_range.1 h5)
  have h6 := List.all_eq_true.1 (List.all_eq_true.1 hv r (List.mem_range.2 (lt_of_lt_of_le (List.mem_range.1 h1) hm))) q (List.mem_filter.1 h3).1
  rw [Bool.and_eq_true] at h6
  exact side_mid h hc (Nat.le_of_ble_eq_true h6.1) (Nat.le_of_ble_eq_true h6.2) h0

/-- **What the matrix unit reads of shared memory for a product** lies in the two matrices' buffers. -/
theorem mma_mid (h : Setup k C) {ss : List (Lachesis.Side Loc)} (hs : (env k t).sides = some ss) {at' va vx vb n code ia ib i : Nat} {acc : Bool} (hn : n ≤ 192) (hx : rowsMid vx 128 = true) (hb : rowsMid vb 128 = true) {rs : List (List Loc × AsyncOperand)} (hr : (env k t).mmaReads (mmaX at' va vx vb n code ia ib acc) ss i = some rs)
    {fp : List Loc} {op : AsyncOperand} (hf : (fp, op) ∈ rs) {c o : Nat} (hl : sm k c o ∈ fp) : 47104 ≤ o ∧ o < 228352 ∧ ld c = ld t.1 := by
  obtain ⟨hlen, hsd⟩ := side_of h hs
  unfold Env.mmaReads at hr
  replace hr := bind_iff.1 hr; obtain ⟨c0, hc, hr⟩ := hr
  have hcm := List.mem_of_getElem? hc
  have tms : ∀ {c' : Lachesis.Side Loc} (_ : c' ∈ ss) {ts : List Nat} {ls ls' : List Loc}, ts.mapM ((env k t).locate (.sp .tmem) 1) = some ls → ls.mapM c'.tm = some ls' → sm k c o ∉ ls' := fun {_} hc {_ _ _} h1 h2 hx => by
    obtain ⟨l0, h3, he⟩ := mapM_mem h2 _ hx
    obtain ⟨_, -, h4⟩ := mapM_mem h1 l0 h3
    exact side_ns h hs hc he (tmem_ns h h4) _ _ rfl
  have e1 : (mmaX at' va vx vb n code ia ib acc).kind.bytes = 1 := by change MmaKind.bytes .mxf8f6f4 = 1; decide
  have e2 : (mmaX at' va vx vb n code ia ib acc).kind.k * (mmaX at' va vx vb n code ia ib acc).kind.bits / 8 / (mmaX at' va vx vb n code ia ib acc).kind.bytes = 32 := by change MmaKind.k .mxf8f6f4 * MmaKind.bits .mxf8f6f4 / 8 / MmaKind.bytes .mxf8f6f4 = 32; decide
  dsimp only at hr
  replace hr := bind_iff.1 hr; obtain ⟨as, has, hr⟩ := hr
  replace hr := bind_iff.1 hr; obtain ⟨bs, hbs, hr⟩ := hr
  obtain ⟨cs, hcs, hr⟩ : ∃ cs, ((∃ ds, (env k t).mmaCells (mmaX at' va vx vb n code ia ib acc) c0.tm ss.length i = some ds ∧ cs = if ds.isEmpty then [] else [(ds, AsyncOperand.acc)]) ∨ cs = []) ∧ (match (mmaX at' va vx vb n code ia ib acc).scales with
      | none => do let fs ← pure []; pure (as :: bs ++ cs ++ fs)
      | some s => do
        let y1 ← (do (← ((List.range ((mmaX at' va vx vb n code ia ib acc).m / ss.length)).map fun r => tmemAt s.a r (r / 32)).mapM ((env k t).locate (.sp .tmem) 1)).mapM c0.tm)
        let y2 ← (do (← ((List.range 4).flatMap fun p => (List.range (mmaX at' va vx vb n code ia ib acc).n).map fun j => tmemAt s.b (32 * p + j % 32) (j / 32)).mapM ((env k t).locate (.sp .tmem) 1)).mapM c0.tm)
        let fs ← pure [(y1, AsyncOperand.tmem), (y2, AsyncOperand.tmem)]
        pure (as :: bs ++ cs ++ fs) : Option (List (List Loc × AsyncOperand))) = some rs := by
    split at hr
    · replace hr := bind_iff.1 hr; obtain ⟨cs, h1, hr⟩ := hr
      obtain ⟨ds, a1, a2⟩ := Option.map_eq_some_iff.1 h1
      exact ⟨cs, .inl ⟨ds, a1, a2.symm⟩, hr⟩
    · replace hr := bind_iff.1 hr; obtain ⟨cs, h1, hr⟩ := hr
      cases h1; exact ⟨[], .inr rfl, hr⟩
  change ((do
        let y1 ← (do (← ((List.range ((mmaX at' va vx vb n code ia ib acc).m / ss.length)).map fun r => tmemAt 392 r (r / 32)).mapM ((env k t).locate (.sp .tmem) 1)).mapM c0.tm)
        let y2 ← (do (← ((List.range 4).flatMap fun p => (List.range (mmaX at' va vx vb n code ia ib acc).n).map fun j => tmemAt 384 (32 * p + j % 32) (j / 32)).mapM ((env k t).locate (.sp .tmem) 1)).mapM c0.tm)
        let fs ← pure [(y1, AsyncOperand.tmem), (y2, AsyncOperand.tmem)]
        pure (as :: bs ++ cs ++ fs) : Option (List (List Loc × AsyncOperand)))) = some rs at hr
  replace hr := bind_iff.1 hr; obtain ⟨x1, b1, hr⟩ := hr
  replace hr := bind_iff.1 hr; obtain ⟨x2, b2, hr⟩ := hr
  cases hr
  have hf : (fp, op) = as ∨ (fp, op) ∈ bs ∨ (fp, op) ∈ cs ∨ (fp, op) = (x1, AsyncOperand.tmem) ∨ (fp, op) = (x2, AsyncOperand.tmem) := by
    rcases List.mem_append.1 hf with hf | hf
    · rcases List.mem_append.1 hf with hf | hf
      · rcases List.mem_cons.1 hf with hf | hf
        exacts [.inl hf, .inr (.inl hf)]
      · exact .inr (.inr (.inl hf))
    · rcases List.mem_cons.1 hf with hf | hf
      exacts [.inr (.inr (.inr (.inl hf))), .inr (.inr (.inr (.inr (List.mem_singleton.1 hf))))]
  rcases hf with hf | hf | hf | hf | hf
  · obtain ⟨ls, a1, a2⟩ := Option.map_eq_some_iff.1 has
    rw [← a2] at hf; cases hf
    rw [hlen] at a1
    exact sh_mid h (hsd c0 hcm) e1 e2 hx (m := 256 / 2) (by decide) a1 hl
  · obtain ⟨c', a1, a2⟩ := mapM_mem hbs _ hf
    obtain ⟨ls, a3, a4⟩ := Option.map_eq_some_iff.1 a2
    cases a4
    rw [hlen] at a3
    exact sh_mid h (hsd c' a1) e1 e2 hb (m := n / 2) (by omega) a3 hl
  · exfalso
    rcases hcs with ⟨ds, a1, rfl⟩ | rfl
    · split at hf
      · cases hf
      · cases List.mem_singleton.1 hf
        obtain ⟨⟨r1, n1⟩, -, h8⟩ := mapM_mem a1 _ hl
        replace h8 := bind_iff.1 h8
        obtain ⟨l1, h9, h8⟩ := h8
        exact side_ns h hs hcm h8 (tmem_ns h h9) _ _ rfl
    · cases hf
  · exfalso; cases hf
    replace b1 := bind_iff.1 b1; obtain ⟨y1, b3, b4⟩ := b1
    exact tms hcm b3 b4 hl
  · exfalso; cases hf
    replace b2 := bind_iff.1 b2; obtain ⟨y2, b5, b6⟩ := b2
    exact tms hcm b5 b6 hl
end Lachesis.MegaMoeEightGpus.Epi

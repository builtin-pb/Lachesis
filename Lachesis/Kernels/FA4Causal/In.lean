import Kernels.FA4Causal.Out

/-! # The inputs' staging

Warp 14's lead lane has a stage filled by two copies, told to `qF` or `kF`; warp 12's lead lane multiplies from it behind a wait for that; its later commit to `qU` or `kU` reports the products, and frees the stage.
-/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

/-- When a stage is filled and used: fill `N` at the places `fill N v` for its two halves of the columns, use `N` at the places `use N`; by the barriers `wd` (filled) and `wd'` (used). -/
structure Stg (k : KLaunch) (q : Call) (c : Nat) (W : World) (wd wd' : Wd) (B : Nat) (fill : Nat → Nat → Place → Prop) (use : Nat → Place → Prop) : Prop where
  told : ∀ {N v pl l}, l = W.lead 14 → fill N v pl → v < 2 ∧ ∃ n, Arrives_ k q c W 14 l wd n (1 + v) pl
  hear : ∀ {N v pl N' pl' l n}, l = W.lead 12 → fill N v pl → use N' pl' → N ≤ N' → Arrives_ k q c W 14 (W.lead 14) wd n (1 + v) pl → ∃ m en, Waits_ k q c W 12 l wd m en ∧ en.place.lt pl' ∧ n < m
  free : ∀ {N pl N' v pl' l l'}, l = W.lead 12 → l' = W.lead 14 → use N pl → fill N' v pl' → N < N' → ∃ n m pl1 en, Arrives_ k q c W 12 l wd' n 0 pl1 ∧ pl.lt pl1 ∧ Waits_ k q c W 14 l' wd' m en ∧ en.place.lt pl' ∧ n < m
  again : ∀ {N v pl N' v' pl' l n}, l = W.lead 14 → fill N v pl → fill N' v' pl' → N < N' → Arrives_ k q c W 14 l wd n (1 + v) pl → ∃ m en, Waits_ k q c W 14 l wd m en ∧ en.place.lt pl' ∧ n < m
  one : ∀ {N v pl pl'}, fill N v pl → fill N v pl' → pl = pl'
  src : ∀ {N pl v}, v < 2 → use N pl → ∃ pl', fill N v pl'
  at_ : ∀ {l pl o o' y col row h b p}, Data_ k q c W 14 l pl (.load o o' y col row h b) → o ≤ p ∧ p < o + 16384 → B ≤ p ∧ p < B + 32768 → ∃ N v, fill N v pl ∧ o = B + 16384 * v
  off : ∀ {N v l pl o o' y col row h b}, fill N v pl → Data_ k q c W 14 l pl (.load o o' y col row h b) → o = B + 16384 * v
  keys : ∀ {l pl u s n o p}, Data_ k q c W 12 l pl (.scores u s n) → (o = qAt u ∨ o = kAt s) → o ≤ p ∧ p < o + 32768 → B ≤ p ∧ p < B + 32768 → ∃ N, use N pl
  vals : ∀ {l pl u s n acc p}, Data_ k q c W 12 l pl (.sums u s n acc) → kAt s ≤ p ∧ p < kAt s + 32768 → B ≤ p ∧ p < B + 32768 → ∃ N, use N pl
  commits : ∀ {p a}, wd'.Does p a → ∃ o, a = .commit o
  loads : ∀ {v a}, wd.Does (1 + v) a → ∃ o o' x col row h b, a = .load o o' x col row h b
  isF : wd.isBar = false
  det : ∀ {N v N' v' pl}, fill N v pl → fill N' v' pl → N = N'

variable {k : KLaunch} {q : Call} {c : Nat}

section
variable {W : World}

def fillQ (W : World) (u N v : Nat) (pl : Place) : Prop := N < W.T ∧ v < 2 ∧ pl = (N + 1, 0, 15 + 10 * u + 2 * v)
def useQ (k : KLaunch) (q : Call) (c : Nat) (W : World) (u N : Nat) (pl : Place) : Prop := N < W.T ∧ ∃ j i, j < W.n k q c N ∧ i < 8 ∧ pl = (N + 1, j, (if j = 0 then 10 + 20 * u else 24 + 31 * u) + i)

theorem stgQ {u : Nat} (hu : u < 2) : Stg k q c W (.qF u) (.qU u) (qAt u) (fillQ W u) (useQ k q c W u) := by
  constructor
  · rintro N v pl l rfl ⟨h1, h2, rfl⟩
    exact ⟨h2, _, by have := Arrives_.qF (k := k) (q := q) (c := c) (W := W) (w := 14) (p := 1 + v) rfl rfl h1 hu (by omega); rwa [show 13 + 10 * u + 2 * (1 + v) = 15 + 10 * u + 2 * v by omega] at this⟩
  · rintro N v pl N' pl' l n rfl ⟨h1, h2, rfl⟩ ⟨h3, j, i, h4, h5, rfl⟩ hle ha
    obtain ⟨-, -, -, ⟨h6, -, h7⟩ | ⟨-, -, h8, -⟩⟩ := ha.inv
    · have : n = N := by simp only [Prod.mk.injEq] at h7; omega
      exact ⟨_, _, .qFm rfl h3 hu, by plt, by omega⟩
    · omega
  · rintro N pl N' v pl' l l' rfl rfl ⟨h3, j, i, h4, h5, rfl⟩ ⟨h1, h2, rfl⟩ hlt
    exact ⟨_, _, _, _, .qU rfl rfl h3 hu, by plt, .qU rfl h1 hu, by plt, hlt⟩
  · rintro N v pl N' v' pl' l n rfl ⟨h1, h2, rfl⟩ ⟨h1', h2', rfl⟩ hlt ha
    obtain ⟨-, -, -, ⟨h6, -, h7⟩ | ⟨-, -, h8, -⟩⟩ := ha.inv
    · have : n = N := by simp only [Prod.mk.injEq] at h7; omega
      exact ⟨_, _, .qF rfl h1' hu, by plt, by omega⟩
    · omega
  · rintro N v pl pl' ⟨-, -, rfl⟩ ⟨-, -, rfl⟩; rfl
  · rintro N pl v hv ⟨h3, -⟩; exact ⟨_, h3, hv, rfl⟩
  · intro l pl o o' y col row h b p hd h1 h2
    cases hd with
    | @loadQ t u' v hw hl ht hu' hv =>
      obtain rfl : u' = u := by simp only [qAt] at h1 h2; omega
      exact ⟨t, v, ⟨ht, hv, rfl⟩, rfl⟩
    | loadK hw hl ht hj ha hv => simp only [qAt, kAt] at h1 h2; omega
  · rintro N v l pl o o' y col row h b ⟨h1, h2, h3⟩ hd
    cases hd with
    | @loadQ t u' v' hw hl ht hu' hv =>
      simp only [Prod.mk.injEq] at h3
      obtain rfl : u' = u := by omega
      obtain rfl : v' = v := by omega
      rfl
    | loadK hw hl ht hj ha hv => simp only [Prod.mk.injEq] at h3; omega
  · intro l pl u' s n o p hd ho h1 h2
    cases hd with
    | @scores t j u' i hw hl ht hj hu' hi =>
      obtain rfl : u' = u := by rcases ho with rfl | rfl <;> simp only [qAt, kAt] at h1 h2 <;> omega
      exact ⟨t, ht, j, _, hj, hi, rfl⟩
  · intro l pl u' s n acc p hd h1 h2
    simp only [qAt, kAt] at h1 h2; omega
  · intro p a h; exact ⟨_, h⟩
  · intro v a h; unfold Wd.Does at h; rw [ite_eq_right (by omega)] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h; exact ⟨_, _, _, _, _, _, _, h⟩
  · rfl
  · rintro N v N' v' pl ⟨-, -, rfl⟩ ⟨-, -, h⟩; simp only [Prod.mk.injEq] at h; omega

def fillK (k : KLaunch) (q : Call) (c : Nat) (W : World) (s N v : Nat) (pl : Place) : Prop := N % 3 = s ∧ v < 2 ∧ ∃ t j a, t < W.T ∧ j < W.n k q c t ∧ a < 2 ∧ N = 2 * (W.K k q c t + j) + a ∧ pl = (t + 1, j, 30 * a + 5 + 2 * v)
def useK (k : KLaunch) (q : Call) (c : Nat) (W : World) (s N : Nat) (pl : Place) : Prop := N % 3 = s ∧ ∃ t j u i, t < W.T ∧ u < 2 ∧ i < 8 ∧
  (j < W.n k q c t ∧ N = 2 * (W.K k q c t + j) ∧ pl = (t + 1, j, (if j = 0 then 10 + 20 * u else 24 + 31 * u) + i) ∨
    1 ≤ j ∧ j ≤ W.n k q c t ∧ N = 2 * (W.K k q c t + j) - 1 ∧ pl = (t + 1, j, (if j < W.n k q c t then 8 + 32 * u else 12 + 20 * u) + if i < 6 then i else i + 2))

theorem stgK {s : Nat} (hs : s < 3) : Stg k q c W (.kF s) (.kU s) (kAt s) (fillK k q c W s) (useK k q c W s) := by
  have ph {N v pl l n} (h : fillK k q c W s N v pl) (ha : Arrives_ k q c W 14 l (.kF s) n (1 + v) pl) : n = N / 3 := by
    obtain ⟨h0, h1, t, j, a, h2, h3, h4, h5, rfl⟩ := h
    obtain ⟨t', j', a', -, -, h6, h7, h8, h9, h10, h11, h12⟩ := ha.inv
    simp only [Prod.mk.injEq] at h12
    obtain ⟨h13, rfl, h14⟩ := h12
    obtain rfl : t = t' := by omega
    omega
  constructor
  · rintro N v pl l rfl ⟨h0, h1, t, j, a, h2, h3, h4, h5, rfl⟩
    refine ⟨h1, N / 3, ?_⟩
    have := Arrives_.kF (k := k) (q := q) (c := c) (W := W) (w := 14) (p := 1 + v) rfl rfl h2 h3 h4 (by omega)
    rwa [← h5, h0, show 30 * a + 3 + 2 * (1 + v) = 30 * a + 5 + 2 * v by omega] at this
  · rintro N v pl N' pl' l n rfl h1 ⟨h2, t, j, u, i, h3, h4, h5, ⟨h6, h7, rfl⟩ | ⟨h6, h6', h7, rfl⟩⟩ hle ha
    · have := ph h1 ha; have := h1.1
      exact ⟨_, _, (Waits_.kFm rfl h3 h6).at_eq (by rw [← h7, h2]) rfl, by plt, by omega⟩
    · have := ph h1 ha; have := h1.1
      exact ⟨_, _, (Waits_.vFm rfl h3 h6 h6').at_eq (by rw [← h7, h2]) rfl, by plt, by omega⟩
  · rintro N pl N' v pl' l l' rfl rfl ⟨h2, t, j, u, i, h3, h4, h5, hh⟩ ⟨h0, h1, t', j', a, h2', h3', h4', h5', rfl⟩ hlt
    have hw : Waits_ k q c W 14 (W.lead 14) (.kU s) (N' / 3) _ := (Waits_.kU rfl h2' h3' h4').at_eq (by rw [← h5', h0]) (by rw [← h5'])
    rcases hh with ⟨h6, h7, rfl⟩ | ⟨h6, h6', h7, rfl⟩
    · have ha := Arrives_.kU (k := k) (q := q) (c := c) (W := W) (w := 12) rfl rfl h3 h6
      rw [← h7, h2] at ha
      exact ⟨_, _, _, _, ha, by plt, hw, by plt, by omega⟩
    · have ha := Arrives_.vU (k := k) (q := q) (c := c) (W := W) (w := 12) rfl rfl h3 h6 h6'
      rw [← h7, h2] at ha
      exact ⟨_, _, _, _, ha, by plt, hw, by plt, by omega⟩
  · rintro N v pl N' v' pl' l n rfl h1 ⟨h0, h1', t', j', a, h2', h3', h4', h5', rfl⟩ hlt ha
    have := ph h1 ha; have := h1.1
    exact ⟨_, _, (Waits_.kF rfl h2' h3' h4').at_eq (by rw [← h5', h0]) (by rw [← h5']), by plt, by omega⟩
  · rintro N v pl pl' ⟨h0, h1, t, j, a, h2, h3, h4, h5, rfl⟩ ⟨h0', h1', t', j', a', h2', h3', h4', h5', rfl⟩
    rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> [omega; skip; omega]
    obtain rfl : j = j' := by omega
    obtain rfl : a = a' := by omega
    rfl
  · rintro N pl v hv ⟨h2, t, j, u, i, h3, h4, h5, ⟨h6, h7, rfl⟩ | ⟨h6, h6', h7, rfl⟩⟩
    · exact ⟨(t + 1, j, 30 * 0 + 5 + 2 * v), h2, hv, t, j, 0, h3, h6, by omega, h7, rfl⟩
    · exact ⟨(t + 1, j - 1, 30 * 1 + 5 + 2 * v), h2, hv, t, j - 1, 1, h3, by omega, by omega, by omega, rfl⟩
  · intro l pl o o' y col row h b p hd h1 h2
    cases hd with
    | @loadQ t u' v hw hl ht hu' hv => simp only [qAt, kAt] at h1 h2; omega
    | @loadK t j a v hw hl ht hj ha hv =>
      have : (2 * (W.K k q c t + j) + a) % 3 = s := by simp only [kAt] at h1 h2; omega
      exact ⟨2 * (W.K k q c t + j) + a, v, ⟨this, hv, t, j, a, ht, hj, ha, rfl, rfl⟩, by rw [this]⟩
  · rintro N v l pl o o' y col row h b ⟨h0, h1, t, j, a, h2, h3, h4, h5, h6⟩ hd
    cases hd with
    | @loadQ t u' v' hw hl ht hu' hv => simp only [Prod.mk.injEq] at h6; omega
    | @loadK t' j' a' v' hw hl ht hj ha hv =>
      simp only [Prod.mk.injEq] at h6
      obtain ⟨h7, rfl, h8⟩ := h6
      obtain rfl : t = t' := by omega
      obtain rfl : a = a' := by omega
      obtain rfl : v = v' := by omega
      rw [← h5, h0]
  · intro l pl u' s' n o p hd ho h1 h2
    cases hd with
    | @scores t j u' i hw hl ht hj hu' hi =>
      have : 2 * (W.K k q c t + j) % 3 = s := by rcases ho with rfl | rfl <;> simp only [qAt, kAt] at h1 h2 <;> omega
      exact ⟨_, this, t, j, u', _, ht, hu', hi, .inl ⟨hj, rfl, rfl⟩⟩
  · intro l pl u' s' n acc p hd h1 h2
    cases hd with
    | @sums t j u' i acc hw hl ht h1' hj hu' hi =>
      have : (2 * (W.K k q c t + j) - 1) % 3 = s := by simp only [kAt] at h1 h2; omega
      exact ⟨_, this, t, j, u', _, ht, hu', hi, .inr ⟨h1', hj, rfl, rfl⟩⟩
  · intro p a h; exact ⟨_, h⟩
  · intro v a h; unfold Wd.Does at h; rw [ite_eq_right (by omega)] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h; exact ⟨_, _, _, _, _, _, _, h⟩
  · rfl
  · rintro N v N' v' pl ⟨h0, h1, t, j, a, h2, h3, h4, h5, rfl⟩ ⟨h0', h1', t', j', a', h2', h3', h4', h5', h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨h6, rfl, h7⟩ := h
    obtain rfl : t = t' := by omega
    omega

end

/-! ## In an execution -/

variable {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

inductive InT (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c : Nat) (fill : Nat → Nat → Place → Prop) (use : Nat → Place → Prop) (B p : Nat) : Nat → E → Prop
  | fill {t x i j op b b' i0 N v e} (hc : t.1.val = c) (hw : wp t = 14) (hl : ln t = (world runs c).lead 14) (hx : ∃ o' y col row h b0, x.act = .load (B + 16384 * v) o' y col row h b0) (hp : fill N v x.place) (hv : B + 16384 * v ≤ p ∧ p < B + 16384 * v + 16384)
      (K : Work k q runs P ts F' H t x i j op b b' i0 e) (hwr : b.op.writes = true) (ho : b.op.obj = false) (hf : sm c p ∈ b.fp) : InT k q runs P ts F' H c fill use B p (2 * N) e
  | use {t x i j op fp v b' i0 N e} (hc : t.1.val = c) (hw : wp t = 12) (hl : ln t = (world runs c).lead 12) (hx : (∃ u s n, x.act = .scores u s n) ∨ ∃ u s n acc, x.act = .sums u s n acc) (hp : use N x.place)
      (K : Work k q runs P ts F' H t x i j op ⟨fp, .read .weak (.feed .src) v⟩ b' i0 e) (hf : sm c p ∈ fp) (hs : ∀ l ∈ fp, ∃ p, l = sm c p) : InT k q runs P ts F' H c fill use B p (2 * N + 1) e

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t t' : Thread k} {i i' j j' k' m n p p' u r t0 t1 N N' B : Nat} {x x' : Item} {e e' i0 e0 a b w : E} {y y' : Ev Loc} {l : Loc} {wd wd' : Wd} {fill : Nat → Nat → Place → Prop} {use : Nat → Place → Prop}
include W

/-- An asynchronous access of shared memory of an operation of that proxy. -/
theorem async_unit {op : AsyncOp} {b : Access Loc E .unit} (h : H.ev e = .unit i0 b) (hi : H.ev i0 = .own t (t, i) j (.issue op)) (ho : op.asyncProxy = true) (hb : b.op.obj = false) (hl : ∀ l ∈ b.fp, ∃ p, l = sm c p) (hm : ∀ a, b.op.operand? ≠ some (.map a)) : H.proxy e = .async := by
  have h1 : b.fp.all (H.space · != .tmem) = true := List.all_eq_true.2 fun l h => by obtain ⟨p, rfl⟩ := hl l h; rw [show H.space (sm c p) = .shared from (W.home_sm c p).1]; rfl
  unfold Exec.proxy; rw [h]; simp only
  split
  · rename_i h1; exfalso
    cases ho : b.op.operand? with
    | none => simp [ho] at h1
    | some o => cases o <;> first | (simp [ho] at h1; done) | exact hm _ ho
  · simp only [hb, Bool.not_false, asyncOp, hi, Option.any_some, ho, h1, Bool.and_self, ↓reduceIte]

/-- The operation that an entry issues. -/
theorem op_of {op : AsyncOp} (D : Do k q runs P ts F' H t x i 0 (.issue op) i0) : ((∃ o o' y col row h b, x.act = .load o o' y col row h b) → op = .bulkMb) ∧ (((∃ u s n, x.act = .scores u s n) ∨ ∃ u s n acc, x.act = .sums u s n acc) → ∃ a, op = .mma a (128, 128)) := by
  obtain ⟨⟨r1, hs1⟩, hev⟩ := D
  obtain ⟨_, r2, h5, h6, j1, h7⟩ := W.V.of_own hev
  cases h5; rw [hs1.rec_] at h6; cases h6
  have hd := hs1.is; unfold Is at hd
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, _, _, _, _, _, hx⟩; rw [hx] at hd
    cases hd; rcases j1 with _ | j1 <;> simp at h7
    exact h7.symm
  · rintro (⟨_, _, _, hx⟩ | ⟨_, _, _, _, hx⟩) <;> rw [hx] at hd <;> cases hd <;> rcases j1 with _ | j1 <;> simp at h7 <;> exact ⟨_, h7.symm⟩

/-- What a load writes: bytes of the input, or zeros. -/
theorem fill_acc {op : AsyncOp} {b : Access Loc Nat .unit} {b' : Access Loc E .unit} (hc : t.1.val = c) (hx : ∃ o o' y col row h b0, x.act = .load o o' y col row h b0) (K : Work k q runs P ts F' H t x i j op b b' i0 e) (hwr : b.op.writes = true) (ho : b.op.obj = false) :
    (∀ l ∈ b'.fp, ∃ p, l = sm c p) ∧ b'.op.obj = false ∧ b'.op.reads = false ∧ (∀ a, b'.op.operand? ≠ some (.map a)) ∧ H.Data e ∧ ∃ n, H.wv e = .num n := by
  obtain ⟨o, o', y, col, row, h, b0, hx⟩ := hx
  have hA := K.acc; rw [hx] at hA
  have hev := K.ev
  cases hA with
  | loadR => cases hwr
  | loadS => cases ho
  | loadW hm =>
    obtain ⟨e', b1', b1, h1, h2, h3, h4, h5⟩ := K.copy _ rfl
    have hfp := K.fp
    obtain ⟨fp', op'⟩ := b'; simp only at h1 hfp; subst h1; subst hfp
    refine ⟨fun l hl => ?_, rfl, rfl, fun a => by simp [Op.operand?], .copy hev, ?_⟩
    · obtain ⟨p, rfl, -⟩ := mem_by.1 ((hm.whole l).1 (.inl hl)); exact ⟨p, by rw [hc]⟩
    · rw [hx] at h3
      cases h3 with
      | loadR hm' =>
        have hD := W.data K.issue.seen.choose_spec.came (by rw [hx]; rfl)
        have hop := h5 _ _ _ rfl
        obtain ⟨n, hn⟩ : ∃ n, H.rv e' = .num n := by
          refine (W.ha.wf.rv_wf e' (by simp [Exec.Reads, Exec.acc?, h2, hop, Op.reads])).number fun w l hrf => ?_
          have hl : l ∈ b1'.fp := by simpa [Exec.In, Exec.fp, h2] using (W.ha.wf.rf_wf _ _ _ hrf).2.2.2
          rw [h4] at hl
          obtain ⟨r, e1, y1, h6, h7, h8, h9, h10⟩ := hm'.source l hl
          have hD := W.data K.issue.seen.choose_spec.came (by rw [hx]; rfl)
          have hbd : h < q.heads ∧ b0 < q.batches := by
            have hrec := K.issue.seen.choose_spec.rec_
            rw [hx] at hD; generalize x.place = pl at hD
            cases hD with
            | loadQ _ _ ht => have hL := W.blk hrec ht; exact ⟨tileH_lt (L := (wld runs t).block k t.1 _) W.set, tileB_lt W.set hL⟩
            | loadK _ _ ht => have hL := W.blk hrec ht; exact ⟨tileH_lt (L := (wld runs t).block k t.1 _) W.set, tileB_lt W.set hL⟩
          obtain ⟨n, h11, -⟩ := W.in_reads ⟨y, r.toNat, h, b0, 2 * e1 + y1, by omega, hbd.1, hbd.2, by omega, by rw [← h10]; congr 1; omega⟩ hrf
          rw [h11]; rfl
        exact ⟨n, by simp [Exec.wv, hev, Exec.acc?, hn]⟩
  | loadZ hm hz =>
    have hop := K.write _ _ rfl
    have hfp := K.fp
    obtain ⟨fp', op'⟩ := b'; simp only at hop hfp; subst hop; subst hfp
    refine ⟨fun l hl => ?_, rfl, rfl, fun a => by simp [Op.operand?], .unit_write hev, 0, by simp [Exec.wv, hev, Exec.acc?]⟩
    obtain ⟨p, rfl, -⟩ := mem_by.1 ((hm.whole l).1 (.inr hl)); exact ⟨p, by rw [hc]⟩

theorem fill_lc {op : AsyncOp} {b : Access Loc Nat .unit} {b' : Access Loc E .unit} (hc : t.1.val = c) (hx : ∃ o o' y col row h b0, x.act = .load o o' y col row h b0) (K : Work k q runs P ts F' H t x i j op b b' i0 e) (hwr : b.op.writes = true) (ho : b.op.obj = false) (hf : sm c p ∈ b.fp) : Lc H c e ∧ H.proxy e = .async := by
  obtain ⟨h1, h2, -, h3, -⟩ := W.fill_acc hc hx K hwr ho
  exact ⟨W.lc_unit K.ev h1 (by rw [K.fp]; exact List.ne_nil_of_mem hf) h3, W.async_unit K.ev K.issue.ev (by rw [(W.op_of K.issue).1 hx]; rfl) h2 h1 h3⟩
theorem use_lc {op : AsyncOp} {fp : Fp} {v : Val} {b' : Access Loc E .unit} (hx : (∃ u s n, x.act = .scores u s n) ∨ ∃ u s n acc, x.act = .sums u s n acc) (K : Work k q runs P ts F' H t x i j op ⟨fp, .read .weak (.feed .src) v⟩ b' i0 e) (hf : sm c p ∈ fp) (hs : ∀ l ∈ fp, ∃ p, l = sm c p) : Lc H c e ∧ H.proxy e = .async := by
  have h3 : ∀ a, b'.op.operand? ≠ some (.map a) := fun a => by rw [K.read _ _ _ rfl]; simp [Op.operand?]
  have h1 : ∀ l ∈ b'.fp, ∃ p, l = sm c p := by rw [K.fp]; exact hs
  refine ⟨W.lc_unit K.ev h1 (by rw [K.fp]; exact List.ne_nil_of_mem hf) h3, W.async_unit K.ev K.issue.ev ?_ (by rw [K.read _ _ _ rfl]; rfl) h1 h3⟩
  obtain ⟨a, rfl⟩ := (W.op_of K.issue).2 hx; rfl

/-- What a signal is, behind the issue. -/
theorem sig_of (hh : Hits k q runs P ts F' H wd n m t x i e0 a) (hF : wd.isBar = false) (hx : (∃ o o' y col row h b0, x.act = .load o o' y col row h b0) ∨ ∃ o, x.act = .commit o) : ∃ op b, Do k q runs P ts F' H t x i 0 (.issue op) e0 ∧ H.ev a = .unit e0 b ∧ H.obj a = true ∧ ((∃ o, x.act = .commit o) → op = .commit) := by
  obtain ⟨y, D, h⟩ := hh.src
  rw [show wd.stA = 0 by unfold Wd.stA; rw [hF]; rfl] at D
  obtain ⟨h1, -, -, -⟩ := hit_obj hh
  obtain ⟨op, rfl, hop⟩ : ∃ op, y = .issue op ∧ ((∃ o, x.act = .commit o) → op = .commit) := by
    obtain ⟨⟨r1, hs1⟩, hev⟩ := D
    obtain ⟨_, r2, h5, h6, j1, h7⟩ := W.V.of_own hev
    cases h5; rw [hs1.rec_] at h6; cases h6
    have hd := hs1.is; unfold Is at hd
    rcases hx with ⟨_, _, _, _, _, _, _, hx⟩ | ⟨_, hx⟩ <;> rw [hx] at hd <;> cases hd <;> rcases j1 with _ | j1 <;> simp at h7 <;> subst h7
    · exact ⟨_, rfl, fun ⟨_, h⟩ => by rw [hx] at h; cases h⟩
    · exact ⟨_, rfl, fun _ => rfl⟩
  rcases h with rfl | ⟨-, h, -⟩
  · simp [Exec.obj, acc?, D.ev] at h1
  · obtain ⟨b, hb⟩ : ∃ b, H.ev a = .unit e0 b := by
      cases ha : H.ev a <;> simp [issueOf, ha] at h; subst h; exact ⟨_, rfl⟩
    exact ⟨op, b, D, hb, h1, hop⟩

theorem came_uniq (h : Came P ts F' t i x) (h' : Came P ts F' t i x') : x = x' := by
  have h1 := (W.lt_iff h h').not.1 (Nat.lt_irrefl i)
  have h2 := (W.lt_iff h' h).not.1 (Nat.lt_irrefl i)
  refine (W.one h h' ?_).2
  unfold Entry.lt at h1 h2
  simp only [Entry.place, Prod.mk.injEq]; omega

omit W in
theorem arr_at {w : Nat} {pl : Place} (hc : t.1.val = c) (hw : wp t = w) (hl : ln t = (world runs c).lead w) (h : Arrives_ k q c (world runs c) w ((world runs c).lead w) wd n m pl) : Arrives_ k q t.1 (wld runs t) (wp t) (ln t) wd n m pl := by subst hc; rw [hl, hw]; exact h
omit W in
theorem wait_at {w : Nat} {en : Entry} (hc : t.1.val = c) (hw : wp t = w) (hl : ln t = (world runs c).lead w) (h : Waits_ k q c (world runs c) w ((world runs c).lead w) wd m en) : Waits_ k q t.1 (wld runs t) (wp t) (ln t) wd m en := by subst hc; rw [hl, hw]; exact h

variable (S : Stg k q c (world runs c) wd wd' B fill use)
include S

/-- A stage's filling comes before its use, and all later ones. -/
theorem in_ahead (hO : wd'.isBar = false) (ha : InT k q runs P ts F' H c fill use B p (2 * N) a) (hb : InT k q runs P ts F' H c fill use B p (2 * N' + 1) b) (hle : N ≤ N') : H.Cause a b := by
  generalize h1 : 2 * N = κ at ha
  generalize h2 : 2 * N' + 1 = κ' at hb
  cases ha with
  | use => omega
  | @fill t x i j op b1 b1' i0 N1 v a hc hw hl hx hp hv K hwr ho hf =>
    cases hb with
    | fill => omega
    | @use t' x' i' j' op' fp v' b2' i0' N2 b hc' hw' hl' hx' hp' K' hf' hs' =>
      obtain rfl : N = N1 := by omega
      obtain rfl : N' = N2 := by omega
      obtain ⟨hv2, n, ha⟩ := S.told rfl hp
      obtain ⟨m, en, hwt, hlt, hnm⟩ := S.hear rfl hp hp' hle ha
      replace ha := arr_at hc hw hl ha
      replace hwt := wait_at hc' hw' hl' hwt
      obtain ⟨e1, hop⟩ := (W.op_of K'.issue).2 hx'
      subst hop
      obtain ⟨xa, ia, e0, s, hpa, hh, hpath⟩ := W.hear K'.issue (.inr ⟨hw', by simp [tcgen05, K'.issue.ev, AsyncOp.tcgen05, AsyncOp.committed], by rcases hx' with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> rw [h] <;> trivial⟩) hwt hlt hnm (Fin.ext (hc.trans hc'.symm)) ha
      obtain ⟨o1, y1, col1, row1, h1', b01, hx⟩ := hx
      have hx2 : ∃ o o' y col row h b0, x.act = .load o o' y col row h b0 := ⟨_, _, _, _, _, _, _, hx⟩
      obtain ⟨op1, bs, D1, hs1, hs2, -⟩ := W.sig_of hh S.isF (.inl (S.loads hh.does))
      obtain ⟨y0, D0, -⟩ := hh.src
      obtain ⟨rfl, rfl⟩ := W.one D1.seen.choose_spec.came K.issue.seen.choose_spec.came hpa
      have h0 : e0 = i0 := W.same_ev D1 K.issue rfl fun r h => by unfold Is at h; rw [hx] at h; cases h; exact ⟨_, rfl⟩
      subst h0
      have hcomp : H.CompletedBy a s := ⟨by simp [Exec.obj, acc?, K.ev, (W.fill_acc hc hx2 K hwr ho).2.1], .inl ⟨⟨e0, by simp [issueOf, K.ev], by simp [issueOf, hs1]⟩, hs2⟩⟩
      obtain ⟨l1, l2⟩ := W.fill_lc hc hx2 K hwr ho hf
      obtain ⟨l3, l4⟩ := W.use_lc hx' K' hf' hs'
      refine l1.same l3 (fun h => ?_) (l2.trans l4.symm) ((hcomp.reach.path hpath).path (W.unit_after K'.ev (by rw [K'.read _ _ _ rfl]; rfl)))
      subst h; have := K.ev.symm.trans K'.ev; injection this with h3 h4
      have := (W.fill_acc hc hx2 K hwr ho).2.2.1; rw [h4, K'.read _ _ _ rfl] at this; cases this
/-- What is used is done with before the stage's next filling. -/
theorem in_back (hO : wd'.isBar = false) (ha : InT k q runs P ts F' H c fill use B p (2 * N + 1) a) (hb : InT k q runs P ts F' H c fill use B p (2 * N') b) (hlt : N < N') : H.Cause a b := by
  generalize h1 : 2 * N + 1 = κ at ha
  generalize h2 : 2 * N' = κ' at hb
  cases hb with
  | use => omega
  | @fill t x i j op b1 b1' i0 N1 v b hc hw hl hx hp hv K hwr ho hf =>
    cases ha with
    | fill => omega
    | @use t' x' i' j' op' fp v' b2' i0' N2 a hc' hw' hl' hx' hp' K' hf' hs' =>
      obtain rfl : N' = N1 := by omega
      obtain rfl : N = N2 := by omega
      obtain ⟨n, m, pl1, en, ha, hlt1, hwt, hlt2, hnm⟩ := S.free rfl rfl hp' hp hlt
      replace ha := arr_at hc' hw' hl' ha
      replace hwt := wait_at hc hw hl hwt
      obtain ⟨e1, hop⟩ := (W.op_of K'.issue).2 hx'
      subst hop
      have hx2 : ∃ o o' y col row h b0, x.act = .load o o' y col row h b0 := by obtain ⟨_, _, _, _, _, _, h⟩ := hx; exact ⟨_, _, _, _, _, _, _, h⟩
      have hop2 := (W.op_of K.issue).1 hx2
      subst hop2
      obtain ⟨xa, ia, e0, s, hpa, hh, hpath⟩ := W.hear K.issue (.inl (by simp [tcgen05, K.issue.ev, AsyncOp.tcgen05, AsyncOp.committed])) hwt hlt2 hnm (Fin.ext (hc'.trans hc.symm)) ha
      obtain ⟨op1, bs, D1, hs1, hs2, hs3⟩ := W.sig_of hh hO (.inr (S.commits hh.does))
      obtain rfl := hs3 (S.commits hh.does)
      have hrd := K'.read _ _ _ rfl
      have hcomp : H.CompletedBy a s := ⟨by simp [Exec.obj, acc?, K'.ev, hrd, Op.obj], .inr ⟨i0', .mma e1 (128, 128), ⟨by simp [issueOf, K'.ev], by simp [asyncOp, K'.issue.ev]⟩, by
        unfold TrackedByArm; rw [hs1]; exact ⟨W.V.po K'.issue.ev D1.ev (.inl ((W.idx K'.issue D1).2 (Entry.lt_place.2 (by rw [hpa]; exact hlt1)))), .inl ⟨by simp [asyncOp, D1.ev], rfl⟩⟩⟩⟩
      obtain ⟨l1, l2⟩ := W.fill_lc hc hx2 K hwr ho hf
      obtain ⟨l3, l4⟩ := W.use_lc hx' K' hf' hs'
      refine l3.same l1 (fun h => ?_) (l4.trans l2.symm) ((hcomp.reach.path hpath).path (W.unit_after K.ev (W.fill_acc hc hx2 K hwr ho).2.1))
      subst h; have := K.ev.symm.trans K'.ev; injection this with h3 h4
      have := (W.fill_acc hc hx2 K hwr ho).2.2.1; rw [h4, hrd] at this; cases this

theorem in_again (ha : InT k q runs P ts F' H c fill use B p (2 * N) a) (hb : InT k q runs P ts F' H c fill use B p (2 * N') b) (hlt : N < N') : H.Cause a b := by
  generalize h1 : 2 * N = κ at ha
  generalize h2 : 2 * N' = κ' at hb
  cases ha with
  | use => omega
  | @fill t x i j op b1 b1' i0 N1 v a hc hw hl hx hp hv K hwr ho hf =>
    cases hb with
    | use => omega
    | @fill t' x' i' j' op' b2 b2' i0' N2 v' b hc' hw' hl' hx' hp' hv' K' hwr' ho' hf' =>
      obtain rfl : N = N1 := by omega
      obtain rfl : N' = N2 := by omega
      obtain ⟨hv2, n, ha⟩ := S.told rfl hp
      obtain ⟨m, en, hwt, hlt, hnm⟩ := S.again rfl hp hp' hlt ha
      replace ha := arr_at hc hw hl ha
      replace hwt := wait_at hc' hw' hl' hwt
      have hx2 : ∃ o o' y col row h b0, x.act = .load o o' y col row h b0 := by obtain ⟨_, _, _, _, _, _, h⟩ := hx; exact ⟨_, _, _, _, _, _, _, h⟩
      have hx2' : ∃ o o' y col row h b0, x'.act = .load o o' y col row h b0 := by obtain ⟨_, _, _, _, _, _, h⟩ := hx'; exact ⟨_, _, _, _, _, _, _, h⟩
      have hop2 := (W.op_of K'.issue).1 hx2'
      subst hop2
      obtain ⟨xa, ia, e0, s, hpa, hh, hpath⟩ := W.hear K'.issue (.inl (by simp [tcgen05, K'.issue.ev, AsyncOp.tcgen05, AsyncOp.committed])) hwt hlt hnm (Fin.ext (hc.trans hc'.symm)) ha
      obtain ⟨op1, bs, D1, hs1, hs2, -⟩ := W.sig_of hh S.isF (.inl (S.loads hh.does))
      obtain ⟨rfl, rfl⟩ := W.one D1.seen.choose_spec.came K.issue.seen.choose_spec.came hpa
      have h0 : e0 = i0 := W.same_ev D1 K.issue rfl fun r h => by unfold Is at h; obtain ⟨_, _, _, _, _, _, _, hx⟩ := hx2; rw [hx] at h; cases h; exact ⟨_, rfl⟩
      subst h0
      have hcomp : H.CompletedBy a s := ⟨by simp [Exec.obj, acc?, K.ev, (W.fill_acc hc hx2 K hwr ho).2.1], .inl ⟨⟨e0, by simp [issueOf, K.ev], by simp [issueOf, hs1]⟩, hs2⟩⟩
      obtain ⟨l1, l2⟩ := W.fill_lc hc hx2 K hwr ho hf
      obtain ⟨l3, l4⟩ := W.fill_lc hc' hx2' K' hwr' ho' hf'
      have hbase := (hcomp.reach.path hpath).path (W.unit_after K'.ev (W.fill_acc hc' hx2' K' hwr' ho').2.1)
      refine l1.same l3 (fun h => ?_) (l2.trans l4.symm) hbase
      subst h; have h5 := K.ev.symm.trans K'.ev; injection h5 with h3 h4; subst h3
      have h6 := K.issue.ev.symm.trans K'.issue.ev
      injection h6 with h7 h8; subst h7; injection h8 with _ h9; subst h9
      obtain rfl := W.came_uniq K.issue.seen.choose_spec.came K'.issue.seen.choose_spec.came
      exact absurd (S.det hp hp') (by omega)

omit S in
/-- What of a load's lies above the barriers is a filling. -/
theorem fill_is {op : AsyncOp} {b : Access Loc Nat .unit} {b' : Access Loc E .unit} (hx : ∃ o o' y col row h b0, x.act = .load o o' y col row h b0) (K : Work k q runs P ts F' H t x i j op b b' i0 e) (hf : sm c p ∈ b.fp) (hp : 68608 ≤ p) : b.op.writes = true ∧ b.op.obj = false := by
  obtain ⟨o, o', y, col, row, h, b0, hx⟩ := hx
  have hoff := W.sync_off K.issue.seen.choose_spec.came (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, hx⟩))))
  have hA := K.acc; rw [hx] at hA
  cases hA with
  | loadR hm =>
    obtain ⟨_, _, _, h⟩ := hm.source _ hf
    obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte h.2.2.2.2; rw [sm_eq] at h; cases h
  | loadS =>
    obtain ⟨p', h, h1, h2⟩ := mem_by.1 hf; rw [sm_eq, sm_eq] at h; cases h; omega
  | loadW => exact ⟨rfl, rfl⟩
  | loadZ => exact ⟨rfl, rfl⟩

theorem in_turns (hO : wd'.isBar = false) (hB : 68608 ≤ B) (hp : B ≤ p ∧ p < B + 32768) : Turns H c p (InT k q runs P ts F' H c fill use B p) := by
  have two {κ : Nat} {a : E} (h : InT k q runs P ts F' H c fill use B p κ a) : ∃ N, κ = 2 * N ∨ κ = 2 * N + 1 := by cases h <;> [exact ⟨_, .inl rfl⟩; exact ⟨_, .inr rfl⟩]
  have rd {t x i j op fp v b' i0} {e : E} (K : Work k q runs P ts F' H t x i j op ⟨fp, .read .weak (.feed .src) v⟩ b' i0 e) : H.ev e = .unit i0 ⟨fp, .read .weak (.feed .src) v⟩ := by
    have h1 := K.ev; have h2 := K.fp; have h3 := K.read _ _ _ rfl
    obtain ⟨fp', op'⟩ := b'; simp only at h2 h3; subst h2; subst h3; exact h1
  constructor
  · intro e hi hm hl
    rcases W.at_in hi hm hl (by omega) with ⟨t, x, i, j, op, b, b', i0, o, o', y, col, row, h', b0, hc, hx, hd, h, K, hwr, hf⟩ | ⟨t, x, i, j, op, b, b', i0, u, s, n, o, v, hc, hx, hd, ho, h, K, rfl⟩ | ⟨t, x, i, j, op, b, b', i0, u, s, n, acc, v, hc, hx, hd, h, K, rfl⟩
    · obtain ⟨hw, hln⟩ : wp t = 14 ∧ ln t = (world runs c).lead 14 := by rw [hx] at hd; generalize x.place = pl at hd; cases hd <;> exact ⟨‹_›, by simp only [*]⟩
      rw [hx, hw, hln] at hd
      obtain ⟨N, v, h3, rfl⟩ := S.at_ hd h hp
      exact ⟨_, .fill hc hw hln ⟨_, _, _, _, _, _, hx⟩ h3 h K hwr (W.fill_is ⟨_, _, _, _, _, _, _, hx⟩ K hf (by omega)).2 hf⟩
    · obtain ⟨hw, hln⟩ : wp t = 12 ∧ ln t = (world runs c).lead 12 := by rw [hx] at hd; generalize x.place = pl at hd; cases hd <;> exact ⟨‹_›, by simp only [*]⟩
      rw [hx, hw, hln] at hd
      obtain ⟨N, h3⟩ := S.keys hd ho h hp
      refine ⟨_, .use hc hw hln (.inl ⟨_, _, _, hx⟩) h3 K (by have := K.fp; simp only [Exec.In, Exec.fp, K.ev] at hl; rw [this] at hl; exact hl) fun l hl => ?_⟩
      unfold rowsOf at hl; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
      obtain ⟨r, hr, e, he, y, hy, h⟩ := hl; exact ⟨_, h.symm⟩
    · obtain ⟨hw, hln⟩ : wp t = 12 ∧ ln t = (world runs c).lead 12 := by rw [hx] at hd; generalize x.place = pl at hd; cases hd <;> exact ⟨‹_›, by simp only [*]⟩
      rw [hx, hw, hln] at hd
      obtain ⟨N, h3⟩ := S.vals hd h hp
      refine ⟨_, .use hc hw hln (.inr ⟨_, _, _, _, hx⟩) h3 K (by have := K.fp; simp only [Exec.In, Exec.fp, K.ev] at hl; rw [this] at hl; exact hl) fun l hl => ?_⟩
      unfold colsOf at hl; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hl
      obtain ⟨r, hr, e, he, y, hy, h⟩ := hl; exact ⟨_, h.symm⟩
  · rintro κ e (⟨-, -, -, -, -, -, K, -, -, hf⟩ | ⟨-, -, -, -, -, K, hf, -⟩)
    · simp only [Exec.In, Exec.fp, K.ev]; rw [K.fp]; exact hf
    · simp only [Exec.In, Exec.fp, K.ev]; rw [K.fp]; exact hf
  · rintro κ e (⟨-, -, -, -, -, -, K, -, -, hf⟩ | ⟨-, -, -, -, -, K, hf, -⟩) <;> · rintro ⟨_, _, h⟩; rw [K.ev] at h; cases h
  · rintro κ e (⟨hc, -, -, ⟨_, _, _, _, _, _, hx⟩, -, -, K, hwr, ho, -⟩ | ⟨hc, -, -, -, -, K, -, -⟩)
    · exact ⟨(W.fill_acc hc ⟨_, _, _, _, _, _, _, hx⟩ K hwr ho).2.2.2.2.1, by simp only [originCta, K.ev]; rw [W.V.cta_own K.issue.ev, hc]⟩
    · exact ⟨.unit_read (rd K), by simp only [originCta, K.ev]; rw [W.V.cta_own K.issue.ev, hc]⟩
  · rintro κ e (⟨hc, -, -, ⟨_, _, _, _, _, _, hx⟩, -, -, K, hwr, ho, -⟩ | ⟨hc, -, -, -, -, K, -, -⟩)
    · exact ⟨fun _ => by omega, fun h => by have := (W.fill_acc hc ⟨_, _, _, _, _, _, _, hx⟩ K hwr ho).2.2.1; simp [Exec.Reads, Exec.acc?, K.ev, this] at h⟩
    · exact ⟨fun h => by simp [Exec.Writes, Exec.acc?, rd K, Op.writes] at h, fun _ => by omega⟩
  · rintro κ e (⟨hc, -, -, ⟨_, _, _, _, _, _, hx⟩, -, -, K, hwr, ho, -⟩ | ⟨hc, -, -, -, -, K, -, -⟩) hw
    · exact (W.fill_acc hc ⟨_, _, _, _, _, _, _, hx⟩ K hwr ho).2.2.2.2.2
    · simp [Exec.Writes, Exec.acc?, rd K, Op.writes] at hw
  · intro κ κ' a b ha hb hlt hev
    obtain ⟨N, rfl | rfl⟩ := two ha <;> obtain ⟨N', rfl | rfl⟩ := two hb
    · exact W.in_again S ha hb (by omega)
    · exact W.in_ahead S hO ha hb (by omega)
    · exact W.in_back S hO ha hb (by omega)
    · omega
  · intro κ a b ha hb hev
    cases ha with
    | use => omega
    | @fill t x i j op b1 b1' i0 N1 v a hc hw hl hx hp hv K hwr ho hf =>
      generalize h2 : 2 * N1 = κ' at hb
      cases hb with
      | use => omega
      | @fill t' x' i' j' op' b2 b2' i0' N2 v' b hc' hw' hl' hx' hp' hv' K' hwr' ho' hf' =>
        obtain rfl : N1 = N2 := by omega
        obtain rfl : v = v' := by omega
        obtain rfl := thr_eq hc hc' (hw.trans hw'.symm) (hl.trans hl'.symm)
        have := W.same_ev K.issue K'.issue (S.one hp hp') fun r h => by unfold Is at h; obtain ⟨_, _, _, _, _, _, hx⟩ := hx; rw [hx] at h; cases h; exact ⟨_, rfl⟩
        subst this
        exact .inr ⟨_, by simp [issueOf, K.ev]; rfl, by simp [issueOf, K'.ev]⟩
  · intro κ e he hodd
    generalize h2 : κ = κ' at he
    cases he with
    | fill => omega
    | @use t' x' i' j' op' fp v' b2' i0' N e hc' hw' hl' hx' hp' K' hf' hs' =>
      obtain ⟨v, hv, hv1⟩ : ∃ v < 2, B + 16384 * v ≤ p ∧ p < B + 16384 * v + 16384 := ⟨(p - B) / 16384, by omega, by omega⟩
      obtain ⟨pl, hfl⟩ := S.src hv hp'
      obtain ⟨t, hc, hw, hl⟩ := W.set.thread (c := c) (w := 14) (l := (world runs c).lead 14) t' hc' (by omega) (W.lead_lt _ _)
      obtain ⟨-, n, ha⟩ := S.told rfl hfl
      obtain ⟨m, en, hwt, hlt, hnm⟩ := S.hear rfl hfl hp' le_rfl ha
      replace ha := arr_at hc hw hl ha
      replace hwt := wait_at hc' hw' hl' hwt
      obtain ⟨e1, hop⟩ := (W.op_of K'.issue).2 hx'
      subst hop
      obtain ⟨xa, ia, e0, s, rfl, hh, hpath⟩ := W.hear K'.issue (.inr ⟨hw', by simp [tcgen05, K'.issue.ev, AsyncOp.tcgen05, AsyncOp.committed], by rcases hx' with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> rw [h] <;> trivial⟩) hwt hlt hnm (Fin.ext (hc.trans hc'.symm)) ha
      obtain ⟨op1, bs, D1, hs1, hs2, -⟩ := W.sig_of hh S.isF (.inl (S.loads hh.does))
      obtain ⟨o, o', y, col, row, h, b0, hx⟩ := S.loads hh.does
      obtain rfl : o = B + 16384 * v := by
        have hD := W.data D1.seen.choose_spec.came (by rw [hx]; rfl)
        rw [wd_c hc, hx, hc, hl, hw] at hD
        exact S.off hfl hD
      obtain ⟨g, j1, op0, r, hs, h1, h2', h3⟩ : ∃ (g : Fp) (j1 : Nat) (op0 : Op Nat .unit) (r : Rec), Seen k q runs P ts F' t ia xa r ∧ (r.unit[0]?).bind (·[j1]?) = some ⟨g, op0⟩ ∧ sm c p ∈ g ∧ r.own[0]? = some [.issue op1] := by
        obtain ⟨r, hs⟩ := id D1.seen
        obtain ⟨_, r2, h5, h6, j1, h7⟩ := W.V.of_own D1.ev
        cases h5; rw [hs.rec_] at h6; cases h6
        have hd := hs.is; unfold Is at hd; rw [hx] at hd
        cases hd with
        | @load _ _ _ _ _ _ _ v1 u1 s1 g1 z1 hm =>
          rcases j1 with _ | j1 <;> simp at h7
          subst h7
          rcases (hm.whole (sm t.1 p)).2 (mem_by.2 ⟨p, rfl, hv1.1, hv1.2⟩) with h | h
          · exact ⟨g1, 1, _, _, hs, rfl, by rw [← hc]; exact h, rfl⟩
          · refine ⟨z1, 3, .write .weak 0, _, hs, ?_, by rw [← hc]; exact h, rfl⟩
            have : z1.isEmpty = false := by cases z1 <;> [cases h; rfl]
            simp [this]
      obtain ⟨e2, b2, hev2, hfp2, -⟩ := W.V.units D1.ev hs.rec_ h3 h1
      have hf2 : sm c p ∈ b2.fp := by rw [hfp2]; exact h2'
      rcases W.evu hev2 with ⟨t2, x2, i2, j2, op2, b3, K⟩ | ⟨h, -⟩
      swap; · obtain ⟨_, _, _, h⟩ := h _ hf2; rw [sm_eq] at h; cases h
      have h6 := K.issue.ev.symm.trans D1.ev
      injection h6 with h7 h8; subst h7; injection h8 with _ h9; subst h9
      obtain rfl := W.came_uniq K.issue.seen.choose_spec.came D1.seen.choose_spec.came
      have hf3 : sm c p ∈ b3.fp := by rw [← K.fp]; exact hf2
      obtain ⟨h4, h5⟩ := W.fill_is ⟨_, _, _, _, _, _, _, hx⟩ K hf3 (by omega)
      refine ⟨e2, 2 * N, rfl, .fill hc hw hl ⟨_, _, _, _, _, _, hx⟩ hfl hv1 K h4 h5 hf3, ?_⟩
      have := K.writes; simp only [Exec.Writes, Exec.acc?, hev2, Option.any_some]; rw [this, h4]
end Play
end Lachesis.FA4Causal

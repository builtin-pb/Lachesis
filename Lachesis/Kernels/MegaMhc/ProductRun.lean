import Kernels.MegaMhc.ProductText
import Kernels.MegaMhc.Loads
import Kernels.MegaMhc.Lanes
import Kernels.MegaMhc.Lines

/-! # The products of a split

`Ways.product_run`: over a split the matrix unit does `Product` for each row of the tile, of the new residuals that Post puts in Tensor Memory and the weights that are copied into shared memory, and the lanes that drain it load what it leaves. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

theorem num_part {n b i : Nat} : (Val.num n).part b i = some (bits n (b * i) b) := rfl
/-- A read of numbers is of a number, -/
theorem _root_.Lachesis.Exec.Admitted.number {I : Ids} {E : Type} {G : Exec I E} (ha : G.Admitted) {r : E} (rr : G.Reads r) (h : ∀ w l, G.rf w l r → ∃ m, G.wv w = .num m) : ∃ m, G.rv r = .num m :=
  (ha.wf.rv_wf r rr).number fun w l h' => by obtain ⟨m, hm⟩ := h w l h'; rw [hm]; rfl
/-- and has the parts that were written. -/
theorem _root_.Lachesis.Exec.Admitted.part {I : Ids} {E : Type} {G : Exec I E} (ha : G.Admitted) {w r : E} {l : I.Loc} (hrf : G.rf w l r) (hv : ∃ m, G.rv r = .num m) {b i k x : Nat} (hb : (G.space l).bits = b) (hi : (G.fp r)[i]? = some l) (hk : (G.fp w)[k]? = some l)
    (hx : (G.wv w).part b k = some x) : (G.rv r).part b i = some x := by
  obtain ⟨-, rr, -, -⟩ := ha.wf.rf_wf _ _ _ hrf
  obtain ⟨m, hm⟩ := hv
  subst hb
  rcases ha.wf.rv_wf r rr with ⟨ho, -⟩ | ⟨-, H⟩
  · rw [hm] at ho; cases ho
  · exact (H w l hrf).2 i k x hi hk hx

theorem byte_cl {S : Launches} {κ : Fin S.launches.length} (c r j : Nat) : (sid S).byte (cl ⟨S, κ⟩ c r j) = cl ⟨S, κ⟩ c r j := Launches.byte_own (by rintro _ _ ⟨⟩)
theorem rows_get {S : Launches} {κ : Fin S.launches.length} {c b n R i : Nat} (hR : R < 64) (hi : i < n) : ((rowsOf ⟨S, κ⟩ c 0 b n).map (sid S).byte)[n * R + i]? = some (cl ⟨S, κ⟩ c (rowAt R) (b + i)) := by
  have h1 : n * R + i < n * 64 := by have := Nat.mul_le_mul_left n (show R + 1 ≤ 64 by omega); rw [Nat.mul_succ] at this; omega
  have h2 : (n * R + i) / n = R := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
  have h3 : (n * R + i) % n = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  simp only [rowsOf, List.getElem?_map, List.getElem?_range h1, Option.map_some, h2, h3, Nat.zero_add, byte_cl]
theorem rows_mem {S : Launches} {κ : Fin S.launches.length} {c b n : Nat} {l : Loc} (h : l ∈ (rowsOf ⟨S, κ⟩ c 0 b n).map (sid S).byte) : ∃ R < 64, ∃ i < n, l = cl ⟨S, κ⟩ c (rowAt R) (b + i) := by
  obtain ⟨l', h1, rfl⟩ := List.mem_map.1 h
  obtain ⟨v, h2, rfl⟩ := List.mem_map.1 h1
  have h2 := List.mem_range.1 h2
  have hn : 0 < n := by rcases n with _ | n <;> omega
  exact ⟨v / n, (Nat.div_lt_iff_lt_mul hn).2 (by rwa [Nat.mul_comm] at h2), v % n, Nat.mod_lt _ hn, by rw [byte_cl, Nat.zero_add]⟩

namespace Ways
variable {S : Launches} {X : Run S} {W : Ways X} {κ : Fin S.launches.length} {t : Thread ⟨S, κ⟩} {j : Nat} {x : Tag × Spot} {it : Item} {q n o xo : Nat} {acc : Bool} {i0 e w : X.E}

/-- A read of a step's unit, as its event. -/
theorem read_unit {u : Threads S} {i : Nat} {r : Rec} {z : Ev Loc} (hi0 : X.H.ev i0 = .own u (u, i) 0 z) (hr : (X.all u)[i]? = some r) (hz : ownAt X.all u i 0 0 = some z) {j' : Nat} {fp : List Loc} {o : AsyncOperand} {v : Val}
    (hb : (r.unit[0]?).bind (·[j']?) = some ⟨fp, .read .weak (.feed o) v⟩) : ∃ a, X.From a u i ∧ X.H.Reads a ∧ ¬X.H.Writes a ∧ X.H.obj a = false ∧ X.H.fp a = fp.map (sid S).byte ∧ X.H.rv a = v := by
  obtain ⟨a, i1, b, e1, e2, name, e3⟩ := X.units hi0 hr (u := 0) hb hz
  obtain ⟨fp', op⟩ := b
  injection e3 with e3 e4
  dsimp only at e3; subst e3
  cases op <;> simp only [Op.mapR, reduceCtorEq] at e4
  cases e4
  exact ⟨a, .inr ⟨_, _, _, e1, e2⟩, by simp [Exec.Reads, Exec.acc?, e1, Op.reads], by simp [Exec.Writes, Exec.acc?, e1, Op.writes], by simp [Exec.obj, Exec.acc?, e1, Op.obj], Exec.fp_unit e1, by simp [Exec.rv, Exec.acc?, e1, Op.rv?]⟩

/-- **What a product reads and writes**: its reads `a` of A, `b` of the weights and `d` of D, unless it is the first, and the number that all of its writes are of. -/
structure Multiplies (W : Ways X) (t : Thread ⟨S, κ⟩) (j : Nat) (x : Tag × Spot) (it : Item) (q n o xo : Nat) (acc : Bool) (a b d : X.E) (V : Nat) : Prop where
  use : ∀ e ∈ if acc then [a, b, d] else [a, b], W.Use e ⟨κ, t⟩ j x it (.mma q n o xo acc) false ∧ X.H.Reads e ∧ X.H.obj e = false
  fpA : X.H.fp a = (rowsOf ⟨S, κ⟩ t.1 0 ((W.who ⟨κ, t⟩).base + 8 * n) 8).map (sid S).byte
  fpB : X.H.fp b = ((List.range 768).map fun v => sm ⟨S, κ⟩ t.1 (put .fn o (xo + 128 * (v / 32) + v % 32))).map (sid S).byte
  fpD : acc = true → X.H.fp d = (rowsOf ⟨S, κ⟩ t.1 0 ((W.who ⟨κ, t⟩).base + 128 + 24 * q) 24).map (sid S).byte
  wrote : ∀ w l i, W.Use w ⟨κ, t⟩ j x it (.mma q n o xo acc) true → X.H.In w (cl ⟨S, κ⟩ t.1 l i) → X.H.fp w = (rowsOf ⟨S, κ⟩ t.1 0 ((W.who ⟨κ, t⟩).base + 128 + 24 * q) 24).map (sid S).byte ∧ X.H.wv w = .num V
  sum : ∀ R < 64, ∀ M < 24, ∃ z < 2 ^ 32, (Val.num V).part 32 (24 * R + M) = some z ∧ ∀ (xs ys : Nat → Nat) (c : Nat), (∀ i < 8, (X.H.rv a).part 32 (8 * R + i) = some (xs i)) → (∀ i < 8, (X.H.rv b).part 32 (8 * M + i) = some (ys i)) →
    (acc = true → (X.H.rv d).part 32 (24 * R + M) = some c) → (acc = false → c = 0) →
      ∀ y, Numerics.dot core Numerics.blackwell [] [] ⟨(List.range 8).map xs, Numerics.operand_length⟩ ⟨(List.range 8).map ys, Numerics.operand_length⟩ c = some y → z = y

theorem multiplies (hL : X.Left ⟨κ, t⟩) (hx : W.tag ⟨κ, t⟩ j = some x) (he : x.1 ≠ .exit) (hit : it ∈ x.1.log.items) (hp : it.place = some (.mma q n o xo acc)) : ∃ a b d V, Multiplies W t j x it q n o xo acc a b d V := by
  obtain ⟨hi, I, hn, hh, -⟩ := W.did_item hL hx he hit
  have hwho := Who.at_of (W.fits ⟨κ, t⟩).w hx
  have ho : it.on = none := by unfold Item.place at hp; cases h : it.on <;> simp_all
  obtain ⟨u, V, hr, H⟩ := mma_rec (X.setup κ) (W.nums hx hwho) (I.at_ (W.coded ⟨κ, t⟩) hn ho) (by unfold Item.place at hp; simpa [ho] using hp)
  have hr' := (List.getElem?_eq_getElem hi).trans (congrArg some hr)
  have hz : ownAt X.all ⟨κ, t⟩ (W.base ⟨κ, t⟩ j + it.o) 0 0 = some (.issue (.mma ((W.who ⟨κ, t⟩).base + 128 + 24 * q) (64, 24) false)) := by simp [ownAt, hr']
  obtain ⟨i0, hi0⟩ := hh _ (Nat.lt_succ_self _) 0 0 _ hz
  obtain ⟨a, a1, a2, a3, a4, a5, a6⟩ := read_unit hi0 hr' hz (j' := 0) rfl
  obtain ⟨b, b1, b2, b3, b4, b5, b6⟩ := read_unit hi0 hr' hz (j' := 1) rfl
  have hd : ∃ d, acc = true → X.From d ⟨κ, t⟩ (W.base ⟨κ, t⟩ j + it.o) ∧ X.H.Reads d ∧ ¬X.H.Writes d ∧ X.H.obj d = false ∧ X.H.fp d = (rowsOf ⟨S, κ⟩ t.1 0 ((W.who ⟨κ, t⟩).base + 128 + 24 * q) 24).map (sid S).byte ∧ X.H.rv d = u 2 := by
    cases acc with
    | false => exact ⟨a, nofun⟩
    | true => obtain ⟨d, h⟩ := read_unit hi0 hr' hz (j' := 2) rfl; exact ⟨d, fun _ => h⟩
  obtain ⟨d, hd⟩ := hd
  have U : ∀ {e}, X.From e ⟨κ, t⟩ (W.base ⟨κ, t⟩ j + it.o) → ¬X.H.Writes e → W.Use e ⟨κ, t⟩ j x it (.mma q n o xo acc) false := fun h h' => ⟨hx, hwho, hit, hp, h, by simp [h']⟩
  refine ⟨a, b, d, V, ⟨?_, a5, b5, fun h => (hd h).2.2.2.2.1, fun w l i Uw lw => ?_, fun R hR M hM => ?_⟩⟩
  · cases acc with
    | false => simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false]; rintro e (rfl | rfl) <;> [exact ⟨U a1 a3, a2, a4⟩; exact ⟨U b1 b3, b2, b4⟩]
    | true =>
      obtain ⟨d1, d2, d3, d4, -⟩ := hd rfl
      simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false]; rintro e (rfl | rfl | rfl) <;> [exact ⟨U a1 a3, a2, a4⟩; exact ⟨U b1 b3, b2, b4⟩; exact ⟨U d1 d3, d2, d4⟩]
  · obtain ⟨i1, b', e1, e2, -⟩ := Uw.unit rfl (.inr (Uw.writes.1 rfl)) lw (np_cl X rfl)
    obtain ⟨v, i, n', m, r, b0, z, name, h1, h2, h3, -, h5, -, -⟩ := Run.unit_pos e1
    rw [e2] at h3; cases h3
    obtain rfl := Option.some.inj (hr'.symm.trans h1)
    obtain ⟨us, h6, h7⟩ := Option.bind_eq_some_iff.1 h2
    have h6 := List.mem_of_getElem? h6
    have h7 := List.mem_of_getElem? h7
    simp only [List.mem_singleton] at h6; subst h6
    have ww := Uw.writes.1 rfl
    obtain ⟨fp', op⟩ := b'
    injection h5 with h5 h8
    dsimp only at h8
    have : fp' = rowsOf ⟨S, κ⟩ t.1 0 ((W.who ⟨κ, t⟩).base + 128 + 24 * q) 24 ∧ op.mapR name = (.write .weak V : Op Nat .unit).mapR (Name.unit (⟨κ, t⟩ : Threads S) (W.base ⟨κ, t⟩ j + it.o) n') := by
      cases acc <;> simp only [ite_true, ite_false, Bool.false_eq_true, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h7
      · rcases h7 with rfl | rfl | rfl
        · cases op <;> simp [Op.mapR] at h8; simp [Exec.Writes, Exec.acc?, e1, Op.writes] at ww
        · cases op <;> simp [Op.mapR] at h8; simp [Exec.Writes, Exec.acc?, e1, Op.writes] at ww
        · dsimp only at h5; exact ⟨h5, h8⟩
      · rcases h7 with rfl | rfl | rfl | rfl
        · cases op <;> simp [Op.mapR] at h8; simp [Exec.Writes, Exec.acc?, e1, Op.writes] at ww
        · cases op <;> simp [Op.mapR] at h8; simp [Exec.Writes, Exec.acc?, e1, Op.writes] at ww
        · cases op <;> simp [Op.mapR] at h8; simp [Exec.Writes, Exec.acc?, e1, Op.writes] at ww
        · dsimp only at h5; exact ⟨h5, h8⟩
    obtain ⟨h9, this⟩ := this
    cases op <;> simp only [Op.mapR, reduceCtorEq] at this
    cases this
    exact ⟨(Exec.fp_unit e1).trans (congrArg (·.map (sid S).byte) h9), by simp [Exec.wv, Exec.acc?, e1]⟩
  · obtain ⟨z, h1, h2, h3⟩ := H R hR M hM
    refine ⟨z, h1, h2, fun xs ys c g1 g2 g3 g4 => h3 xs ys c (by rwa [a6] at g1) (by rwa [b6] at g2) ?_⟩
    cases acc with
    | false => simp [g4 rfl]
    | true => have := g3 rfl; rw [(hd rfl).2.2.2.2.2] at this; simpa using this

/-- **What a product adds to**: the sums of the product before it. -/
theorem sum_before (B : W.Begun) {j' : Nat} {x' : Tag × Spot} {it' : Item} {k k' m m' s n' o' xo' : Nat} {acc' : Bool} {a b d a' b' d' : X.E} {V V' : Nat}
    (M : Multiplies W t j x it q n o xo acc a b d V) (hx : x.1 = .mulK true q k) (hj : j + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k)) (hm : m < 32) (hio : it.o = prodO m) (hacc : acc = true)
    (M' : Multiplies W t j' x' it' q n' o' xo' acc' a' b' d' V') (hx' : x'.1 = .mulK true q k') (hj' : j' + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k')) (hm' : m' < 32) (hio' : it'.o = prodO m') (hN : 32 * k + m = 32 * k' + m' + 1)
    {R C z : Nat} (hR : R < 64) (hC : C < 24) (hz : (Val.num V').part 32 (24 * R + C) = some z) : (X.H.rv d).part 32 (24 * R + C) = some z := by
  have fpD := M.fpD hacc
  have huse := M.use d (by simp [hacc])
  subst hacc
  obtain ⟨U, rd, od⟩ := huse
  have U' := (M'.use a' (by cases acc' <;> simp)).1
  have hok := W.tag_ok ⟨κ, t⟩ U.tag
  have hok' := W.tag_ok ⟨κ, t⟩ U'.tag
  have hk : k < 4 := by have h := U.who; unfold Who.At at h; rw [hx] at h; exact h.2.2.1
  have hk' : k' < 4 := by have h := U'.who; unfold Who.At at h; rw [hx'] at h; exact h.2.2.1
  have order : ∀ {j1 j2 k1 k2 m1 m2 : Nat} {x1 : Tag × Spot}, W.tag ⟨κ, t⟩ j1 = some x1 → x1.1 = .mulK true q k1 → j1 + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k1) → j2 + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k2) → m1 < 32 → m2 < 32 → 32 * k1 + m1 < 32 * k2 + m2 →
      W.base ⟨κ, t⟩ j1 + prodO m1 < W.base ⟨κ, t⟩ j2 + prodO m2 := fun {j1 j2 k1 k2 m1 m2 x1} h1 h2 h3 h4 h5 h6 h7 => by
    rcases Nat.lt_or_eq_of_le (show k1 ≤ k2 by omega) with h | rfl
    · have := W.base_lt ⟨κ, t⟩ h1 (show j1 < j2 by omega)
      have := (Tag.prods_eq (W.tag_ok ⟨κ, t⟩ h1) h2).2
      have := (prodO_in h5).2.2
      omega
    · obtain rfl : j1 = j2 := by omega
      have := (prodO_lt h5 h6).2 (by omega)
      omega
  -- the source of each cell is the product before
  have src : ∀ w l, X.H.rf w l d → W.Use w ⟨κ, t⟩ j' x' it' (.mma q n' o' xo' acc') true ∧ ∃ r c, l = cl ⟨S, κ⟩ t.1 r c := fun w l hrf => by
    obtain ⟨ww, -, lw, ld⟩ := X.ha.wf.rf_wf _ _ _ hrf
    obtain ⟨v, hv, z', hz', rfl⟩ := rows_mem (fpD ▸ (show l ∈ X.H.fp d from ld))
    refine ⟨?_, _, _, rfl⟩
    rw [show (W.who ⟨κ, t⟩).base + 128 + 24 * q + z' = (W.who ⟨κ, t⟩).base + (128 + 24 * q + z') by omega] at hrf lw
    obtain ⟨v', j2, x2, it2, p2, s2, k2, hv', U2, hx2, hp2, hj2, ⟨_, _, _, _, more, -, h, -⟩ | ⟨k3, n0, o3, xo3, hvt, h1, h2, h3, h4, h5⟩⟩ := sums_source B (by omega) U od hrf
    · cases h
    obtain rfl := hvt.symm
    rw [hx] at h1; injection h1 with _ h1 h6
    subst h6
    obtain rfl : s2 = s := by omega
    rw [← h1] at hx2
    have hw2 := U2.writes.1 rfl
    have hi2 : ¬X.H.IsInit w := by rintro ⟨_, _, h⟩; have := U2.thread; simp [Exec.thOf, h] at this
    obtain ⟨t4, j4, x4, it4, p4, wr4, -, U4, D4, -⟩ := W.cells_all hi2 (.inr hw2) lw
    obtain ⟨e1, rfl, rfl, rfl, rfl, rfl⟩ := U2.one U4
    cases e1
    have hp : ∃ q2 n2 o2 xo2 acc2, p2 = .mma q2 n2 o2 xo2 acc2 := by
      cases D4 with
      | mulA _ _ hp | mulD _ hp => exact ⟨_, _, _, _, _, hp⟩
      | alloc ht | free ht | store ht | load ht => rw [hx2] at ht; cases ht
    obtain ⟨q2, n2, o2, xo2, acc2, rfl⟩ := hp
    obtain ⟨m2, hm2, hio2, hp2'⟩ := Tag.prod_of (W.tag_ok ⟨κ, t⟩ U2.tag) hx2 U2.item U2.place
    have hk2 : k2 < 4 := by have h := U2.who; unfold Who.At at h; rw [hx2] at h; exact h.2.2.1
    have g1 : ¬32 * k + m ≤ 32 * k2 + m2 := fun h => by
      rcases Nat.lt_or_eq_of_le h with h | h
      · have := order U.tag hx hj hj2 hm hm2 h; omega
      · obtain rfl : k = k2 := by omega
        obtain rfl : m = m2 := by omega
        obtain rfl : j = j2 := by omega
        omega
    have g2 : ¬32 * k2 + m2 < 32 * k' + m' := fun h => by
      have g3 := order U2.tag hx2 hj2 hj' hm2 hm' h
      have g4 := order U'.tag hx' hj' hj hm' hm (by omega)
      have := h5 U' hx' (by omega)
      omega
    obtain rfl : k2 = k' := by omega
    obtain rfl : m2 = m' := by omega
    obtain rfl : j2 = j' := by omega
    obtain rfl := Option.some.inj (U2.tag.symm.trans U'.tag)
    obtain rfl := Tag.item_one hok' U2.item U'.item (hio2.trans hio'.symm)
    cases Option.some.inj (U2.place.symm.trans U'.place)
    exact U2
  have hnum := X.ha.number rd fun w l hrf => by
    obtain ⟨U2, r, c, rfl⟩ := src w l hrf
    exact ⟨_, (M'.wrote _ _ _ U2 (X.ha.wf.rf_wf _ _ _ hrf).2.2.1).2⟩
  have hi : (X.H.fp d)[24 * R + C]? = _ := (congrArg (·[24 * R + C]?) fpD).trans (rows_get hR hC)
  obtain ⟨w, hrf⟩ := X.ha.wf.rf_total d _ rd (List.mem_of_getElem? hi)
  obtain ⟨U2, -⟩ := src w _ hrf
  obtain ⟨h1, h2⟩ := M'.wrote _ _ _ U2 (X.ha.wf.rf_wf _ _ _ hrf).2.2.1
  exact X.ha.part hrf hnum (by rw [cell_space]; rfl) hi ((congrArg (·[24 * R + C]?) h1).trans (rows_get hR hC)) (by rw [h2]; exact hz)

/-- **What a store to Tensor Memory leaves.** -/
theorem cell_stored {v : Thread ⟨S, κ⟩} {m : Nat} {l i : Nat} (hall : X.Left ⟨κ, v⟩) (he : x.1 ≠ .exit) (U : W.Use w ⟨κ, v⟩ j x it (.tcSt m) true) (lw : X.H.In w (cl ⟨S, κ⟩ v.1 l i)) :
    ∃ z < 16, X.H.fp w = [cl ⟨S, κ⟩ v.1 l i] ∧ cellOf ⟨S, κ⟩ v (32 * ((W.who ⟨κ, v⟩).w % 4)) ((W.who ⟨κ, v⟩).base + 32 * m) z = cl ⟨S, κ⟩ v.1 l i ∧ X.H.wv w = .num ((it.args.getD (z + 1) (.lit 0)).eval (W.val ⟨κ, v⟩ j) % 2 ^ 32) := by
  obtain ⟨hi, I, hn, hh, -⟩ := W.did_item hall U.tag he U.item
  have hr := tcSt_rec (X.setup κ) (W.nums U.tag U.who) (I.at_ (W.coded ⟨κ, v⟩) hn U.bare) (by have := U.place; unfold Item.place at this; simpa [U.bare] using this)
  obtain ⟨i1, b', e1, e2, -⟩ := U.unit rfl (.inr (U.writes.1 rfl)) lw (np_cl X rfl)
  obtain ⟨v', i', n', m', r, b0, z, name, h1, h2, h3, -, h5, -, -⟩ := Run.unit_pos e1
  rw [e2] at h3; cases h3
  obtain rfl := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h1)
  obtain ⟨us, h6, h7⟩ := Option.bind_eq_some_iff.1 h2
  have h6 := List.mem_of_getElem? h6
  have h7 := List.mem_of_getElem? h7
  rw [hr, List.mem_singleton] at h6; subst h6
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h7
  obtain ⟨fp', op⟩ := b'
  injection h5 with h5 h8
  dsimp only at h5 h8
  subst h5
  cases op <;> simp only [Op.mapR, reduceCtorEq] at h8
  cases h8
  have hf : X.H.fp w = [cellOf ⟨S, κ⟩ v (32 * ((W.who ⟨κ, v⟩).w % 4)) ((W.who ⟨κ, v⟩).base + 32 * m) z] := by rw [Exec.fp_unit e1, W.isW]; simp only [List.map_cons, List.map_nil, cellOf, byte_cl]
  have hl : cl ⟨S, κ⟩ v.1 l i = _ := List.mem_singleton.1 (hf ▸ (show _ ∈ X.H.fp w from lw))
  exact ⟨z, List.mem_range.1 hz, hf.trans (by rw [hl]), hl.symm, by simp [Exec.wv, Exec.acc?, e1]⟩

theorem cl_inj {c r i r' i' : Nat} (h : cl ⟨S, κ⟩ c r i = cl ⟨S, κ⟩ c r' i') : r = r' ∧ i = i' := by simpa [cl] using h

private theorem prodO_part : ((List.range 32).all fun m => (List.range 8).all fun r => !(Nat.blt (mIn r) (prodO m) && Nat.blt (prodO m) (mOut r)) || Nat.beq r (m / 4)) = true := by decide +kernel

private theorem cell_facts {k m e h : Nat} (hm : m < 32) (he : e < 8) (hh : h = 64 * k + 8 * (m / 4) + e) :
    (8 * (m % 16) + e) / 32 % 2 = h / 8 % 2 ∧ 2 * (m / 4 / 4) + (8 * (m % 16) + e) / 64 = turnAt h ∧ legAt h = k + 1 ∧ h / 2 % 4 = e / 2 ∧ h % 2 = e % 2 := by
  obtain ⟨b, r, hr, rfl⟩ : ∃ b r, r < 4 ∧ m = 4 * b + r := ⟨m / 4, m % 4, by omega, by omega⟩
  rw [show (4 * b + r) / 4 = b by omega] at hh ⊢
  have : (4 * b + r) % 16 = 4 * (b % 4) + r := by omega
  rw [this]
  unfold turnAt legAt
  have hb : b < 8 := by omega
  clear this hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> interval_cases b <;> omega
private theorem lane_facts {m e z L b : Nat} (he : e < 8) (hz : z < 16) (h : b + 32 * ((8 * (m % 16) + e) / 32) + (8 * (z / 4) + 2 * (L % 4) + z % 2) = b + (8 * (m % 16) + e)) : z / 4 = m % 4 ∧ L % 4 = e / 2 ∧ z % 2 = e % 2 := by
  obtain ⟨c, r, hr, hc⟩ : ∃ c r, r < 4 ∧ m % 16 = 4 * c + r := ⟨m % 16 / 4, m % 4, by omega, by omega⟩
  have hm : m % 4 = r := by omega
  rw [hm]; rw [hc] at h
  clear hc hm
  have : (8 * (4 * c + r) + e) / 32 = c := by omega
  rw [this] at h
  refine ⟨by omega, by omega, by omega⟩
private theorem row_facts {w l z R : Nat} (hl : l < 32) (h : 32 * (w % 4) + (l / 4 + 8 * (z % 4 / 2)) = 32 * (R / 16) + R % 16) : w % 4 = R / 16 ∧ l / 4 = R % 8 ∧ z % 4 / 2 = R % 16 / 8 := by omega

/-- **What a product reads of A**: for row `R` of the tile and position `e` of the product's eight, the word that Post's lane of the row and the position puts there. -/
theorem halves_read (B : W.Begun) (hall : ∀ u : Threads S, u.1 = κ → X.Left u) {k m s o' xo' : Nat} {a b d : X.E} {V : Nat} (M : Multiplies W t j x it q (m % 16) o' xo' acc a b d V) (hx : x.1 = .mulK true q k)
    (hj : j + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k)) (hm : m < 32) (hio : it.o = prodO m) {R e h : Nat} (hR : R < 64) (he : e < 8) (hh : h = 64 * k + 8 * (m / 4) + e) :
    let v := W.at_ κ t.1.val (4 * (h / 8 % 2) + 4 + R / 16) (laneAt (R % 16) h)
    (X.H.rv a).part 32 (8 * R + e) = some (((Tag.postK (h / 8 % 2) (W.who v).el (s % 2) k).log.tcPut (turnAt h) (1 + 4 * (m % 4) + 2 * (R % 16 / 8) + h % 2)).eval (W.val v (W.legOf v (6 * s + legAt h))) % 2 ^ 32) := by
  intro v0
  obtain ⟨Ua, ra, oa⟩ := M.use a (by cases acc <;> simp)
  have hk : k < 4 := by have h := Ua.who; unfold Who.At at h; rw [hx] at h; exact h.2.2.1
  have ia := ra.not_init
  -- where each cell is from
  have src : ∀ w l, X.H.rf w l a → ∃ R < 64, ∃ e < 8, l = cl ⟨S, κ⟩ t.1 (rowAt R) ((W.who ⟨κ, t⟩).base + (8 * (m % 16) + e)) ∧ ∃ (v : Thread ⟨S, κ⟩) (j2 : Nat) (x2 : Tag × Spot) (it2 : Item), v.1 = t.1 ∧ W.Use w ⟨κ, v⟩ j2 x2 it2 (.tcSt ((8 * (m % 16) + e) / 32)) true ∧ j2 + (W.who ⟨κ, v⟩).skip = 7 + (6 * s + 1 + k) ∧
      ∃ g el q', x2.1 = .postK g el q' k ∧ aIn g (2 * (m / 4 / 4) + (8 * (m % 16) + e) / 64) < it2.o ∧ it2.o < aWait g (2 * (m / 4 / 4) + (8 * (m % 16) + e) / 64) := fun w l hrf => by
    obtain ⟨ww, -, lw, la⟩ := X.ha.wf.rf_wf _ _ _ hrf
    obtain ⟨R, hR, e, he, rfl⟩ := rows_mem (M.fpA ▸ (show l ∈ X.H.fp a from la))
    rw [show (W.who ⟨κ, t⟩).base + 8 * (m % 16) + e = (W.who ⟨κ, t⟩).base + (8 * (m % 16) + e) by omega] at hrf lw la ⊢
    refine ⟨R, hR, e, he, rfl, ?_⟩
    obtain ⟨t4, j4, x4, it4, p4, wr4, hc, U4, D4, hits⟩ := W.cells_all ia (.inl ra) la
    obtain ⟨e1, rfl, rfl, rfl, rfl, rfl⟩ := Ua.one U4
    cases e1
    have be := Ua.bared B ia (.inl ra) la hc D4 hits
    obtain ⟨s', r, h1, ⟨h2, h3, h4⟩, v, j2, x2, it2, h5, h6, h7, g, el, q', h8, h9, h10⟩ := product_source B (by omega) Ua hx D4 hrf be
    obtain rfl : s' = s := by omega
    obtain rfl : r = m / 4 := by
      have T := List.all_eq_true.1 (List.all_eq_true.1 prodO_part m (List.mem_range.2 hm)) r (List.mem_range.2 h2)
      rw [hio] at h3 h4
      rw [Nat.blt_eq.mpr h3, Nat.blt_eq.mpr h4] at T
      exact Nat.eq_of_beq_eq_true T
    exact ⟨v, j2, x2, it2, h5, h6, h7, g, el, q', h8, h9, h10⟩
  have ne : ∀ {x2 : Tag × Spot} {g q' : Nat} {el : Bool}, x2.1 = .postK g el q' k → x2.1 ≠ .exit := fun h => by rw [h]; nofun
  have hnum := X.ha.number ra fun w l hrf => by
    obtain ⟨R, -, e, -, rfl, v, j2, x2, it2, h5, h6, h7, g, el, q', h8, -⟩ := src w l hrf
    obtain ⟨z, -, -, -, h⟩ := cell_stored (hall _ rfl) (ne h8) h6 (by rw [h5]; exact (X.ha.wf.rf_wf _ _ _ hrf).2.2.1)
    exact ⟨_, h⟩
  have hi : (X.H.fp a)[8 * R + e]? = _ := (congrArg (·[8 * R + e]?) M.fpA).trans (rows_get hR he)
  obtain ⟨w, hrf⟩ := X.ha.wf.rf_total a _ ra (List.mem_of_getElem? hi)
  obtain ⟨R', hR', e', he', hl, v, j2, x2, it2, hv, U2, hj2, g, el, q', hx2, ho1, ho2⟩ := src w _ hrf
  obtain ⟨h1, h2⟩ := cl_inj hl
  obtain rfl : R = R' := by unfold rowAt at h1; omega
  obtain rfl : e = e' := by omega
  clear hl h1 h2
  have lw := (X.ha.wf.rf_wf _ _ _ hrf).2.2.1
  have iw : ¬X.H.IsInit w := by rintro ⟨_, _, h⟩; have := U2.thread; simp [Exec.thOf, h] at this
  obtain ⟨z, hz, hf, hcell, hval⟩ := cell_stored (hall _ rfl) (ne hx2) U2 (by rw [hv]; exact lw)
  have hB := W.bases κ t v (Fin.ext (by rw [hv]))
  have hg : g < 2 ∧ (W.who ⟨κ, v⟩).w = 4 * g + 4 + (W.who ⟨κ, v⟩).w % 4 ∧ q' = s % 2 ∧ (8 * (m % 16) + e) / 32 % 2 = g ∧ el = (W.who ⟨κ, v⟩).el := by
    have h := U2.who
    unfold Who.At at h; rw [hx2] at h
    obtain ⟨w1, w2, w3, w6, -, s', -, w4, w5, -⟩ := h
    obtain rfl : s' = s := by omega
    refine ⟨by omega, by omega, w5, ?_, w6⟩
    obtain ⟨t4, j4, x4, it4, p4, wr4, hc, U4, D4, hits⟩ := W.cells_all iw (.inr (U2.writes.1 rfl)) lw
    obtain ⟨e1, rfl, rfl, rfl, e2, rfl⟩ := U2.one U4
    cases e1
    cases D4 with
    | store ht _ hp =>
      rw [hx2] at ht; cases ht
      rw [hp] at e2; injection e2 with e2; omega
    | mulA ht | mulD ht | alloc ht | free ht | load ht => rw [hx2] at ht; cases ht
  obtain ⟨hg2, hgw, rfl, hgm, rfl⟩ := hg
  unfold cellOf at hcell
  obtain ⟨h1, h2⟩ := cl_inj hcell
  rw [← W.isL ⟨κ, v⟩] at h1 h2
  have hL := (W.fits ⟨κ, v⟩).l
  unfold rowAt at h1
  have e1 := row_facts hL h1
  have e2 := lane_facts he hz (by rw [hB] at h2; exact h2.trans (Nat.add_assoc ..))
  obtain ⟨f1, e4, f3, f4, f5⟩ := cell_facts hm he hh
  have e3 : g = h / 8 % 2 := hgm.symm.trans f1
  have hv' : (W.who ⟨κ, v⟩).l = laneAt (R % 16) h := by unfold laneAt; rw [f4]; omega
  have hw' : (W.who ⟨κ, v⟩).w = 4 * (h / 8 % 2) + 4 + R / 16 := by rw [← e3, ← e1.1]; exact hgw
  have hzz : z + 1 = 1 + 4 * (m % 4) + 2 * (R % 16 / 8) + h % 2 := by rw [f5]; omega
  have hat := W.at_is κ (c := t.1.val) (by rw [← W.isB ⟨κ, t⟩]; exact (W.fits _).b) (hw' ▸ (W.fits ⟨κ, v⟩).w) (hv' ▸ hL)
  have ev : v0 = ⟨κ, v⟩ := who_one hat.1 (by rw [← W.isB, hat.2.1, hv]) (hat.2.2.1.trans hw'.symm) (hat.2.2.2.trans hv'.symm)
  have hleg : W.legOf v0 (6 * s + legAt h) = j2 := by unfold legOf; rw [ev, f3]; omega
  rw [hleg, ev]
  refine X.ha.part hrf hnum (k := 0) (by rw [cell_space]; rfl) hi (by rw [hf, hv]; simp [Nat.add_assoc]) ?_
  rw [hval, num_part]
  have := Tag.tcPut_eq (W.tag_ok ⟨κ, v⟩ U2.tag) hx2 U2.item U2.place (r := turnAt h) (by unfold turnAt; omega) (by rw [← e4]; exact ⟨ho1, ho2⟩) (z + 1)
  rw [← e3, ← hx2, ← hzz, this]
  simp [bits]

private theorem weight_facts {k m s d M e y : Nat} (hk : k < 4) (hm : m < 32) (hM : M < 24) (he : e < 8) (hy : y < 4) :
    let v := 32 * (m / 4 % 4) + 3072 * (m % 4) + 128 * M + (4 * e + y)
    v < 12288 ∧ v / 4 % 32 = 8 * (m / 4 % 4) + e ∧ v / 128 % 24 = M ∧ v / 3072 % 4 = m % 4 ∧ v % 4 = y ∧ 64 * k + 32 * (m / 16) + 256 * (d % 20) + (8 * (m / 4 % 4) + e) = 256 * (d % 20) + (64 * k + 8 * (m / 4) + e) ∧ 2 * (2 * s + k / 2) + 1 - 1 = 4 * s + 2 * (k / 2) := by
  obtain ⟨b, c, r, hb, hc, hr, rfl⟩ : ∃ b c r, b < 2 ∧ c < 4 ∧ r < 4 ∧ m = 16 * b + 4 * c + r := ⟨m / 16, m / 4 % 4, m % 4, by omega, by omega, by omega, by omega⟩
  rw [show (16 * b + 4 * c + r) / 4 % 4 = c by omega, show (16 * b + 4 * c + r) % 4 = r by omega, show (16 * b + 4 * c + r) / 16 = b by omega, show (16 * b + 4 * c + r) / 4 = 4 * b + c by omega]
  refine ⟨by omega, by omega, ?_, by omega, by omega, by omega, by omega⟩
  rw [show (32 * c + 3072 * r + 128 * M + (4 * e + y)) / 128 = 24 * r + M by omega]; omega

/-- **What a product reads of the weights**: the eight of output `M`, of the route and from the position that are the product's. -/
theorem weights_read (B : W.Begun) {k m s : Nat} {a b d : X.E} {V : Nat} (M : Multiplies W t j x it q (m % 16) (163840 + 24576 * (k % 2) + 12288 * (m / 16)) (32 * (m / 4 % 4) + 3072 * (m % 4)) acc a b d V) (hx : x.1 = .mulK true q k)
    (hj : j + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + k)) (hm : m < 32) (r : Nat) {C e : Nat} (hC : C < 24) (he : e < 8) :
    (X.H.rv b).part 32 (8 * C + e) = some ((input S.launches[κ].ℓ r).fn C (m % 4) (256 * ((t.1.val + 148 * s) % 20) + (64 * k + 8 * (m / 4) + e))) := by
  obtain ⟨Ub, rb, ob⟩ := M.use b (by cases acc <;> simp)
  have hk : k < 4 := by have h := Ub.who; unfold Who.At at h; rw [hx] at h; exact h.2.2.1
  have src : ∀ C < 24, ∀ e < 8, ∀ y < 4, ∀ w, X.H.rf w (sm ⟨S, κ⟩ t.1 (put .fn (163840 + 24576 * (k % 2) + 12288 * (m / 16)) (32 * (m / 4 % 4) + 3072 * (m % 4) + 128 * C + (4 * e + y)))) b →
      X.H.Puts w (sm ⟨S, κ⟩ t.1 (put .fn (163840 + 24576 * (k % 2) + 12288 * (m / 16)) (32 * (m / 4 % 4) + 3072 * (m % 4) + 128 * C + (4 * e + y)))) (Job.byteAt ⟨S, κ⟩ .fn (4 * ((4 * C + m % 4) * 5120 + (256 * ((t.1.val + 148 * s) % 20) + (64 * k + 8 * (m / 4) + e))) + y)) ∧ ∃ n, X.H.wv w = .num n := fun C hC e he y hy w hrf => by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := weight_facts (s := s) (d := t.1.val + 148 * s) hk hm hC he hy
    generalize hv : 32 * (m / 4 % 4) + 3072 * (m % 4) + 128 * C + (4 * e + y) = v at *
    have hin := put_in (b := .fn) (o := 163840 + 24576 * (k % 2) + 12288 * (m / 16)) (v := v) g1
    change _ ∧ _ < _ + 12288 at hin
    have hm16 : m / 16 < 2 := by omega
    have F := filled_byte B Ub nofun (by omega) hrf (i := 7 + s) (w := 1) (b := .fn) (o' := 163840 + 24576 * (k % 2) + 12288 * (m / 16)) (q := 226400 + 8 * (k % 2)) (v := v) (y := .wt k (m / 16)) (by
      rw [hx]
      simp only [rankOf]
      rw [show (j + (W.who ⟨κ, t⟩).skip - 7) / 6 = s by omega, g7]
      generalize put .fn _ v = z at *
      unfold copyAt
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      dsimp only
      rw [show (4 * s + 2 * (k / 2)) / 4 = s by omega, show (z - 163840) / 24576 = k % 2 by omega, show (z - 163840) % 24576 / 12288 = m / 16 by omega, show 2 * ((4 * s + 2 * (k / 2)) / 2 % 2) + k % 2 = k by omega]) (by decide) (by omega) rfl (by omega)
    refine ⟨?_, F.2⟩
    have F := F.1
    rw [show 7 + s - 7 = s by omega] at F
    simp only [Box.coords] at F
    rw [at_fn, g2, g3, g4, g5, g6, ite_eq_left (by omega)] at F
    simp only [Option.map_some, Option.getD_some] at F
    convert F using 2
    ring
  have at_ : ∀ C < 24, ∀ e < 8, ∀ y < 4, (X.H.fp b)[32 * C + (4 * e + y)]? = some (sm ⟨S, κ⟩ t.1 (put .fn (163840 + 24576 * (k % 2) + 12288 * (m / 16)) (32 * (m / 4 % 4) + 3072 * (m % 4) + 128 * C + (4 * e + y)))) := fun C hC e he y hy => by
    rw [M.fpB, List.getElem?_map, List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.map_some, show (32 * C + (4 * e + y)) / 32 = C by omega, show (32 * C + (4 * e + y)) % 32 = 4 * e + y by omega]
    exact congrArg some (byte_sm (k := ⟨S, κ⟩) ..)
  have hnum := X.ha.number rb fun w l hrf => by
    have lb : l ∈ X.H.fp b := (X.ha.wf.rf_wf _ _ _ hrf).2.2.2
    rw [M.fpB, List.map_map] at lb
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 lb
    have hv := List.mem_range.1 hv
    refine (src (v / 32) (by omega) (v % 32 / 4) (by omega) (v % 4) (by omega) w ?_).2
    rw [show 4 * (v % 32 / 4) + v % 4 = v % 32 by omega]
    rw [Function.comp, byte_sm (k := ⟨S, κ⟩)] at hrf; exact hrf
  have got : ∀ y < 4, X.H.Gets b _ _ := fun y hy => by
    obtain ⟨w, hrf⟩ := X.ha.wf.rf_total b _ rb (List.mem_of_getElem? (at_ C hC e he y hy))
    exact (src C hC e he y hy w hrf).1.gets X.ha hrf hnum (sm_bits X)
  obtain ⟨n, hn⟩ := hnum
  rw [hn]
  refine congrArg some (Job.word_bytes ⟨S, κ⟩ .fn _ (lt_of_lt_of_eq (Nat.mod_lt _ (Nat.two_pow_pos 32)) (by norm_num)) fun y hy => ?_)
  have := got y hy _ (at_ C hC e he y hy)
  rw [hn] at this
  rw [← Option.some.inj this, bits_byte, show bits n (32 * (8 * C + e)) 32 = n / 256 ^ (4 * (8 * C + e)) % 256 ^ 4 by unfold bits; rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_mul, show 8 * (4 * (8 * C + e)) = 32 * (8 * C + e) by ring],
    part_byte hy, show 4 * (8 * C + e) + y = 32 * C + (4 * e + y) by ring]

private theorem drain_facts {R C w l b q : Nat} (hR : R < 64) (hC : C < 24) (hw : w = 12 + R / 16) (hl : l = drainLane (R % 16) C) (n : Nat) (hn : n = if 16 ≤ C then 16 else 0) :
    let z := 4 * (C / 8 % 2) + 2 * (R % 16 / 8) + C % 2
    32 * (w % 4) + (l / 4 + 8 * (z % 4 / 2)) = rowAt R ∧ b + 128 + 24 * q + n + (8 * (z / 4) + 2 * (l % 4) + z % 2) = b + (128 + 24 * q + C) := by
  subst hn hw hl
  unfold drainLane rowAt
  constructor
  · omega
  · split <;> interval_cases C <;> omega

/-- **What a draining lane loads of D**: what the split's last product leaves. -/
theorem drain_loaded (B : W.Begun) (hL : ∀ u : Threads S, u.1 = κ → X.Left u) (hall : ∀ u i, X.Here u i) {v : Thread ⟨S, κ⟩} (hvt : v.1 = t.1) {j' q' s n' o' xo' : Nat} {x' : Tag × Spot} {it' : Item} {acc' w12 el hf last : Bool} {a b d : X.E} {V : Nat}
    (hx : W.tag ⟨κ, v⟩ j = some x) (ht : x.1 = .drain w12 el q' hf last) (hj : j + (W.who ⟨κ, v⟩).skip = 7 + s)
    (M : Multiplies W t j' x' it' (s % 2) n' o' xo' acc' a b d V) (hx' : x'.1 = .mulK true (s % 2) 3) (hj' : j' + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + 3)) (hio : it'.o = 735)
    {R C z : Nat} (hR : R < 64) (hC : C < 24) (hw : (W.who ⟨κ, v⟩).w = 12 + R / 16) (hl : (W.who ⟨κ, v⟩).l = drainLane (R % 16) C) (hz : (Val.num V).part 32 (24 * R + C) = some z) :
    W.val ⟨κ, v⟩ j (x.1.log.at (if C < 16 then 3597 else 3599) 0 (4 * (C / 8 % 2) + 2 * (R % 16 / 8) + C % 2)) = z := by
  have he : x.1 ≠ .exit := by rw [ht]; nofun
  have hwho := Who.at_of (W.fits ⟨κ, v⟩).w hx
  have hq : q' = s % 4 := by unfold Who.At at hwho; rw [ht] at hwho; obtain ⟨-, -, -, -, -, s', -, h1, h2, -⟩ := hwho; omega
  obtain ⟨it, hit, hp, hat⟩ := Tag.drain_loads (W.tag_ok ⟨κ, v⟩ hx) ht (decide (16 ≤ C))
  obtain ⟨hi, I, hn, hh, -⟩ := W.did_item (hL _ rfl) hx he hit
  have hon : it.on = none := by unfold Item.place at hp; cases h : it.on <;> simp_all
  obtain ⟨u, p, ho, hr, hregs⟩ := tcLd_rec (X.setup κ) (W.nums hx hwho) (I.at_ (W.coded ⟨κ, v⟩) hn hon) (by unfold Item.place at hp; simpa [hon] using hp) (W.no_fail hall hi)
  have hz4 : 4 * (C / 8 % 2) + 2 * (R % 16 / 8) + C % 2 < if (decide (16 ≤ C)) = true then 4 else 8 := by simp only [decide_eq_true_eq]; split <;> omega
  have facts := drain_facts (b := (W.who ⟨κ, v⟩).base) (q := q' % 2) hR hC hw hl (if (decide (16 ≤ C)) = true then 16 else 0) (by simp)
  rw [show (if C < 16 then 3597 else 3599) = if (decide (16 ≤ C)) = true then 3599 else 3597 by simp only [decide_eq_true_eq]; split <;> split <;> omega, hat]
  generalize 4 * (C / 8 % 2) + 2 * (R % 16 / 8) + C % 2 = y at *
  dsimp only at facts
  obtain ⟨dd, h1, h2⟩ := hregs y hz4
  have hr' := List.getElem?_eq_getElem hi
  have hz0 : ownAt X.all ⟨κ, v⟩ (W.base ⟨κ, v⟩ j + it.o) 0 0 = some (.issue .tcLd) := by simp [ownAt, hr', ho]
  obtain ⟨i0, hi0⟩ := hh _ (Nat.lt_succ_self _) 0 0 _ hz0
  obtain ⟨e, e1, e2, e3, e4, e5, e6⟩ := read_unit hi0 hr' hz0 (j' := y) (v := u y) (by rw [hr, List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, List.getElem?_range hz4]; rfl)
  have U : W.Use e ⟨κ, v⟩ j x it (.tcLd (q' % 2) (decide (16 ≤ C))) false := ⟨hx, hwho, hit, hp, e1, by simp [e3]⟩
  have hB := W.bases κ t v (Fin.ext (by rw [hvt]))
  have hfp : X.H.fp e = [cl ⟨S, κ⟩ v.1 (rowAt R) ((W.who ⟨κ, v⟩).base + (128 + 24 * (q' % 2) + C))] := by
    rw [e5, List.map_singleton]
    unfold cellOf
    rw [byte_cl, ← W.isL ⟨κ, v⟩, ← W.isW ⟨κ, v⟩, facts.1, facts.2]
  have src : ∀ w l, X.H.rf w l e → W.Use w ⟨κ, t⟩ j' x' it' (.mma (s % 2) n' o' xo' acc') true ∧ l = cl ⟨S, κ⟩ v.1 (rowAt R) ((W.who ⟨κ, v⟩).base + (128 + 24 * (q' % 2) + C)) := fun w l hrf => by
    obtain rfl : l = _ := List.mem_singleton.1 (hfp ▸ (show l ∈ X.H.fp e from (X.ha.wf.rf_wf _ _ _ hrf).2.2.2))
    refine ⟨?_, rfl⟩
    obtain ⟨v', j2, x2, it2, p2, s2, k2, hv', U2, hx2, hp2, hj2, ⟨_, _, _, _, more, -, -, h3, rfl, h5⟩ | ⟨k3, n0, o3, xo3, -, h1, -⟩⟩ := sums_source B (by omega) U e4 hrf
    · obtain rfl : s2 = s := by omega
      have Ua := (M.use a (by cases acc' <;> simp)).1
      have g1 := U2.who
      have g2 := Ua.who
      unfold Who.At at g1 g2; rw [hx2] at g1; rw [hx'] at g2
      have := maker_one (W := W) (u := ⟨κ, v'⟩) (u' := ⟨κ, t⟩) rfl (by rw [hv', hvt]) (g1.1.trans g2.1.symm) g1.2.1.symm g2.2.1.symm
      cases this
      obtain rfl : j2 = j' := by omega
      obtain rfl := Option.some.inj (U2.tag.symm.trans Ua.tag)
      obtain rfl := Tag.item_one (W.tag_ok ⟨κ, t⟩ U2.tag) U2.item Ua.item (h5.trans hio.symm)
      cases Option.some.inj (U2.place.symm.trans Ua.place)
      exact U2
    · rw [ht] at h1; cases h1
  have wrote : ∀ w l, X.H.rf w l e → _ := fun w l hrf => M.wrote w (rowAt R) ((W.who ⟨κ, v⟩).base + (128 + 24 * (q' % 2) + C)) (src w l hrf).1 (by rw [← hvt, ← (src w l hrf).2]; exact (X.ha.wf.rf_wf _ _ _ hrf).2.2.1)
  have hnum := X.ha.number e2 fun w l hrf => ⟨_, (wrote w l hrf).2⟩
  have hi0' : (X.H.fp e)[0]? = some _ := congrArg (·[0]?) hfp
  obtain ⟨w, hrf⟩ := X.ha.wf.rf_total e _ e2 (List.mem_of_getElem? hi0')
  obtain ⟨g1, g2⟩ := wrote w _ hrf
  have got := X.ha.part hrf hnum (b := 32) (k := 24 * R + C) (by rw [cell_space]; rfl) hi0' ((congrArg (·[24 * R + C]?) g1).trans ((rows_get hR hC).trans (by rw [hB, hvt, show q' % 2 = s % 2 by omega]; simp only [Nat.add_assoc]))) (by rw [g2]; exact hz)
  obtain ⟨n, hn'⟩ := hnum
  rw [hn'] at got
  unfold MegaMhc.told
  rw [W.val_told hx (o := it.o) (k := y) (d := dd) (n := (u y).loaded 4 (p y)) (by split at hz4 <;> omega) (by rw [I.pc]; exact h1) h2, ← e6, hn']
  simpa [Val.loaded, Val.part, bits] using got

private theorem turns_two {u : Who} (h : u.w = 2) : u.turns = 6 * u.splits := by unfold Who.turns; rw [h]; rfl
private theorem turns_drain {u : Who} (h : 12 ≤ u.w) (h' : u.w < 16) : u.turns = u.splits := by
  unfold Who.turns; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem cell_lt (ρ : Valuation) {g q k T r b u : Nat} {el : Bool} (hg : g < 2) (hq : q < 2) (hk : k < 4) (hT : T < 4) (hr : r < 4) (hb : b < 2) (hu : u < 2) : ((Tag.postK g el q k).log.tcPut T (1 + 4 * r + 2 * b + u)).eval ρ < 2 ^ 32 := by
  have H := block_ok g hg el q hq k hk
  simp only [blockOk, List.all_eq_true, Bool.and_eq_true, List.mem_range] at H
  have H := ((H b hb).1.1.1 T hT).1 r hr
  simp only [mixes, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨h1, h2⟩ := H.2
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
  · rw [Nat.add_zero, h1]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
  · rw [h2]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)

/-- **A split's products.** The matrix unit does `Product` for each row of the tile and each output, of the new residuals that Post puts in Tensor Memory and the host's weights, and what the draining lanes load is what it leaves. -/
theorem product_run (B : W.Begun) (hall : ∀ u i, X.Here u i) (h : ∀ u : Threads S, u.1 = κ → X.Left u) {d i j r0 : Nat} (hd : d < 20 * ((Job.rows ⟨S, κ⟩ + 63) / 64)) (hi : i < 64) (hj : j < 24) {b : RowOutput}
    (hb : ∀ r < 4, ∀ h < 256, postCell (warpLeg (d / 148 % 4) (W.lastAt κ d) (fun g p _ => W.elAt κ d (4 * g + 4 + p)) (h / 8 % 2) (i / 16)) (W.postAt κ d (h / 8 % 2) (i / 16)) r (i % 16) h = wide (b.residual r (256 * (d % 20) + h))) :
    Product (input S.launches[κ].ℓ r0) b (d % 20) j (W.productAt κ d i j) := by
  -- the lane of warp 2 that multiplies
  obtain ⟨c, s, hc, rfl⟩ : ∃ c s, c < 148 ∧ d = c + 148 * s := ⟨d % 148, d / 148, by omega, by omega⟩
  have hds : (c + 148 * s) / 148 = s := by omega
  have hdc : (c + 148 * s) % 148 = c := by omega
  obtain ⟨t, rfl, hw2, hel⟩ : ∃ t : Thread ⟨S, κ⟩, t.1.val = c ∧ (W.who ⟨κ, t⟩).w = 2 ∧ (W.who ⟨κ, t⟩).el = true := by
    obtain ⟨h1, h2, -⟩ := W.at_is κ hc (w := 0) (l := 0) (by omega) (by omega)
    generalize W.at_ κ c 0 0 = u at h1 h2
    obtain ⟨κ', t0⟩ := u
    obtain rfl : κ = κ' := h1.symm
    obtain ⟨⟨κ', t⟩, h3, h4, h5, h6⟩ := W.maker_there t0.1 (w := 2) (by omega)
    obtain rfl : κ = κ' := h3.symm
    exact ⟨t, h4.trans ((W.isB ⟨κ, t0⟩).symm.trans h2), h5, h6⟩
  have splits : ∀ v : Threads S, v.1 = κ → (W.who v).b = t.1.val → s < (W.who v).splits := fun v h1 h2 => by
    obtain ⟨κ', v⟩ := v
    obtain rfl : κ = κ' := h1.symm
    have h3 : (W.who ⟨κ, v⟩).rows = Job.rows ⟨S, κ⟩ := W.rows_eq _
    unfold Who.splits Who.tiles; rw [h2, h3]; omega
  -- its products
  have G : ∀ N < 128, ∃ (j' : Nat) (x : Tag × Spot) (it : Item) (a b' d' : X.E) (V : Nat),
      Multiplies W t j' x it (s % 2) (N % 32 % 16) (163840 + 24576 * (N / 32 % 2) + 12288 * (N % 32 / 16)) (32 * (N % 32 / 4 % 4) + 3072 * (N % 32 % 4)) (!(Nat.beq (N / 32) 0 && Nat.beq (N % 32) 0)) a b' d' V ∧
        x.1 = .mulK true (s % 2) (N / 32) ∧ j' + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + N / 32) ∧ it.o = prodO (N % 32) := fun N hN => by
    have hs := splits ⟨κ, t⟩ rfl (W.isB _)
    obtain ⟨h1, h2⟩ := W.legOf_tag ⟨κ, t⟩ (i := 6 * s + 1 + N / 32) (by rw [turns_two hw2]; omega)
    have h3 : ((W.who ⟨κ, t⟩).turn (6 * s + 1 + N / 32)).1 = .mulK true (s % 2) (N / 32) := by
      unfold Who.turn
      simp only [hw2, hel, show (6 * s + 1 + N / 32) % 6 = 1 + N / 32 by omega, show (6 * s + 1 + N / 32) / 6 = s by omega]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left trivial, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
    obtain ⟨it, h4, h5, h6⟩ := Tag.prod_item (W.tag_ok _ h2) h3 (m := N % 32) (by omega)
    obtain ⟨a, b', d', V, M⟩ := multiplies (W := W) (h _ rfl) h2 (by rw [h3]; nofun) h4 h6
    exact ⟨_, _, it, a, b', d', V, M, h3, h1, h5⟩
  have G' : ∀ N, ∃ (j' : Nat) (x : Tag × Spot) (it : Item) (a b' d' : X.E) (V : Nat), N < 128 →
      Multiplies W t j' x it (s % 2) (N % 32 % 16) (163840 + 24576 * (N / 32 % 2) + 12288 * (N % 32 / 16)) (32 * (N % 32 / 4 % 4) + 3072 * (N % 32 % 4)) (!(Nat.beq (N / 32) 0 && Nat.beq (N % 32) 0)) a b' d' V ∧
        x.1 = .mulK true (s % 2) (N / 32) ∧ j' + (W.who ⟨κ, t⟩).skip = 7 + (6 * s + 1 + N / 32) ∧ it.o = prodO (N % 32) := fun N => by
    by_cases hN : N < 128
    · obtain ⟨j', x, it, a, b', d', V, H⟩ := G N hN; exact ⟨j', x, it, a, b', d', V, fun _ => H⟩
    · obtain ⟨j', x, it, a, b', d', V, -⟩ := G 0 (by omega); exact ⟨j', x, it, a, b', d', V, fun h => (hN h).elim⟩
  choose J Y I A E D V M using G'
  refine ⟨fun N => if N = 0 then 0 else bits (V (N - 1)) (32 * (24 * i + j)) 32, rfl, ?_, fun N hN => ?_⟩
  · -- the lane that drains it
    obtain ⟨h1, h2, h3, h4⟩ := W.at_is κ hc (w := 12 + i / 16) (l := drainLane (i % 16) j) (by omega) (by unfold drainLane; omega)
    have hs := splits _ h1 h2
    obtain ⟨M1, M2, M3, M4⟩ := M 127 (by omega)
    obtain ⟨k1, k2⟩ := W.legOf_tag (W.at_ κ t.1.val (12 + i / 16) (drainLane (i % 16) j)) (i := s) (by rw [turns_drain (h3.symm ▸ by omega) (h3.symm ▸ by omega)]; exact hs)
    have hlast : W.lastAt κ (t.1.val + 148 * s) = (W.who (W.at_ κ t.1.val (12 + i / 16) (drainLane (i % 16) j))).last s := by
      obtain ⟨g1, g2, -⟩ := W.at_is κ hc (w := 3) (l := 0) (by omega) (by omega)
      unfold lastAt Who.last Who.splits Who.tiles
      rw [hds, hdc, g2, h2, W.rows_eq, W.rows_eq, g1, h1]
    have k3 : ((W.who (W.at_ κ t.1.val (12 + i / 16) (drainLane (i % 16) j))).turn s).1 = .drain (i / 16 == 0) (W.elAt κ (t.1.val + 148 * s) (12 + i / 16) (drainLane (i % 16) j)) (s % 4) (Nat.ble 16 (drainLane (i % 16) j)) (W.lastAt κ (t.1.val + 148 * s)) := by
      rw [hlast]
      unfold Who.turn elAt
      simp only [h3, h4, hdc]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      dsimp only
      congr 1
      rw [Bool.eq_iff_iff]; simp
    unfold productAt drainLoaded drainAt numAt
    rw [hds, hdc, Nat.one_mul, Nat.add_zero]
    unfold drainLeg
    rw [← k3]
    generalize W.at_ κ t.1.val (12 + i / 16) (drainLane (i % 16) j) = v at *
    obtain ⟨κ', v⟩ := v
    obtain rfl : κ = κ' := h1.symm
    exact (drain_loaded B h hall (Fin.ext ((W.isB _).symm.trans h2)) k2 k3 k1 M1 M2 M3 M4 hi hj h3 h4 num_part).symm
  · obtain ⟨M1, M2, M3, M4⟩ := M N hN
    obtain ⟨z, z1, z2, z3⟩ := M1.sum i hi j hj
    rw [num_part, Option.some.injEq] at z2
    dsimp only
    rw [ite_eq_right (Nat.succ_ne_zero N), Nat.add_sub_cancel, z2]
    refine ⟨z1, z3 _ _ _ (fun e he => ?_) (fun e he => ?_) (fun hacc => ?_) (fun hacc => ?_)⟩
    · have := halves_read B h M1 M2 M3 (by omega) M4 hi he (h := 8 * (N / 4) + e) (by omega)
      rw [this, Nat.add_assoc (256 * _), ← hb _ (by omega) _ (by omega)]
      have hleg : legAt (8 * (N / 4) + e) = N / 32 + 1 := by unfold legAt; omega
      unfold postCell postAt numAt elAt
      rw [hds, hdc]
      dsimp only [warpLeg, postLeg]
      unfold postTag
      rw [ite_eq_right (by omega), ite_eq_right (by omega), show s % 4 % 2 = s % 2 by omega, show legAt (8 * (N / 4) + e) - 1 = N / 32 by omega, show N % 32 % 4 = N % 4 by omega]
      exact congrArg some (Nat.mod_eq_of_lt (cell_lt _ (by omega) (by omega) (by omega) (Nat.mod_lt _ (by omega)) (by omega) (by omega) (by omega)))
    · rw [weights_read B M1 M2 M3 (by omega) r0 hj he, show N % 32 % 4 = N % 4 by omega, show 64 * (N / 32) + 8 * (N % 32 / 4) + e = 8 * (N / 4) + e by omega, Nat.add_assoc (256 * _)]
    · have h0 : N ≠ 0 := by rintro rfl; simp at hacc
      obtain ⟨M1', M2', M3', M4'⟩ := M (N - 1) (by omega)
      rw [ite_eq_right h0]
      exact sum_before B M1 M2 M3 (by omega) M4 hacc M1' M2' M3' (by omega) M4' (by omega) hi hj num_part
    · have h0 : N = 0 := by
        simp only [Bool.not_eq_false', Bool.and_eq_true, Nat.beq_eq] at hacc; omega
      rw [ite_eq_left h0]

#print axioms product_run
end Ways
end Lachesis.MegaMhc

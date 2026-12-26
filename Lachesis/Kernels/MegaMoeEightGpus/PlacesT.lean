import Kernels.MegaMoeEightGpus.Places5
import Kernels.MegaMoeEightGpus.OwnFull
import Kernels.MegaMoeEightGpus.FarewellCount
import Kernels.MegaMoeEightGpus.Halt

/-!
# Every row gets its place

Pull number `P` is warp `P / 4` (mod 148 blocks) of a block's in turn `P / 592`. A warp leaves the loop only when its number is past all rows, so once all warps are out each row has had its turn, and the lane elected in that turn has counted it (776). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
local notation "Nr" => rowsFor k C

theorem out_way : domOk 571 [(782, 1088)] = true ∧ line 571 = (some (423, true), .bra 782) ∧ look (bankAt 571) 423 = some (.binary (.setp .gt 32 false) (.var 106400) (.lit 47)) ∧ headOf 571 = 570 ∧ (cutOf 570).isSome = true := by decide +kernel
theorem add_way : soleOk 765 776 = true ∧ straightOk 765 776 = true ∧ together 765 = true ∧ sharedVar (ans 765 0) = true ∧ syncLs [777] = true ∧ flat 776 777 = true ∧ together 777 = true := by decide +kernel

namespace World
/-- A warp that is out of the loop has had a turn for each number below the last row's that is its own. -/
theorem out_turns (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 782 ≤ W.pc t i ∧ W.pc t i < 1088) : ∃ m < i, cum Nr 48 ≤ 4 * t.1.val + wp t + 592 * cnt (W.st t) 777 m := by
  obtain ⟨d, l1, l2, h1, h2⟩ := out_way
  have T := W.way t
  obtain ⟨m, m1, m2, m3⟩ := T.since_dom d hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) (show W.pc t i < tlen by unfold tlen; omega)
  have m2 : W.pc t m = 571 := m2
  have hm : m < (W.runs t).length := by omega
  have hpm := hp.mono m1.le
  refine ⟨m, m1, ?_⟩
  rw [← num_is S hm hpm (by omega)]
  have c := (took_br hm m2 l1 l2).1 fun h3 => by
    have h4 := m3 (m + 1) (by omega) m1
    rw [show (W.st t (m + 1)).pc = 571 + 1 from h3] at h4; cases h4
  obtain ⟨g1, g2⟩ := at_head W (q := 570) hm.le m2 (by decide) h1 (by decide)
  have g1 : W.pc t (m - 1) = 570 := g1
  have K := (scan_ok S (t := t) (i := m - 1) (by omega) (by rw [g1]; decide) (by rw [g1]; exact h2) (hpm.mono (by omega))).done g1
  have e1 : W.ρ t m 106400 = W.ρ t (m - 1) 106400 := g2 _ (.inl (by decide))
  have e2 : W.ρ t m 105889 = W.ρ t (m - 1) 105889 := g2 _ (.inl (by decide))
  rcases K with K | ⟨-, K⟩
  · have := K.exp.lt
    simp only [Term.eval, op_gt, e1] at c
    rw [ite_eq_right (by omega)] at c; exact absurd rfl c
  · rw [e2]; exact K

/-- **Once all lanes of warps 0 to 3 are past the pulls, every row of every expert has been counted**, in the turn that has its number. -/
theorem rows_added (S : Sums W) (F : ∀ t : Thread k, wp t < 4 → ∃ (e : W.E) (i j : Nat) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ W.H.tcgen05 e = false ∧ 782 ≤ W.pc t i ∧ W.pc t i < 1088) {e x : Nat} (he : e < 48) (hx : x < Nr e) :
    ∃ (u : Thread k) (iu : Nat), iu < (W.runs u).length ∧ W.Past u iu ∧ W.Done u iu ∧ W.pc u iu = 776 ∧ W.place u iu = Arith.spot Nr e x := by
  obtain ⟨P, hP⟩ : ∃ P, cum Nr e + x = P := ⟨_, rfl⟩
  have hP48 : P < cum Nr 48 := by
    have h1 := cum_succ Nr e
    have h2 := cum_mono Nr (show e + 1 ≤ 48 from he); omega
  obtain ⟨t, t1, t2, -⟩ := W.thread (P % 592 / 4) (P % 4) 0 (by omega) (by omega) (by decide)
  obtain ⟨a, i, j, y, h1, h2, h3⟩ := F t (by omega)
  have hi := ev_lt h1
  have hp := past_of h1
  obtain ⟨m, m1, m2⟩ := out_turns S hi hp h3
  have T := W.way t
  obtain ⟨n, n1, n2, n3⟩ := T.nth (K := 777) (n := P / 592) (i := m) (by omega)
  have n2 : W.pc t n = 777 := n2
  have hn : n < (W.runs t).length := by omega
  have num : W.ρ t n 105889 = P := by rw [num_is S hn (hp.mono (by omega)) (by omega)]; omega
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := add_way
  have h0 : 0 < cnt (W.st t) 765 n := by
    have := T.pot p765 (i := n) (by omega) (a := 1) (by rw [show (W.st t n).pc = 777 from n2]; decide) (by rw [show (W.st t n).pc = 777 from n2]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  obtain ⟨u, J, b1, b2, b3, b4, b5, b6, -⟩ := chosen a1 a2 (by decide) (by decide) a3 a4 a5 a6 p765 (β := 1) (by decide) h1 h2 (i' := n) (by omega) n2 h0
  refine ⟨u, J, b3, b4, b5, b2, ?_⟩
  obtain ⟨x', c1, c2, c3, -, c5⟩ := turn_place S b3 b4 (by omega)
  have b7 := b6 777 a7 (.inr (by decide))
  rw [num_is S b3 b4 (by omega), b7, b1.1, b1.2, ← num_is S hn (hp.mono (by omega)) (by omega), num, ← hP] at c3
  obtain ⟨rfl, rfl⟩ := cum_one hx c1 c3
  exact c5

/-! ## A tile's word when all rows are counted -/
theorem tile_bytes {m b : Nat} (hm : m < 640) (hb : b < 4) : ¬MegaMoeEightGpus.Shared (37632 + 4 * m + b) := Run.private_ (.inr (.inr (.inr (by omega))))
/-- While nobody is past the farewell the launch writes a tile's word only by its adds. -/
theorem only_adds (S : Sums W) (early : ∀ {e : W.E} {u : Thread k} {i j : Nat} {y : Ev Loc}, W.H.ev e = .own u (u, i) j y → ¬W.Aft u i) {m b : Nat} (hm : m < 640) (hb : b < 4) {w : W.E} (mw : W.Mine w) (hw : W.H.Writes w) (hl : W.H.In w (buf k (37632 + 4 * m + b))) : W.TileAdd m w := by
  obtain ⟨u, iu, j', x, L, hpc | hpc⟩ := tile_writer mw hw (lo := 37632) (hi := 40192) (p := 776) (by simp [tileTabs]) (o := 37632 + 4 * m + b) (by omega) hl
  · have h0 : W.AddAt (W.place u iu / 192) w u iu := ⟨hpc, rfl, _, _, L.ev⟩
    obtain ⟨-, f, -⟩ := adds' S ⟨u, iu, h0⟩
    have : (none, .heap k.r (37632 + 4 * m + b)) ∈ tileFp k (W.place u iu / 192) := by rw [← f]; exact hl
    obtain ⟨b', hb', e'⟩ := mem_word.1 this
    simp only [Prod.mk.injEq, Front.Loc.heap.injEq, true_and] at e'
    exact ⟨u, iu, hpc, by omega, _, _, L.ev⟩
  · exact absurd (aft_clear L.lt L.past ⟨(clear_in hpc).1, (clear_in hpc).2.1⟩) (early L.ev)

theorem adds_fin (S : Sums W) (m : Nat) : {a | W.TileAdd m a}.Finite := W.X.fin.subset fun a ha => by
  obtain ⟨-, -, u, iu, w, h1⟩ := adds' S ha
  exact not_init_own h1

/-- So the adds of a tile are all that its word counts. -/
theorem tile_counted (S : Sums W) (early : ∀ {e : W.E} {u : Thread k} {i j : Nat} {y : Ev Loc}, W.H.ev e = .own u (u, i) j y → ¬W.Aft u i) {m : Nat} (hm : m < 640) : W.H.CountedOver (tileFp k m) (adds_fin S m).toFinset where
  ne := word_ne (by decide)
  writes w l hw hl hin := by
    obtain ⟨b, hb, rfl⟩ := mem_word.1 hl
    have inA : ∀ a ∈ (adds_fin S m).toFinset, W.Mine a ∧ W.H.Writes a ∧ W.H.In a (buf k (37632 + 4 * m + b)) := fun a ha => by
      have ha := (adds_fin S m).mem_toFinset.1 ha
      obtain ⟨h1, h2, -⟩ := adds' S ha
      exact ⟨h1, Ch_writes S ha, by rw [Exec.In, h2]; exact mem_word.2 ⟨b, hb, rfl⟩⟩
    by_cases mw : W.Mine w
    · exact .inr (.inl ((adds_fin S m).mem_toFinset.2 (only_adds S early hm hb mw hw hin)))
    · rcases other_write (uses_all W) (tile_bytes hm hb) hw hin mw with h | h
      · exact .inl fun a ha => h a (inA a ha).1 (inA a ha).2.1 (inA a ha).2.2
      · exact .inr (.inr fun a ha => h a (inA a ha).1 (inA a ha).2.1 (inA a ha).2.2)
  rmw a ha := by
    have ha := (adds_fin S m).mem_toFinset.1 ha
    obtain ⟨-, h2, u, iu, w, h1⟩ := adds' S ha
    exact ⟨by simp [Exec.Reads, Exec.acc?, h1, Op.reads], Ch_writes S ha, h2, not_init_own h1⟩
  atomic a ha b hb := by
    obtain ⟨-, -, u, iu, w, h1⟩ := adds' S ((adds_fin S m).mem_toFinset.1 ha)
    obtain ⟨-, -, u', iu', w', h2⟩ := adds' S ((adds_fin S m).mem_toFinset.1 hb)
    exact (tile_strong h1 h2 rfl rfl).atomic
  uniform := ⟨8, fun l hl => Run.space_word l hl⟩

/-- **A tile's word ends at 192**, in a kernel whose lanes are all past the pulls and none past the farewell, if its last write is the launch's. -/
theorem rows_last (S : Sums W) (O : Opened W) (early : ∀ {e : W.E} {u : Thread k} {i j : Nat} {y : Ev Loc}, W.H.ev e = .own u (u, i) j y → ¬W.Aft u i)
    (F : ∀ t : Thread k, wp t < 4 → ∃ (e : W.E) (i j : Nat) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ W.H.tcgen05 e = false ∧ 782 ≤ W.pc t i ∧ W.pc t i < 1088)
    (M : ∀ {o : Nat} {w a : W.E}, ¬MegaMoeEightGpus.Shared o → W.LastW w (buf k o) → W.Mine a → W.H.Writes a → W.H.In a (buf k o) → W.Mine w) {e m : Nat} (he : e < 48) (hm : m < Arith.blk (Nr e)) :
    ∃ w, W.H.fp w = tileFp k (Arith.off Nr e + m) ∧ W.H.wv w = .num 192 ∧ ∀ w' l, l ∈ tileFp k (Arith.off Nr e + m) → W.LastW w' l → w' = w := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, Arith.off Nr e + m = b := ⟨_, rfl⟩
  rw [hb]
  have hb6 : b < 640 := by
    have h1 : Arith.off Nr (e + 1) = _ := Arith.off_succ _
    have := W.off_low (show e + 1 ≤ 48 from he); omega
  have hc := tile_counted S early hb6
  have hA : ∀ {a}, a ∈ (adds_fin S b).toFinset ↔ W.TileAdd b a := (adds_fin S b).mem_toFinset
  generalize (adds_fin S b).toFinset = A at hc hA
  have wid : ((tileFp k b).map fun l => (W.H.space l).bits).sum = 32 := by rw [width_sum (k := 8) fun l hl => Run.space_word l hl, word_length]
  -- what each add finds and leaves
  have step : ∀ a ∈ A, ∀ n, W.H.rv a = .num (n % 2 ^ 32) → W.H.wv a = .num ((n + W.amount a) % 2 ^ 32) := fun a ha n hn => by
    obtain ⟨-, -, u, iu, w, h1⟩ := adds' S (hA.1 ha)
    obtain rfl : w = _ := by simpa [Exec.rv, Exec.acc?, h1, Op.rv?, Op.mapR] using hn
    simp only [Exec.wv, h1, Exec.acc?, Op.mapR, Upd.eval, AtomOp.apply, op_add]
    simp [Nat.add_mod]
  have ins : ∀ a ∈ A, a ∉ A.filter (W.H.co · a) := fun a _ h => W.ha.wf.co_irrefl a (Finset.mem_filter.1 h).2
  have all := CountedOver.count W.ha hc (P := fun B v => v = .num ((∑ a ∈ B, W.amount a) % 2 ^ 32)) (fun B v h => ⟨_, h, by rw [wid]; exact Nat.mod_lt _ (by decide)⟩) (fun a ha h0 => by
    obtain ⟨h1, h2, u, iu, w, h3⟩ := adds' S (hA.1 ha)
    have h4 := stands_value (uses_all W) (o := 37632 + 4 * b) (n := 4) (v := 0) (fun c hc => by simpa using O.zeros (37632 + 4 * b + c) (by omega) (.inr (.inr (by omega))) 0 (by decide)) (fun c hc => tile_bytes hb6 hc) h1 (hc.rmw a ha).1 h2 fun w' l hrf mw => by
      obtain ⟨g1, -, g3, g4⟩ := W.ha.wf.rf_wf _ _ _ hrf
      rw [Exec.In, h2] at g4
      obtain ⟨c, hc', rfl⟩ := mem_word.1 g4
      exact h0 _ _ hrf (hA.2 (only_adds S early hb6 hc' mw g1 g3))
    rw [h4]; rfl) (fun a ha h => by rw [Finset.sum_insert (ins a ha), Nat.add_comm]; exact step a ha _ h)
  -- the rows
  have row : ∀ a ∈ A, ∃ u iu, W.AddAt b a u iu ∧ ∃ x' < Arith.tall (Nr e) m, W.place u iu = Arith.spot Nr e (m * Arith.per (Nr e) + x') ∧ W.amount a = Arith.adds (Nr e) (m * Arith.per (Nr e) + x') ∧ W.place u iu % 192 = x' := fun a ha => by
    obtain ⟨u, iu, h1⟩ := hA.1 ha
    obtain ⟨-, -, e', he', x', hx', g1, g2, -⟩ := tile_add S h1
    obtain ⟨s1, s2⟩ := Arith.spot_is (N := Nr) hx'
    have h2 := h1.2.1
    rw [g1, s1, ← hb] at h2
    obtain ⟨r1, r2⟩ := Arith.row_in hx'
    obtain ⟨rfl, h3⟩ := Arith.block_one r1 hm h2
    have h5 := Nat.div_add_mod' x' (Arith.per (Nr e'))
    rw [h3] at h5 r2
    exact ⟨u, iu, h1, x' % Arith.per (Nr e'), r2, by rw [h5]; exact g1, by rw [h5]; exact g2, by rw [g1, s2]⟩
  let f : W.E → Nat := fun a => if h : ∃ u iu, W.AddAt b a u iu then W.place h.choose h.choose_spec.choose % 192 else 0
  have fAt : ∀ {a u iu}, W.AddAt b a u iu → f a = W.place u iu % 192 := fun {a u iu} h1 => by
    have hex : ∃ u iu, W.AddAt b a u iu := ⟨u, iu, h1⟩
    obtain ⟨-, -, j1, y1, e1⟩ := h1
    obtain ⟨-, -, j2, y2, e2⟩ := hex.choose_spec.choose_spec
    have same : hex.choose = u ∧ hex.choose_spec.choose = iu := by rw [e1] at e2; cases e2; exact ⟨rfl, rfl⟩
    show (if h : ∃ u iu, W.AddAt b a u iu then W.place h.choose h.choose_spec.choose % 192 else 0) = _
    rw [dite_eq_left hex, same.2]
    rw [show hex.choose = u from same.1]
  have sum_ : ∑ a ∈ A, W.amount a = 192 := by
    rw [← Arith.adds_sum hm]
    refine Finset.sum_bij (fun a _ => f a) (fun a ha => ?_) (fun a ha a' ha' h => ?_) (fun x hx => ?_) (fun a ha => ?_)
    · obtain ⟨u, iu, h1, x', g1, -, -, g4⟩ := row a ha
      rw [fAt h1, g4]; exact Finset.mem_range.2 g1
    · obtain ⟨u, iu, h1, x, g1, g2, -, g4⟩ := row a ha
      obtain ⟨u', iu', h1', x', g1', g2', -, g4'⟩ := row a' ha'
      rw [fAt h1, fAt h1', g4, g4'] at h
      obtain ⟨l1, p1, -⟩ := tile_add S h1
      obtain ⟨l2, p2, -⟩ := tile_add S h1'
      obtain ⟨c1, c2⟩ := place_once S l1 l2 p1 p2 ⟨by rw [h1.1]; decide, by rw [h1.1]; decide⟩ ⟨by rw [h1'.1]; decide, by rw [h1'.1]; decide⟩ (by rw [g2, g2', h])
      obtain ⟨rfl, rfl⟩ := lone_one c1 (p := 776) (K := 765) (by decide) l1 l2 p1 p2 h1.1 h1'.1 c2
      exact add_one S h1 h1'
    · have hx := Finset.mem_range.1 hx
      have hN : m * Arith.per (Nr e) + x < Nr e := (Arith.row_of hx).1
      obtain ⟨u, iu, l1, p1, p2, p3, p4⟩ := rows_added S F he hN
      obtain ⟨_, -, -, -, v, hr⟩ := add_rec S l1 p1 p3
      obtain ⟨a, ha⟩ := there l1 p2 hr
      obtain ⟨s1, s2⟩ := Arith.spot_is (N := Nr) hN
      obtain ⟨-, t1, t2⟩ := Arith.row_of hx
      have h1 : W.AddAt b a u iu := ⟨p3, by rw [p4, s1, t1, hb], _, _, ha⟩
      exact ⟨a, hA.2 ⟨u, iu, h1⟩, by rw [fAt h1, p4, s2, t2]⟩
    · obtain ⟨u, iu, h1, x', -, -, g3, g4⟩ := row a ha
      rw [fAt h1, g4]; exact g3
  -- the last of them
  have ne : A.Nonempty := Finset.ne_empty_iff_nonempty.1 fun h => by rw [h] at sum_; cases sum_
  obtain ⟨w, hw, hmax⟩ := A.exists_max_image (fun a => (A.filter (W.H.co · a)).card) ne
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ hc.ne
  have over : ∀ {a l}, a ∈ A → l ∈ tileFp k b → W.H.In a l := fun ha hl => (hc.mem_fp ha).2 hl
  have last : ∀ a ∈ A, a ≠ w → W.H.co a w := fun a ha hne => by
    rcases W.ha.wf.co_total a w (hc.rmw a ha).2.1 (hc.rmw w hw).2.1 ⟨l0, over ha hl0, over hw hl0⟩ hne with h | h
    · exact h
    · have : A.filter (W.H.co · w) ⊂ A.filter (W.H.co · a) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun h' => ?_⟩
        · obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨x1, W.ha.wf.co_trans _ _ _ x2 h ⟨l0, over x1 hl0, over ha hl0⟩⟩
        · exact ins w hw (h' ▸ Finset.mem_filter.2 ⟨hw, h⟩)
      exact absurd (hmax a ha) (Nat.not_le.2 (Finset.card_lt_card this))
  have full : insert w (A.filter (W.H.co · w)) = A := by
    ext x
    rw [Finset.mem_insert, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun h => h ▸ hw) (·.1), fun h => (em (x = w)).imp_right fun h' => ⟨h, last x h h'⟩⟩
  refine ⟨w, (hc.rmw w hw).2.2.1, ?_, fun w' l hl h => ?_⟩
  · have h1 := step w hw _ (all w hw)
    rw [Nat.add_comm, ← Finset.sum_insert (ins w hw), full, sum_] at h1; exact h1
  · obtain ⟨c, hc', rfl⟩ := mem_word.1 hl
    obtain ⟨mw, -⟩ := adds' S (hA.1 hw)
    have m' := M (tile_bytes hb6 hc') h mw (hc.rmw w hw).2.1 (over hw hl)
    by_contra hne
    exact h.2.2 w (hc.rmw w hw).2.1 (over hw hl) (last w' (hA.2 (only_adds S early hb6 hc' m' h.1 h.2.1)) hne)
end World
end Lachesis.MegaMoeEightGpus

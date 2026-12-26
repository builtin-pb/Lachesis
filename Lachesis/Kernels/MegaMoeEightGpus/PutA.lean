import Kernels.MegaMoeEightGpus.PutH
import Kernels.MegaMoeEightGpus.PutM
import Kernels.MegaMoeEightGpus.Room
import Kernels.MegaMoeEightGpus.Tiles

/-! # Where a kernel writes in the buffers, whatever its threads were told

Every write at a byte of a rank's buffer is a store at a line of `siteL`, between the offsets that stand there and in the rank's own buffer where it says 1; or one of four copies, of a row or of a product, into the rank's own tensors (`World.put_site`). What the other parts need of it are looks at that table: `World.stores`, `World.write_head`, `World.tile_writer`. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- **Every line that stores in a buffer**: whose (1: the rank's own, 4: some rank's), and between which offsets. -/
def siteL : List (Nat × Nat × Nat × Nat) := putL ++ [(858, 1, 33536, 33920), (3273, 1, 128, 192), (5176, 1, 21009152, 21009196), (4055, 1, 378477312, 1977560000), (4589, 1, 378477312, 1977560000), (5141, 1, 378477312, 1977560000), (821, 1, 21009152, 21013472)] ++
  clears.map (fun (p, _, _, o, two) => (p, 1, o, o + bif two then 5120 else 2560)) ++ rowLs.map fun (p, _, _) => (p, 1, 21140224, 47682304)
theorem sites_room : (siteL.all fun x => Nat.ble x.2.2.2 At.size) = true := by decide +kernel

/-! ## The stores -/

/-- An address in an allocation is of its memory. -/
theorem Addr.alloc (h : Setup k C) {n m b a : Nat} {A : Alloc} (ha : Addr k n m b) (hA : k.ℓ.allocs[a]? = some A) (h1 : A.base ≤ n) (h2 : n < A.base + A.size) : m = k.g.memory a ∧ n = A.base + b := by
  obtain ⟨a', A', h3, h4, h5, h6⟩ := ha
  obtain rfl : a' = a := by
    by_contra hne
    rcases h.admits.apart a' a A' A h3 hA hne with h7 | h7 <;> omega
  obtain rfl := Option.some.inj (h3.symm.trans hA)
  exact ⟨h4.symm, h5⟩
theorem buffer_alloc (h : Setup k C) {q : Nat} (hq : q < 8) : ∃ A, k.ℓ.allocs[q]? = some A ∧ A.base = C.buffer k.r q ∧ A.size = At.size := by
  have ht := congrArg (·[q]?) h.host.tensors
  have hb := h.host.buffers q hq
  simp only [List.getElem?_map] at ht
  rw [List.getElem?_append_left (by simpa using hq), List.getElem?_replicate, ite_eq_left hq] at ht
  obtain ⟨B, hB, hs⟩ := Option.map_eq_some_iff.1 ht
  unfold base at hb
  rw [hB] at hb
  exact ⟨B, hB, hb, hs⟩
theorem Addr.same (h : Setup k C) {n q m b z : Nat} (hq : q < 8) (ha : Addr k n m b) (hn : n = C.buffer k.r q + z) (hz : z < At.size) : m = q ∧ b = z := by
  obtain ⟨A, hA, h1, h2⟩ := buffer_alloc h hq
  obtain ⟨h3, h4⟩ := ha.alloc h hA (by omega) (by omega)
  rw [h.host.memories q (by omega), ite_eq_left hq] at h3
  exact ⟨h3, by omega⟩

/-- **What a line that stores asks**: a place of the table, or one of the output. -/
theorem World.site_any {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : gwr (line (W.pc t i)).2 = true) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v : Nat} (hv : (W.st t i).val (env k t) y.1 = some v) :
    (∃ x ∈ siteL, x.1 = W.pc t i ∧ Site_ k C x.2.1 x.2.2.1 x.2.2.2 v y.2) ∨ y.2 = 16 ∧ ∃ m < 896 * k.rows, v = Arr.output.addr k.g + 16 * m := by
  have hw := List.all_eq_true.1 writers_all _ (List.mem_range.2 (W.nx (List.getElem?_eq_getElem hi)).lt)
  rw [show (W.st t i).pc = W.pc t i from rfl, hg] at hw
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hw
  rcases hw with hw | hw
  · obtain ⟨x, hx, h1⟩ := List.any_eq_true.1 hw
    have h1 := Nat.eq_of_beq_eq_true h1
    exact .inl ⟨x, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)), h1, put_at hi hp hx h1.symm hy hv⟩
  have hm : W.pc t i ∈ handL := by
    obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 hw
    rw [Nat.eq_of_beq_eq_true h2]; exact h1
  have by_ : ∀ {p b lo hi : Nat}, (p, b, lo, hi) ∈ siteL → W.pc t i = p → Site_ k C b lo hi v y.2 → ∃ x ∈ siteL, x.1 = W.pc t i ∧ Site_ k C x.2.1 x.2.2.1 x.2.2.2 v y.2 := fun h1 h2 h3 => ⟨_, h1, h2.symm, h3⟩
  simp only [handL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (((h | h | h | h | h | h | h | h) | h) | h) | h
  · exact .inl (by_ (by decide +kernel) h (site858 hi hp h hy hv))
  · exact absurd h (never873 hi hp)
  · exact .inl (by_ (by decide +kernel) h (site3273 hi hp h hy hv))
  · exact .inl (by_ (by decide +kernel) h (site_mid (u := 4047) hi hp (by rw [h]; decide) hy hv))
  · exact .inl (by_ (by decide +kernel) h (site_mid (u := 4581) hi hp (by rw [h]; decide) hy hv))
  · exact .inl (by_ (by decide +kernel) h (site_mid (u := 5133) hi hp (by rw [h]; decide) hy hv))
  · exact .inl (by_ (by decide +kernel) h (site5176 hi hp h hy hv))
  · obtain ⟨h1, b, h2, h3⟩ := slices_at hi hp h hy
    rw [hv] at h3
    exact .inl (by_ (lo := 21009152) (hi := 21013472) (b := 1) (by decide +kernel) h ⟨k.r, W.set.gpu, fun _ => rfl, 21009152 + 4 * b, by rw [Option.some.inj h3]; omega, by omega, by omega⟩)
  · obtain ⟨⟨p, u, c, o, two⟩, h1, h2⟩ := List.mem_map.1 h
    obtain rfl : p = W.pc t i := h2
    obtain ⟨h3, h4⟩ := clears_at hi hp h1 hy
    rw [hv] at h4
    refine .inl (by_ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, h1, rfl⟩))) rfl ⟨k.r, W.set.gpu, fun _ => rfl, o + (if two then 8 else 4) * (W.ρ t i u % 2 ^ 32 % 640), by rw [Option.some.inj h4]; omega, by omega, ?_⟩)
    have h5 : W.ρ t i u % 2 ^ 32 % 640 < 640 := Nat.mod_lt _ (by decide)
    rw [h3]
    generalize W.ρ t i u % 2 ^ 32 % 640 = z at h5 ⊢
    cases two <;> simp <;> omega
  · obtain ⟨⟨p, u, c⟩, h1, h2⟩ := List.mem_map.1 h
    obtain rfl : p = W.pc t i := h2
    obtain ⟨h3, e, he, q, hq, s, hs, h4⟩ := rows_at hi hp h hy
    rw [hv] at h4
    refine .inl (by_ (List.mem_append_right _ (List.mem_map.2 ⟨_, h1, rfl⟩)) rfl ⟨k.r, W.set.gpu, fun _ => rfl, At.slot e q s, Option.some.inj h4, ?_, ?_⟩)
    · unfold At.slot; omega
    · rw [h3]; unfold At.slot; omega
  · obtain ⟨a, m, h1, h2, h3, h4⟩ := outs_in hi hp (by simp only [outLs, List.mem_cons, List.not_mem_nil, or_false]; exact h) hy
    rw [hv] at h1
    exact .inr ⟨h2, m, h4, (Option.some.inj h1).trans h3⟩

/-! ## The copies -/

/-- What a copy through a map writes there lies in the map. -/
theorem rows_ext {m : Tmap} {bs : List (List Int)} {sh : Nat} {ps : List (Option Nat × Nat)} (h : m.rows bs sh = some ps) : ∀ p ∈ ps, ∀ g, p.1 = some g → m.base ≤ g ∧ g < m.base + m.extent := by
  unfold Tmap.rows at h
  obtain ⟨ls, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  intro p hp g hg
  obtain ⟨l, hl, hp⟩ := List.mem_flatten.1 hp
  obtain ⟨x, -, hx⟩ := mapM_mem h1 l hl
  exact tile_ext hx p hp g hg

def copyOk (p : Nat) (dst : Src Nat) (sz : Span Nat) (mb : Option (Src Nat)) (sw : Win) : Bool := mb.isNone && Nat.blt p 6503 && match sz with
  | .bytes n => Nat.beq p 757 && ((rd (bankAt 757) n).any fun t => sameT t (.lit 7168)) && (rd (bankAt 757) dst).any fun t => sameT t (.disp (.var (ans 751 0)) 64 0)
  | .tile _ => Nat.ble 3489 p && Nat.blt p 5189 && !glob sw && (rd (bankAt p) dst).any fun t => (mapT t).any fun v => Nat.beq v 144802
  | _ => false
theorem copies_ok : ((List.range len).all fun p => match line p with | (_, .cpBulk dw sw dst _ sz mb _ _) => !glob dw || copyOk p dst sz mb sw | _ => true) = true := by decide +kernel
theorem ring751 : (match raw 751 with | some t => (rngAt putG 751 [] t).any (·.le ⟨1, 391748352, 1272545024, 1, 0⟩) | none => false) = true := by decide +kernel
theorem dom751 : domOk 751 [(752, 760)] = true := by decide +kernel

/-- The place in the ring that a row goes to. -/
theorem World.ring_at {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 757) : ∃ z, W.ρ t i (ans 751 0) = C.buffer k.r k.r + z ∧ 391748352 ≤ z ∧ z + 7168 ≤ 1272552192 := by
  obtain ⟨j, h1, h2, h3⟩ := W.given_at (K := 751) dom751 (by decide) hi (by rw [hpc]; rfl) (by rw [hpc]; decide) (n := 0) (x := 584) (by decide +kernel) (by decide)
  have hj : j < (W.runs t).length := by omega
  have h4 := raw_in (T := putG) hj (hp.mono h1.le) h2 (by decide) (put_in hj.le (hp.mono h1.le)) ring751
  have h5 : W.ρ t (j + 1) (ans 751 0) = W.ρ t i (ans 751 0) := by
    rw [h3, ans_is W hj (by decide) (by rw [h2]; decide), h2]
    change ((Instr.dsts (line 751).2)[0]?.bind _).getD 0 = _
    rw [show (Instr.dsts (line 751).2)[0]? = some 584 by decide +kernel]; rfl
  rw [h5] at h4
  obtain ⟨q, -, h6, z, h7, h8, h9⟩ := site_of (n := 7168) (hi := 1272552192) (by decide) (.inl rfl) W.set h4
  exact ⟨z, by rw [h7, h6 rfl], h8, by omega⟩

/-- **The copies into a buffer**: a row at its place in the ring, or a tile of a first product; into the rank's own. -/
theorem World.copy_writes {e : W.E} {t : Thread k} {i m b : Nat} (hw : W.H.Writes e) (L : Copies W e m b t i) : m = k.r ∧ (391748352 ≤ b ∧ b < 1272552192 ∨ 325393152 ≤ b ∧ b < 378477312 ∨ 1493244672 ≤ b ∧ b < 1870732032) := by
  obtain ⟨dw, sw, dst, src, sz, mb, hl, vd, vs, hvd, hvs, h⟩ := L.at_
  rcases h with ⟨-, h, -⟩ | ⟨M, ps, hc, hM, h⟩
  · exact absurd hw h
  rcases h with ⟨-, hd, h⟩ | ⟨h, -⟩
  swap
  · exact absurd hw h
  have N := W.nx (List.getElem?_eq_getElem L.lt)
  have ok := List.all_eq_true.1 copies_ok _ (List.mem_range.2 N.lt)
  rw [show (W.st t i).pc = W.pc t i from rfl, hl] at ok
  simp only [hd, Bool.not_true, Bool.false_or, copyOk, Bool.and_eq_true, Option.isNone_iff_eq_none, blt_dec, decide_eq_true_eq] at ok
  obtain ⟨⟨rfl, hlt⟩, ok⟩ := ok
  simp only [ne_eq, not_true, or_false] at h
  obtain ⟨p, hp, ha⟩ := h
  have own_ : ∀ {z}, p.2 = C.buffer k.r k.r + z → z < At.size → m = k.r ∧ b = z := fun h1 h2 => ha.same W.set W.set.gpu h1 h2
  cases sz with
  | im2col cs os => cases ok
  | bytes n =>
    simp only [Bool.and_eq_true, beq_dec, decide_eq_true_eq] at ok
    obtain ⟨⟨hpc, h1⟩, h2⟩ := ok
    obtain ⟨t1, h3, h4⟩ := (Option.any_eq_true _ _).1 h1
    obtain ⟨t2, h5, h6⟩ := (Option.any_eq_true _ _).1 h2
    have e1 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 757 from hpc]; exact h3)
    have e2 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 757 from hpc]; exact h5)
    rw [sameT_eq h4] at e1
    rw [sameT_eq h6, hvd] at e2
    obtain ⟨z, h7, h8, h9⟩ := ring_at L.lt.le L.past hpc
    simp only [Env.copies] at hc
    obtain ⟨x, hx, hc⟩ := bind_iff.1 hc
    obtain ⟨_, -, hc⟩ := bind_iff.1 hc
    rw [e1] at hx
    cases hx; cases hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    have hj : j < 7168 := List.mem_range.1 hj
    have h64 := (buf_room W W.set.gpu).2.1
    have e2 : vd = C.buffer k.r k.r + z := by
      rw [Option.some.inj e2]
      simp only [Term.eval, h7]
      unfold At.size at h64
      change (C.buffer k.r k.r + z) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨h10, h11⟩ := own_ (z := z + j) (by rw [e2]; exact Nat.add_assoc ..) (by unfold At.size; omega)
    exact ⟨h10, .inl (by omega)⟩
  | tile bs =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', ble_dec, blt_dec, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ok
    have hs : sw ≠ .sp .global := by rintro rfl; cases h3
    obtain ⟨t1, h5, h6⟩ := (Option.any_eq_true _ _).1 h4
    obtain ⟨v, h7, h8⟩ := (Option.any_eq_true _ _).1 h6
    obtain rfl := Nat.eq_of_beq_eq_true h8
    have e1 := rd_ok N.win N.lt32 N.on.2 h5
    rw [hvd] at e1
    rw [ite_eq_right hs] at hM
    obtain ⟨h9, h10⟩ := mapT_ok h7 (W.ρ t i)
    have hv := (base_at L.lt.le L.past ⟨h1, h2⟩).2.2
    have h11 := h10 (by rcases hv with h | h <;> rw [h] <;> decide)
    rw [← Option.some.inj e1] at h9 h11
    obtain rfl | ⟨-, l, hl'⟩ := hM
    swap
    · exact absurd hl' (noglobal W.set h9 (by decide))
    simp only [Env.copies] at hc
    obtain ⟨cs, -, hc⟩ := bind_iff.1 hc
    obtain ⟨M, hM, hc⟩ := bind_iff.1 hc
    obtain ⟨_, -, hc⟩ := bind_iff.1 hc
    rw [ite_eq_right hs] at hc
    obtain ⟨_, -, hc⟩ := bind_iff.1 hc
    obtain ⟨qs, hq, hc⟩ := bind_iff.1 hc
    cases hc
    obtain ⟨⟨g, a⟩, h12, h13⟩ := List.mem_filterMap.1 hp
    obtain ⟨g', rfl, rfl⟩ := Option.map_eq_some_iff.1 h13
    obtain ⟨h14, h15⟩ := rows_ext hq _ h12 g' rfl
    have h17 : M = lineMap (C.buffer k.r k.r + At.sharedInner) 3072 17280 64 32 ∨ M = lineMap (C.buffer k.r k.r + At.inner) 3072 122880 64 32 := by
      rw [h11] at hM
      rcases hv with hv | hv <;> rw [hv] at hM
      · exact .inl (Option.some.inj (hM.symm.trans (W.set.tmap t (List.mem_of_getElem? (i := 13) rfl))))
      · exact .inr (Option.some.inj (hM.symm.trans (W.set.tmap t (List.mem_of_getElem? (i := 4) rfl))))
    have ext : ∀ x l s w, 0 < x → 0 < l → (lineMap w x l s 32).extent = x * l := fun x l s w hx hl => by
      simp only [Tmap.extent, lineMap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.head?_cons, Option.map_some, Option.getD_some]
      obtain ⟨x, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      obtain ⟨l, rfl⟩ : ∃ y, l = y + 1 := ⟨l - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    rcases h17 with rfl | rfl
    · rw [ext _ _ _ _ (by decide) (by decide)] at h15
      simp only [lineMap, At.sharedInner] at h14 h15
      obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le (show C.buffer k.r k.r ≤ g' by omega)
      obtain ⟨h18, rfl⟩ := own_ rfl (by unfold At.size; omega)
      exact ⟨h18, .inr (.inl (by omega))⟩
    · rw [ext _ _ _ _ (by decide) (by decide)] at h15
      simp only [lineMap, At.inner] at h14 h15
      obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le (show C.buffer k.r k.r ≤ g' by omega)
      obtain ⟨h18, rfl⟩ := own_ rfl (by unfold At.size; omega)
      exact ⟨h18, .inr (.inr (by omega))⟩

/-! ## Whoever writes in a buffer -/

/-- **Every write in a buffer**: a store at a line of the table, between its offsets, or a copy into the rank's own tensors. No premise about what the threads were told. -/
theorem World.put_site {e : W.E} (hm : W.Mine e) (hw : W.H.Writes e) {q o : Nat} (hq : q < 8) (hl : W.H.In e (bufOf q o)) :
    (∃ t i j a, Lands W e q o t i j a ∧ ∃ x ∈ siteL, x.1 = W.pc t i ∧ (x.2.1 = 1 → q = k.r) ∧ x.2.2.1 ≤ o ∧ o < x.2.2.2) ∨
      (∃ t i, Copies W e q o t i) ∧ q = k.r ∧ (391748352 ≤ o ∧ o < 1272552192 ∨ 325393152 ≤ o ∧ o < 378477312 ∨ 1493244672 ≤ o ∧ o < 1870732032) := by
  rcases lands hm (.inr hw) hl with ⟨t, i, j, a, L⟩ | ⟨t, i, L⟩
  · left
    obtain ⟨y, hy, v, j', hv, hj, ha⟩ := L.at_
    rcases site_any L.lt L.past (L.writes hw) hy hv with ⟨x, hx, h1, q', hq', h2, z, rfl, h3, h4⟩ | ⟨h1, m, h2, rfl⟩
    · have h5 := List.all_eq_true.1 sites_room x hx
      rw [ble_dec, decide_eq_true_eq] at h5
      obtain ⟨rfl, rfl⟩ := ha.same W.set hq' (Nat.add_assoc ..) (by omega)
      exact ⟨t, i, j, a, L, x, hx, h1, h2, by omega, by omega⟩
    · exfalso
      obtain ⟨B, hB, h3, h4, -⟩ := out_alloc W
      have h5 := (ha.alloc W.set hB (by omega) (by omega)).1
      rw [W.set.host.memories 8 (by decide)] at h5
      simp only [Nat.lt_irrefl, ite_false] at h5
      unfold MegaMoeEightGpus.own at h5; omega
  · exact .inr ⟨⟨t, i, L⟩, copy_writes hw L⟩

theorem shared_ok : (siteL.all fun x => (Nat.beq x.2.1 1 || [(20, 28), (128, 192), (17152, 20224), (33536, 33920), (21140224, 47682304), (1965103872, At.size)].any fun y => Nat.ble y.1 x.2.2.1 && Nat.ble x.2.2.2 y.2) && (Nat.ble x.2.2.2 At.token || Nat.ble At.sharedInner x.2.2.1)) = true := by decide +kernel
/-- **A kernel stores in another rank's buffer only where ranks share, and never where the writers do** (`Uses.stores`). -/
theorem World.stores {e : W.E} {q o : Nat} (hm : W.Mine e) (hw : W.H.Writes e) (hq : q < 8) (hl : W.H.In e (bufOf q o)) : (q = k.r ∨ Shared o) ∧ ¬(At.token ≤ o ∧ o < At.sharedInner) := by
  rcases put_site hm hw hq hl with ⟨t, i, j, a, -, x, hx, -, h1, h2, h3⟩ | ⟨-, h1, h2⟩
  · have h4 := List.all_eq_true.1 shared_ok x hx
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_dec, ble_dec, decide_eq_true_eq, List.any_cons, List.any_nil, Bool.or_false] at h4
    refine ⟨?_, by omega⟩
    rcases h4.1 with h | h
    · exact .inl (h1 h)
    · right; unfold Shared; omega
  · refine ⟨.inl h1, ?_⟩
    unfold At.token At.sharedInner; omega

/-! ## The head of a buffer -/

/-- The lines that come below byte 37,632 of a rank's buffer, whatever their threads were told, each with its range. -/
def headT : List (Nat × Nat × Nat) := [(1049, 0, 4), (1050, 0, 4), (5783, 4, 8), (5784, 4, 8), (1056, 16, 20), (1080, 16, 20), (1072, 20, 28), (1082, 20, 28),
  (808, 28, 64), (809, 28, 64), (810, 28, 64), (811, 28, 64), (812, 28, 64), (813, 28, 64), (814, 28, 64), (815, 28, 64), (1149, 28, 64), (1173, 28, 64), (2651, 28, 64), (2676, 28, 64), (2807, 28, 64), (2833, 28, 64), (2952, 28, 64), (2979, 28, 64), (3089, 28, 64), (3092, 28, 64), (3144, 28, 64), (3172, 28, 64),
  (3273, 128, 192), (5799, 128, 192), (5857, 128, 2 ^ 40), (332, 768, 7680), (368, 768, 7680), (405, 768, 7680), (791, 768, 7680), (794, 768, 7680), (797, 768, 7680),
  (355, 17152, 33536), (392, 17152, 33536), (429, 17152, 33536), (588, 17152, 33536), (981, 17152, 33536), (1041, 17152, 33536), (362, 33536, 33920), (399, 33536, 33920), (436, 33536, 33920), (491, 33536, 33920), (512, 33536, 33920), (2721, 33536, 33920), (2743, 33536, 33920), (858, 33536, 33920)]
/-- A thread's use of byte `o` of rank `q`'s buffer at one of these lines. -/
def World.HeadUse (W : World k C) (e : W.E) (q o : Nat) : Prop := ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev e = .own t (t, i) j (.acc b) ∧
    ∃ y ∈ gtaps (line (W.pc t i)).2, ∃ v j', (W.st t i).val (env k t) y.1 = some v ∧ j' < y.2 ∧ v + j' = C.buffer k.r q + o ∧ ∃ x ∈ headT, x.1 = W.pc t i ∧ x.2.1 ≤ o ∧ o < x.2.2
theorem headPuts_ok : (siteL.all fun x => Nat.ble 37632 x.2.2.1 || headT.any fun y => Nat.beq y.1 x.1 && Nat.ble y.2.1 x.2.2.1 && Nat.ble x.2.2.2 y.2.2) = true := by decide +kernel
/-- **Who writes at the head of a rank's buffer**, whatever was read. -/
theorem World.write_head {e : W.E} {q o : Nat} (hm : W.Mine e) (hw : W.H.Writes e) (hq : q < 8) (hl : W.H.In e (bufOf q o)) (ho : o < 37632) : HeadUse W e q o := by
  rcases put_site hm hw hq hl with ⟨t, i, j, a, L, x, hx, h1, -, h2, h3⟩ | ⟨-, -, h⟩
  · have h4 := List.all_eq_true.1 headPuts_ok x hx
    simp only [Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h4
    rcases h4 with h4 | h4
    · omega
    obtain ⟨z, hz, h5⟩ := List.any_eq_true.1 h4
    simp only [Bool.and_eq_true, beq_dec, ble_dec, decide_eq_true_eq] at h5
    obtain ⟨y, hy, v, j', hv, hj, ha⟩ := L.at_
    exact ⟨t, i, j, a, L.ev, y, hy, v, j', hv, hj, (ha.buffer W.set hq).1, z, hz, by omega, by omega, by omega⟩
  · omega

/-! ## The tiles' words -/

/-- The four tables of the tiles' words, and the line that writes each in a turn or a task. -/
def tileTabs : List (Nat × Nat × Nat) := [(37632, 40192, 776), (4231936, 4234496, 5186), (8426240, 8431360, 5183), (16814848, 16817408, 5205)]
theorem tiles_put : (tileTabs.all fun (lo, hi, p) => Nat.ble 37632 lo && Nat.ble hi 325393152 && siteL.all fun x => Nat.ble x.2.2.2 lo || Nat.ble hi x.2.2.1 || Nat.beq x.1 p || clears.any fun y => Nat.beq y.1 x.1) = true := by decide +kernel
/-- **Who writes a tile's words**: one line each, and the clears. -/
theorem World.tile_writer {e : W.E} (hm : W.Mine e) (hw : W.H.Writes e) {lo hi o p : Nat} (hx : (lo, hi, p) ∈ tileTabs) (h : lo ≤ o ∧ o < hi) (hl : W.H.In e (buf k o)) :
    ∃ t i j a, Lands W e k.r o t i j a ∧ (W.pc t i = p ∨ W.pc t i ∈ clears.map (·.1)) := by
  have h0 := List.all_eq_true.1 tiles_put _ hx
  simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h0
  rcases put_site hm hw W.set.gpu hl with ⟨t, i, j, a, L, x, hx, h1, -, h2, h3⟩ | ⟨-, -, h⟩
  · have h4 := List.all_eq_true.1 h0.2 x hx
    simp only [Bool.or_eq_true, beq_dec, ble_dec, decide_eq_true_eq] at h4
    refine ⟨t, i, j, a, L, ?_⟩
    rcases h4 with ((h4 | h4) | h4) | h4
    · omega
    · omega
    · exact .inl (h1.symm.trans h4)
    · obtain ⟨y, hy, h5⟩ := List.any_eq_true.1 h4
      exact .inr (List.mem_map.2 ⟨y, hy, (Nat.eq_of_beq_eq_true h5).trans h1⟩)
  · omega
end Lachesis.MegaMoeEightGpus

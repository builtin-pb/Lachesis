import Kernels.MegaMoeEightGpus.EpiZ
import Kernels.MegaMoeEightGpus.PoolK

/-! # The numbers between the products are in order

A loader's copy takes a slice of a tile when it has heard, by the slice's mark or by the tile's count, that the slice is written, and has fenced since; and each byte is written once. -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- **Which task's numbers a loader's copy takes.** -/
theorem take_num {kd b s r y kd' b' j R o : Nat} (hk : kd = 1 ∨ kd = 3 ∧ b < 11) (hb : b < 640) (hs : s < 24) (hr : r < 2) (hy : y < 192) (hk' : 1 ≤ kd' ∧ kd' ≤ 4) (hb' : b' < 640) (h11 : 3 ≤ kd' → b' < 11) (hR : R ≤ 192) (hj : j < 56) (hj' : kd' = 2 ∨ kd' = 4 → j < 24)
    (h : (∃ z < 64, o = midB kd b s r y z) ∨ ∃ z < 2, o = scaB kd b s r y z)
    (h' : (∃ z < R, ∃ x < 128, o = (rowsA kd').1 + (rowsA kd').2 * (192 * b' + z) + 128 * j + x) ∨ ∃ z < 256, ∃ x < 4, o = (rowsS kd').1 + 4 * ((rowsS kd').2.1 * j + 256 * b' + z) + x) : kd' = kd + 1 ∧ b' = b ∧ j = s := by
  have hsc := scr_lt hy
  obtain ⟨m1, m2⟩ := mid_span hk hb hs hr hy
  have k4 : kd' = 1 ∨ kd' = 2 ∨ kd' = 3 ∨ kd' = 4 := by omega
  have a1 : rowsA 1 = (391748352, 7168) := rfl
  have a2 : rowsA 2 = (1493244672, 3072) := rfl
  have a3 : rowsA 3 = (165449472, 7168) := rfl
  have a4 : rowsA 4 = (325393152, 3072) := rfl
  have s1 : rowsS 1 = (1272552192, 983040, 56) := rfl
  have s2 : rowsS 2 = (1870732032, 983040, 24) := rfl
  have s3 : rowsS 3 = (294427392, 138240, 56) := rfl
  have s4 : rowsS 4 = (378477312, 138240, 24) := rfl
  -- a slice's 128 bytes are two halves of 64, a word's four two of 2
  have rows : ∀ {A z z' x : Nat}, z < 64 → z' < 192 → x < 128 → j < 24 → A + 3072 * (192 * b + y) + (64 * (2 * s + r) + z) = A + 3072 * (192 * b' + z') + 128 * j + x → b' = b ∧ j = s := fun {A z z' x} h1 h2 h3 h4 h5 => by
    obtain ⟨g1, g2, -⟩ := num_mid (b' := b') (s' := j) (y' := z') (r' := x / 64) (z' := x % 64) hr (by omega) hs h4 hy h2 h1 (Nat.mod_lt _ (by decide)) (h5.trans (by omega))
    exact ⟨g1.symm, g2.symm⟩
  have words : ∀ {A G z z' x : Nat}, z < 2 → z' < 256 → x < 4 → (G = 983040 ∨ G = 138240 ∧ b < 11 ∧ b' < 11) → A + 4 * (G * s + 256 * b + scr y) + 2 * r + z = A + 4 * (G * j + 256 * b' + z') + x → b' = b ∧ j = s := fun {A G z z' x} h1 h2 h3 h4 h5 => by
    obtain ⟨g1, -⟩ := num_sca (X' := G * j + 256 * b' + z') (r' := x / 2) (z' := x % 2) hr (by omega) h1 (Nat.mod_lt _ (by decide)) (h5.trans (by omega))
    obtain ⟨g1, g2, -⟩ := num_word h4 hb hb' hsc h2 g1
    exact ⟨g1.symm, g2.symm⟩
  rcases hk with rfl | ⟨rfl, hb11⟩ <;> rcases h with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;> [have m := m1 hz; have m := m2 hz; have m := m1 hz; have m := m2 hz] <;>
    simp only [show (3 : Nat) = 1 ↔ False by decide, ite_true, ite_false] at m <;>
    rcases k4 with rfl | rfl | rfl | rfl <;> simp only [a1, a2, a3, a4, s1, s2, s3, s4, midB_1, midB_3, scaB_1, scaB_3] at h' m <;> rcases h' with ⟨z', h1, x, h2, h3⟩ | ⟨z', h1, x, h2, h3⟩ <;>
    first
    | exact ⟨rfl, rows hz (by omega) h2 (hj' (by decide)) h3⟩
    | exact ⟨rfl, words hz h1 h2 (.inl rfl) h3⟩
    | exact ⟨rfl, words hz h1 h2 (.inr ⟨rfl, hb11, h11 (by decide)⟩) h3⟩
    | (exfalso; clear rows words m1 m2; have := h11; omega)
theorem take_forms : ∀ p, p = 1413 ∨ p = 1417 → ∃ dst src bs mb, line p = (none, .cpBulk .cluster (.sp .global) dst src (.tile bs) mb none false) := by
  have h : ([1413, 1417].all fun p => match line p with | (none, .cpBulk .cluster (.sp .global) _ _ (.tile _) _ none false) => true | _ => false) = true := by decide +kernel
  intro p hp
  have := List.all_eq_true.1 h p (by simpa using hp)
  split at this
  · rename_i e; exact ⟨_, _, _, _, e⟩
  · cases this

/-- A loader's copy that has a byte of the rank's own buffer reads that buffer alone. -/
theorem take_dev {e i0 : W.E} {b : Access Loc W.E .unit} {t : Thread k} {i o : Nat} {c : AsyncOp} (ev : W.H.ev e = .unit i0 b) (ev0 : W.H.ev i0 = .own t (t, i) 0 (.issue c)) (hpc : W.pc t i = 1413 ∨ W.pc t i = 1417) (hop : ∃ v, b.op = .read .weak (.feed .src) v) (hl : W.H.In e (buf k o)) :
    Dev W e t i b ∧ W.H.address e = some (C.buffer k.r k.r) := by
  obtain ⟨dst, src, bs, mb, hln⟩ := take_forms _ hpc
  have me : W.Mine e := ⟨t, by simp [Exec.thOf, ev, ev0]⟩
  have hm : W.H.IsMemOp e := by obtain ⟨v, h⟩ := hop; obtain ⟨f, op⟩ := b; simp only at h; subst h; exact .inl (by simp [Exec.Reads, Exec.acc?, ev, Op.reads])
  rcases W.reaches me hm hl with ⟨t0, i1, j0, b0, rc0, st0, ev', -⟩ | ⟨t', i', i1, b', c', dst', src', sz, mb', ev', ev0', -, lt, hp, ln, shape, src_, all, fp⟩ | ⟨t', i', i1, b', c', q, un, rc, dst', src', sz, ev', ev0', -, hr, hu, hp, one, ln, shape, -, -⟩
  · rw [ev] at ev'; cases ev'
  · rw [ev] at ev'; cases ev'
    rw [ev0] at ev0'; cases ev0'
    rw [hln] at ln; cases ln
    have hl' : (none, .heap k.r o) ∈ b.fp.map k.byte := by rw [← fp]; exact hl
    have D : Dev W e t i b := ⟨⟨i0, ev, c, ev0, copy_issue ev ev0 hln⟩, .inl shape, all⟩
    exact ⟨D, D.address (load_side W src_ hl') fun h => by rw [h] at hl'; cases hl'⟩
  · rw [ev] at ev'; cases ev'
    obtain ⟨v, h⟩ := hop
    rw [shape] at h; cases h

/-- **Who takes a number between the products comes behind what wrote it.** -/
theorem MidPut.heard (front : SafeSm W 0 114688) (U : W.X.Each Uses) (S : Sums W) (TN : ToldAll W) (O : Opened W) {x e i0 : W.E} {o : Nat} {t v : Thread k} {i n kd b s y iv : Nat} {cp : Bool} (h : MidPut W x o t i n kd b s y cp) (hl : W.H.In x (buf k o))
    {a : Access Loc W.E .unit} {c : AsyncOp} (ev : W.H.ev e = .unit i0 a) (ev0 : W.H.ev i0 = .own v (v, iv) 0 (.issue c)) (hpc : W.pc v iv = 1413 ∨ W.pc v iv = 1417) (hop : ∃ u, a.op = .read .weak (.feed .src) u) (hl' : W.H.In e (buf k o)) : W.H.Cause x e := by
  obtain ⟨D, had⟩ := take_dev ev ev0 hpc hop hl'
  have X := h.out front hl
  have hw : ¬W.H.Writes e := by obtain ⟨u, h⟩ := hop; obtain ⟨f, op⟩ := a; simp only at h; subst h; simp [Exec.Writes, Exec.acc?, ev, Op.writes]
  have hm : W.H.IsMemOp e := .inl (by obtain ⟨u, h⟩ := hop; obtain ⟨f, op⟩ := a; simp only at h; subst h; simp [Exec.Reads, Exec.acc?, ev, Op.reads])
  have hne : x ≠ e := by
    rintro rfl
    obtain ⟨m, hm'⟩ := X.num
    apply hw
    cases cp with
    | true => obtain ⟨-, -, _, _, _, _, e1, -, e2⟩ := h.copy rfl; rw [ev] at e1; cases e1; obtain ⟨u, h⟩ := hop; rw [h] at e2; cases e2
    | false => obtain ⟨-, -, -, _, _, L⟩ := h.store rfl; have := L.ev; rw [ev] at this; cases this
  have hiv := ev_len ev0
  have hpv := past_of ev0
  obtain ⟨n1, a1, a2, a3, a4, a5, a7⟩ := la_words hiv hpv (by omega)
  obtain ⟨hk4, hp⟩ := loader_copy S ev ev0 hpc hw hm hl'
  obtain ⟨-, -, g3, -⟩ := loader_map S hiv hpv (by omega)
  obtain ⟨s3, h3⟩ := World.word_all a2 (x' := 3) (by decide)
  have T : W.Tasked v.1 n1 (W.ρ v iv 9884) (W.ρ v iv 9892) s3 := ⟨a2, a4, h3⟩
  have hb := tile_low S T (by omega)
  have hstep := step_low hiv.le (by omega : 1380 ≤ W.pc v iv ∧ W.pc v iv < 1429)
  have h24 : (W.ρ v iv 9884 = 2 ∨ W.ρ v iv 9884 = 4 → W.ρ v iv 119969 < 24) ∧ W.ρ v iv 119969 < 56 := by
    rcases posted_kind a2 a7 with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> [omega; skip; skip] <;> rw [h'] at hstep <;> exact ⟨fun h => by omega, by omega⟩
  have h11 : 3 ≤ W.ρ v iv 9884 → W.ρ v iv 9892 < 11 := fun h => by rcases tasked_low T with h | h | h | h | h <;> omega
  have hwr := h.warp
  have hrow := h.row
  have hfr : firstRow (W.pc t i) ≤ 64 := by unfold firstRow; cases Nat.ble (W.pc t i) 4055 <;> cases Nat.ble (W.pc t i) 4601 <;> decide
  obtain ⟨e1, e2, e3⟩ := take_num h.kind h.tile h.slice (rk_lt t) (show y < 192 by omega) hk4 hb h11 (R := (W.ρ v iv 10404 + 15) / 16 * 16) (by omega) h24.2 h24.1
    (by cases cp with
      | true => exact .inl (h.copy rfl).2.1
      | false => exact .inr (h.store rfl).2.2.1) (hp.imp And.right And.right)
  -- the mark of the slice, or its count
  have hg : W.H.tcgen05 i0 = false := by
    obtain ⟨i1, q1, c1, q2, q3⟩ := D.ev
    rw [ev] at q1; cases q1
    rw [ev0] at q2; cases q2
    rcases q3 with rfl | rfl <;> simp [Exec.tcgen05, ev0, AsyncOp.tcgen05, AsyncOp.committed]
  have key : ∃ (n' : Nat) (u : Thread k) (iu : Nat) (a g : W.E) (m : Nat) (yu : Ev Loc), W.Tasked u.1 n' kd b s ∧ rk u = rk t ∧ wp u = 8 ∧ W.rnd u iu = n' + 1 ∧ (5161 ≤ W.pc u iu ∧ W.pc u iu < 5189) ∧ W.H.ev a = .own u (u, iu) 0 yu ∧ W.H.tcgen05 a = false ∧ W.H.ev g = .own v (v, m) 0 (.fence (.proxy (.sp .global))) ∧ W.H.BasePath a g ∧ W.H.BasePath g i0 := by
    rcases h.kind with hk | ⟨hk, -⟩
    · obtain ⟨n', u, iu, a, g, m, yu, k1, -, k3, k4, k5, k6, k7⟩ := slice_heard S TN O ev0 hg (by omega) a1 (b := b) (s := s3) (by rw [e1, hk, e2] at T; exact T) (rk_lt t)
      exact ⟨n', u, iu, a, g, m, yu, by rw [hk, ← e3]; exact k1, k3, k4, k5, by omega, k7⟩
    · obtain ⟨n', u, iu, a, g, m, yu, k1, k3, k4, k5, k6, k7⟩ := shared_heard S TN O ev0 hg (by omega) a1 (b := b) (s := s3) (by rw [e1, hk, e2] at T; exact T) h.slice (rk_lt t)
      exact ⟨n', u, iu, a, g, m, yu, by rw [hk]; exact k1, k3, k4, k5, by omega, k7⟩
  obtain ⟨n', u, iu, a', g, m, yu, k1, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := key
  obtain ⟨c1, rfl⟩ := job_once U S O h.task k1 (by rcases h.kind with h | ⟨h, -⟩ <;> omega)
  have hc : t.1.val = u.1.val := by unfold ld at c1; change u.1.val % 2 = t.1.val % 2 at k3; omega
  have r1 := turn_tk h.lt.le h.warp.1 (by
    cases cp with
    | true => have := (rows_apart.2.2 _ (List.mem_append_left _ (h.copy rfl).1)).2.2.2.2; exact .inl this
    | false => obtain ⟨⟨u, hu⟩, -⟩ := h.store rfl; exact .inl (rows_apart.2.2 _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hu, rfl⟩))).2.2.2.2)
  have r2 := rnd_mark (ev_len k7).le (by omega) (.inl k6)
  have r3 := h.turn
  obtain ⟨f, f1, f2, f3⟩ := X.gone k7 hc (by omega) k8 (by omega)
  exact D.behind hne f1 f2 (f3.trans k10) k9 (by simp [Exec.issueOf, ev]) k11 (X.addr.trans had.symm)

/-- Its stores of scales only write. -/
theorem scale_writes {e : W.E} {o : Nat} {t : Thread k} {i j u : Nat} {a : Access Loc Empty .thread} (L : Lands W e k.r o t i j a) (hx : (W.pc t i, u) ∈ midL) (hl : W.H.In e (buf k o)) : W.H.Writes e := by
  obtain ⟨ad, v, hln⟩ := mid_forms _ hx
  obtain ⟨rfl, -, -, m, z, x', hm, -, -, -, -, -, rfl⟩ := st_word L.ev (.inl rfl) (by simp) (by decide) hln W.set.gpu hl
  simp [Exec.Writes, Exec.acc?, L.ev, Op.writes, Op.mapR]

/-- **The numbers between the products, and their scales.** -/
theorem neat_midway (front : SafeSm W 0 114688) (U : W.X.Each Uses) (S : Sums W) (TN : ToldAll W) (O : Opened W) (K : Fetches W) (F : Tails W) {o : Nat} (hR : Midway o) : Neat W (buf k o) where
  data {e} me hm hl := by
    have M := mid_use TN K F me hm hl hR
    by_cases hw : W.H.Writes e
    · obtain ⟨t, i, n, kd, b, s, y, cp, P⟩ := mid_put TN M hw
      exact (P.out front hl).data
    · cases M with
      | scale t i j u a L hx => exact absurd (scale_writes L hx hl) hw
      | copy t i i0 b c q L hm ev ev0 shape => exact absurd (by obtain ⟨f, op⟩ := b; simp only at shape; subst shape; simp [Exec.Writes, Exec.acc?, ev, Op.writes]) hw
      | take t i i0 b c lt hp hpc ev ev0 shape =>
        obtain ⟨D, -⟩ := take_dev ev ev0 hpc shape hl
        exact ⟨D.obj, D.data.2.2, fun h => absurd h hw⟩
  order {a b} ma mb hne hw hm hl hl' hsu := by
    have M := mid_use TN K F ma (.inr hw) hl hR
    obtain ⟨t, i, n, kd, b0, s, y, cp, P⟩ := mid_put TN M hw
    by_cases hw' : W.H.Writes b
    · exfalso
      obtain ⟨t', i', n', kd', b0', s', y', cp', P'⟩ := mid_put TN (mid_use TN K F mb hm hl' hR) hw'
      obtain ⟨rfl, rfl, rfl⟩ := P.one U S O P'
      cases cp with
      | true =>
        obtain ⟨-, -, i0, x, c, q, h1, h2, -⟩ := P.copy rfl
        obtain ⟨-, -, i1, x', c', q', h1', h2', -⟩ := P'.copy rfl
        have hr := List.getElem?_eq_getElem P.lt
        obtain ⟨r, -, hu⟩ := cp_use _ (P.copy rfl).1
        obtain ⟨ls, ld, v, hrc, -⟩ := cp_rec hr P.past (valid_of_ev h2 (by simp) hr) hu rfl
        obtain rfl : i0 = i1 := own_one hr (by rw [hrc]; rfl) h2 h2'
        exact hsu ⟨i0, by simp [Exec.issueOf, h1], by simp [Exec.issueOf, h1']⟩
      | false =>
        obtain ⟨⟨u, hu⟩, -, -, j, x, L⟩ := P.store rfl
        obtain ⟨-, -, -, j', x', L'⟩ := P'.store rfl
        obtain ⟨ad, v, hln⟩ := mid_forms _ hu
        exact hne (st_one L.ev L'.ev (.inl rfl) (by simp) (by decide) hln W.set.gpu hl hl')
    · cases mid_use TN K F mb hm hl' hR with
      | scale t i j u a L hx => exact absurd (scale_writes L hx hl') hw'
      | copy t i i0 b c q L hm ev ev0 shape => exact absurd (by obtain ⟨f, op⟩ := b; simp only at shape; subst shape; simp [Exec.Writes, Exec.acc?, ev, Op.writes]) hw'
      | take t i i0 b c lt hp hpc ev ev0 shape => exact .inr (.inl (P.heard front U S TN O hl ev ev0 hpc shape hl'))

section
variable (front : SafeSm W 0 114688) (U : W.X.Each Uses) (S : Sums W) (TN : ToldAll W) (O : Opened W) (K : Fetches W) (F : Tails W)
include front U S TN O K F
/-- `Rooms.middle`. -/
theorem neat_middle : NeatBuf W 1493244672 1870732032 := fun o _ _ => neat_midway front U S TN O K F (by unfold Midway; omega)
/-- `Rooms.middleScales`. -/
theorem neat_middleScales : NeatBuf W 1870732032 1965103872 := fun o _ _ => neat_midway front U S TN O K F (by unfold Midway; omega)
/-- `Rooms.sharedMiddle`. -/
theorem neat_sharedMiddle : NeatBuf W 325393152 391748352 := fun o _ _ => neat_midway front U S TN O K F (by unfold Midway; omega)
end
end Lachesis.MegaMoeEightGpus.Epi

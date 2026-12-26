import Kernels.MegaMoeEightGpus.EpiZ4
import Kernels.MegaMoeEightGpus.OutFirst
import Kernels.MegaMoeEightGpus.PlacesQ

/-! # The results: whose they are, and that they are in order

Each byte of the results that the launch stores is of a row and copy that one of its experts has worked on, or of one of its own rows. A row and copy stands at one place of the ring, a place is one lane's in a task, and a task is told once: so a byte is stored once. -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World Num

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- **What a store of a result says of its thread, record and task**: byte `z` of word `m` of a store of `outG`, for row `ρ v`, copy `ρ (v + 1)`, rank `ρ (v + 2)`. -/
structure OutPut (W : World k C) (e : W.E) (q o : Nat) (t : Thread k) (i p b l H v c m z : Nat) : Prop where
  mem : (p, b, l, H, v, c) ∈ outG
  lt : i < (W.runs t).length
  past : W.Past t i
  pc : W.pc t i = p
  warp : 8 ≤ wp t ∧ wp t < 16
  rank : W.ρ t i (v + 2) = q
  row : W.ρ t i v < k.rows
  copy : W.ρ t i (v + 1) ≤ 6
  word : m < 4 ∧ z < 4
  byte : o = resultAt (W.ρ t i (v + 1)) (W.ρ t i v) (256 * (2 * W.ρ t i 27676 + rk t) + 16 * (ln t % 16) + 4 * m + z)
  /-- The lane's place, and the task. -/
  low : owRow (wp t) (ln t) c < 192 ∧ W.ρ t i 27676 < 28
  task : ∃ n, W.rnd t i = n + 1 ∧ W.Tasked t.1 n (W.ρ t i 27604) (W.ρ t i 27612) (W.ρ t i 27676)
  whose : W.ρ t i 27604 = 2 ∧ Stood W (192 * W.ρ t i 27612 + owRow (wp t) (ln t) c) q (W.ρ t i v) (W.ρ t i (v + 1)) ∨
    W.ρ t i 27604 = 4 ∧ q = k.r ∧ W.ρ t i v = 192 * W.ρ t i 27612 + owRow (wp t) (ln t) c ∧ W.ρ t i (v + 1) = 6
  event : ∃ (a : Src Nat) (xs : List (Src Nat)) (hm : m < xs.length) (y : Nat), line p = (none, .st .weak .generic 4 a xs) ∧ xs.length = 4 ∧ (W.st t i).val (env k t) xs[m] = some y ∧ W.H.ev e = .own t (t, i) 0 (.acc ⟨bytesOf k q (o - z) 4, .write .weak (y % 2 ^ 32)⟩)

/-- **Whoever writes among the results is such a store.** -/
theorem out_put (S : Sums W) (TN : ToldAll W) (O : Opened W) (L : W.X.Lone) (Tc : CountsRead W) (V' : W.X.Posted (Run.slots C)) {e : W.E} {q o : Nat} (me : W.Mine e) (hw : W.H.Writes e) (hq : q < 8) (ho : 1965103872 ≤ o) (hl : W.H.In e (bufOf q o)) :
    ∃ t i p b l H v c m z, OutPut W e q o t i p b l H v c m z := by
  obtain ⟨t, i, G⟩ := gave TN me hw hq ho hl
  obtain ⟨z0, v0, hev⟩ := G.ev
  have hi := ev_len hev
  have hp := past_of hev
  obtain ⟨⟨p, b, l, H, v, c⟩, hx, hpc⟩ := List.mem_map.1 G.pc
  have hpc : W.pc t i = p := hpc.symm
  have hrng := G.at_
  have hwp : 8 ≤ wp t ∧ wp t < 16 := ⟨epi_warp hi hp (.inl (by change 3257 ≤ W.pc t i ∧ W.pc t i < 5777; omega)), W.wp_lt t⟩
  obtain ⟨-, a0, x0, x1, x2, x3, hln⟩ := result_forms p (List.mem_map.2 ⟨_, hx, rfl⟩)
  -- the task
  obtain ⟨hrow, hwho⟩ := row_known S TN O L Tc V' hx hi hp hpc
  obtain ⟨n, r1, r2, r3, -, r4⟩ := epi_task hi hp (.inl (by omega))
  obtain ⟨n', r1', r5, -, r6, -⟩ := load_rows S hwp.1 hi hp (.inl (by omega))
  obtain rfl : n' = n := by omega
  have T : W.Tasked t.1 n' (W.ρ t i 27604) (W.ρ t i 27612) (W.ρ t i 27676) := ⟨r2, r3, r4⟩
  have hk0 : 2 ≤ W.ρ t i 27604 := by rcases hwho with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hkd : W.ρ t i 27604 = 2 ∨ W.ρ t i 27604 = 4 := by
    obtain ⟨u, iu, a5⟩ := id r2
    have a6 := (told_low a5).1 rfl
    obtain ⟨_, _, -, -, b2⟩ := kind_of hi hp hwp (.inr (by simp only [path2, within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega))
    exact second_kind _ (by omega) (by omega) (b2 (by simp only [path2, within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega))
  have hs : W.ρ t i 27676 < 28 := by rcases tasked_low T with h | h | h | h | h <;> omega
  -- the row, copy and rank are in their ranges
  have hrows := W.set.host.rows
  obtain ⟨g1, g2, g3⟩ : W.ρ t i (v + 2) < 8 ∧ W.ρ t i v < k.rows ∧ W.ρ t i (v + 1) ≤ 6 := by
    rcases hwho with ⟨-, h⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨h.low.1, h.low.2.1, h.low.2.2.le⟩
    · obtain ⟨w1, h5⟩ := World.word_all r2 (x' := 1) (by decide)
      obtain ⟨w2, h6⟩ := World.word_all r2 (x' := 2) (by decide)
      have h7 := (post_shared S r2 (by omega) h5 h6 r3 r5).2.2.2
      exact ⟨h2 ▸ W.set.gpu, by omega, h4.le⟩
  have hln32 := ln_lt t
  have hrk := rk_lt t
  obtain ⟨a, y0, y1, y2, y3, hl1, hva⟩ := Out.out_at hx hi hp hpc hs hwp g1 (by omega) g3
  rw [hl1] at hln; cases hln
  obtain ⟨-, v', d1, m, z', y, hm, d2, d3, d4, d5, d6, d7⟩ := st_word (n := 4) (xs := [x0, x1, x2, x3]) hev (.inr rfl) (by simp only [List.length_cons, List.length_nil]; decide) (by decide) (by rw [hpc]; exact hl1) hq hl
  rw [hva] at d1
  have d1 := Option.some.inj d1
  have hm4 : m < 4 := by simpa using hm
  -- the byte says the rank
  have key : W.ρ t i (v + 2) = q ∧ z' = resultAt (W.ρ t i (v + 1)) (W.ρ t i v) (256 * (2 * W.ρ t i 27676 + rk t) + 16 * (ln t % 16)) + 4 * m := by
    obtain ⟨A, h1, h2, h3⟩ := buffer_alloc W.set hq
    have hA : Addr k (C.buffer k.r q + z') q z' := ⟨q, A, h1, by have := W.set.host.memories q (by omega); rwa [ite_eq_left hq] at this, by omega, by omega⟩
    obtain ⟨e1, e2⟩ := hA.same W.set g1 (z := resultAt (W.ρ t i (v + 1)) (W.ρ t i v) (256 * (2 * W.ρ t i 27676 + rk t) + 16 * (ln t % 16)) + 4 * m) (by omega) (by unfold resultAt At.size; omega)
    exact ⟨e1.symm, e2⟩
  obtain ⟨k1, k2⟩ := key
  refine ⟨t, i, p, b, l, H, v, c, m, o - z', hx, hi, hp, hpc, hwp, k1, g2, g3, ⟨hm4, by omega⟩, by unfold resultAt at k2 ⊢; omega, ⟨by omega, hs⟩, ⟨n', r1, T⟩, ?_, ⟨_, _, hm, y, hl1, rfl, d2, ?_⟩⟩
  · rcases hwho with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · exact .inl ⟨h1, k1 ▸ h2⟩
    · exact .inr ⟨by omega, k1 ▸ h2, h3, h4⟩
  · rw [show o - (o - z') = z' by omega, hev, d7]

theorem own_row {w l c w' l' c' : Nat} (hw : 8 ≤ w ∧ w < 16) (hw' : 8 ≤ w' ∧ w' < 16) (hl : l < 32) (hl' : l' < 32) (hc : c ≤ 88 ∧ c % 8 = 0) (hc' : c' ≤ 88 ∧ c' % 8 = 0) (h : owRow w l c = owRow w' l' c') (h16 : l % 16 = l' % 16) : w = w' ∧ l = l' ∧ c = c' := by
  unfold owRow at h; omega
theorem outs_inj : ∀ x ∈ outG, ∀ x' ∈ outG, x.2.2.2.2.2 = x'.2.2.2.2.2 → x = x' := by decide +kernel
theorem outs_seg : ∀ x ∈ outG, (tab segT x.1).isSome = true ∧ within tailL x.1 = false ∧ 5189 ≤ x.1 ∧ x.1 < 5763 := by decide +kernel

/-- **A byte of the results is stored once.** -/
theorem OutPut.one (U : W.X.Each Uses) (Bs : W.X.Each Begins) (S : Sums W) (O : Opened W) {e e' : W.E} {q o : Nat} {t t' : Thread k} {i p b l H v c m z i' p' b' l' H' v' c' m' z' : Nat} (hq : q < 8) (hl : W.H.In e (bufOf q o)) (hl' : W.H.In e' (bufOf q o))
    (h : OutPut W e q o t i p b l H v c m z) (h' : OutPut W e' q o t' i' p' b' l' H' v' c' m' z') : e = e' := by
  have hrows := W.set.host.rows
  have r1 := h.row; have r1' := h'.row
  have r2 := h.low; have r2' := h'.low
  have r3 := h.word; have r3' := h'.word
  have r4 := h.copy; have r4' := h'.copy
  have w1 := h.warp; have w1' := h'.warp
  have l1 := ln_lt t; have l1' := ln_lt t'
  have k1 := rk_lt t; have k1' := rk_lt t'
  obtain ⟨e1, e2, e3⟩ : W.ρ t i (v + 1) = W.ρ t' i' (v' + 1) ∧ W.ρ t i v = W.ρ t' i' v' ∧ 256 * (2 * W.ρ t i 27676 + rk t) + 16 * (ln t % 16) + 4 * m + z = 256 * (2 * W.ρ t' i' 27676 + rk t') + 16 * (ln t' % 16) + 4 * m' + z' := by
    have := h.byte.symm.trans h'.byte
    unfold resultAt at this; omega
  obtain ⟨s1, s2, s3⟩ : W.ρ t i 27676 = W.ρ t' i' 27676 ∧ rk t = rk t' ∧ ln t % 16 = ln t' % 16 := by omega
  -- the kind and the place
  have key : W.ρ t i 27604 = W.ρ t' i' 27604 ∧ 192 * W.ρ t i 27612 + owRow (wp t) (ln t) c = 192 * W.ρ t' i' 27612 + owRow (wp t') (ln t') c' := by
    rcases h.whose with ⟨a1, a2⟩ | ⟨a1, -, a2, a3⟩ <;> rcases h'.whose with ⟨b1, b2⟩ | ⟨b1, -, b2, b3⟩
    · exact ⟨a1.trans b1.symm, a2.one U Bs (by rw [e1, e2]; exact b2)⟩
    · have := a2.low.2.2; omega
    · have := b2.low.2.2; omega
    · exact ⟨a1.trans b1.symm, by omega⟩
  obtain ⟨hk, hpl⟩ := key
  obtain ⟨hb, ho⟩ : W.ρ t i 27612 = W.ρ t' i' 27612 ∧ owRow (wp t) (ln t) c = owRow (wp t') (ln t') c' := by omega
  have p1 := outs_plain _ h.mem
  have p2 := outs_plain _ h'.mem
  obtain ⟨hww, hll, rfl⟩ := own_row w1 w1' l1 l1' ⟨p1.2.2.2.2.2.2.1, p1.2.2.2.2.2.2.2.1⟩ ⟨p2.2.2.2.2.2.2.1, p2.2.2.2.2.2.2.2.1⟩ ho s3
  have hpp : p = p' := congrArg Prod.fst (outs_inj _ h.mem _ h'.mem rfl)
  -- the task, and so the block and the turn
  obtain ⟨n, t1, t2⟩ := h.task
  obtain ⟨n', t1', t2'⟩ := h'.task
  rw [← hk, ← hb, ← s1] at t2'
  obtain ⟨hc, rfl⟩ := job_once U S O t2 t2' (by rcases h.whose with ⟨h, -⟩ | ⟨h, -⟩ <;> omega)
  have hc : t.1.val = t'.1.val := by unfold ld at hc; change t.1.val % 2 = t'.1.val % 2 at s2; omega
  obtain rfl := thr_ext hc hww hll
  obtain ⟨q1, q2, q3, q4⟩ := outs_seg _ h.mem
  have hpc := h.pc
  have hpc' : W.pc t i' = p := h'.pc.trans hpp.symm
  have k3 := turn_tk h.lt.le w1.1 (.inr (by rw [hpc]; exact ⟨q3, by omega⟩))
  have k4 := turn_tk h'.lt.le w1.1 (.inr (by rw [hpc']; exact ⟨q3, by omega⟩))
  obtain rfl := once h.lt h'.lt hpc hpc' q1 q2 (by change tk W t i = tk W t i'; omega)
  obtain ⟨a, xs, -, y, g1, g2, -, g3⟩ := h.event
  obtain ⟨-, -, -, y', -, -, -, g3'⟩ := h'.event
  exact st_one (n := 4) (xs := xs) g3 g3' (.inr rfl) (by rw [g2]) (by decide) (by rw [hpc]; exact g1) hq hl hl'

section
variable (U : W.X.Each Uses) (Bs : W.X.Each Begins) (B : Begins W) (K : Experts W) (F : Tails W) (S : Sums W) (TN : ToldAll W) (O : Opened W) (L : W.X.Lone) (V : W.X.Posted (Run.counts C)) (V' : W.X.Posted (Run.slots C))
include U Bs B K S TN O L V V'
/-- **`Rooms.results`**: a byte of any rank's results is stored once, and an own one read only after. -/
theorem neat_results {q : Nat} (hq : q < 8) {o : Nat} (ho : 1965103872 ≤ o) : Neat W (bufOf q o) where
  data {e} me hm hl := by
    by_cases hw : W.H.Writes e
    · obtain ⟨t, i, p, b, l, H, v, c, m, z, P⟩ := out_put S TN O L (counts_of L V) V' me hw hq ho hl
      obtain ⟨-, -, -, y, -, -, -, hev⟩ := P.event
      refine ⟨by simp [Exec.obj, Exec.acc?, hev, Op.obj, Op.mapR], fun op hop _ => ?_, fun _ _ => ⟨y % 2 ^ 32, by simp [Exec.wv, Exec.acc?, hev, Op.mapR]⟩⟩
      simp only [Exec.acc?, hev, Option.mem_def, Option.some.injEq] at hop
      subst hop; simp [Op.defined, Op.mapR]
    · obtain ⟨t, i, i0, c, fp, v, G⟩ := brings K TN me hm hw hq ho hl
      have D := G.dev
      exact ⟨D.obj, D.data.2.2, fun h => absurd h hw⟩
  order {a b} ma mb hne hw hm hl hl' _ := by
    by_cases hw' : W.H.Writes b
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, P⟩ := out_put S TN O L (counts_of L V) V' ma hw hq ho hl
      obtain ⟨_, _, _, _, _, _, _, _, _, _, P'⟩ := out_put S TN O L (counts_of L V) V' mb hw' hq ho hl'
      exact absurd (P.one U Bs S O hq hl hl' P') hne
    · obtain ⟨rfl, -⟩ := taken_all K TN mb hw' hm hq ho hl'
      exact .inr (.inl (results_first U B K TN ma mb hw (hm.resolve_right hw') hw' ho hl hl'))

/-- **`Rooms.given`.** -/
theorem given_all {e : W.E} {q : Fin 8} {o : Nat} (me : W.Mine e) (hw : W.H.Writes e) (ho : 1965103872 ≤ o) (hl : W.H.In e (bufOf q o)) :
    W.H.proxy e = .generic ∧ (∃ (d : Fin 8) (x : Fin 48) (p : W.E), d.val = k.r ∧ W.X.ranks.poll k.j d x p ∧ W.H.BasePath p e) ∧
    (∃ p i b, b < 14336 ∧ o = resultAt p i b ∧ i < k.rows ∧ (p < 6 ∧ C.expert k.j q i p < 384 ∧ C.expert k.j q i p / 48 = k.r ∨ p = 6 ∧ q.val = k.r)) ∧
    ∀ {s : Fin 8}, s.val = k.r → (∀ {a}, W.X.ranks.done k.j s q a → ∃ f, (∃ t r n, W.H.ev f = .own t r n (.fence .aliased)) ∧ W.H.BaseCause e f ∧ W.H.BasePath f a) ∧ ∀ {d a}, W.X.ranks.leave k.j s d a → W.H.BaseCause e a := by
  obtain ⟨h1, h2, h3⟩ := given_order U B TN me hw ho hl
  obtain ⟨t, i, p, b, l, H, v, c, m, z, P⟩ := out_put S TN O L (counts_of L V) V' me hw q.isLt ho hl
  have r2 := P.low; have r3 := P.word; have k1 := rk_lt t
  have hr := W.set.gpu
  refine ⟨h1, h2, ⟨_, _, _, by omega, P.byte, P.row, ?_⟩, h3⟩
  rcases P.whose with ⟨-, h⟩ | ⟨-, h, -, h'⟩
  · obtain ⟨e', he, h4, -⟩ := h.expert
    exact .inl ⟨h.low.2.2, by omega, by omega⟩
  · exact .inr ⟨h', h⟩
end
end Lachesis.MegaMoeEightGpus.Epi

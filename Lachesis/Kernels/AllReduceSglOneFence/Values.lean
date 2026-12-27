import Kernels.AllReduceSglOneFence.Safe
import Proofs.Kit.LemLast

/-! # What each byte that is read holds

An access's byte (`Byte`) is one of the number it carries. A read of a workspace or a tensor gets the byte of the store that is last before it in `time` (`takes`), or what was there from the start. So a summand comes through its copy into the rounds, and a sum through the copy out into every rank's output. -/

namespace Lachesis
open Exec

/-- Byte `l` of an access to `fp` that carries `v` is `y`. -/
def Byte {L : Type} (fp : List L) (v : Val) (l : L) (y : Nat) : Prop := ∃ i n, fp[i]? = some l ∧ v = .num n ∧ bits n (8 * i) 8 = y

variable {I : Ids} {E : Type} {G : Exec I E} {p w e : E} {l : I.Loc} {y : Nat}

/-- **A read's byte is its source's.** -/
theorem Exec.Admitted.carried (ok : G.Admitted) (rf : G.rf w l e) (b8 : (G.space l).bits = 8) (fed : G.Fed) (ob : G.obj e = false) (hw : Byte (G.fp w) (G.wv w) l y) : Byte (G.fp e) (G.rv e) l y := by
  obtain ⟨-, hr, -, le⟩ := ok.wf.rf_wf _ _ _ rf
  obtain ⟨n, hn⟩ := fed.value ok hr ob
  obtain ⟨j, m, hj, hm, hy⟩ := hw
  obtain ⟨i, hi⟩ := List.getElem?_of_mem le
  refine ⟨i, n, hi, hn, ?_⟩
  rcases ok.wf.rv_wf _ hr with ⟨ho, -⟩ | ⟨-, parts⟩
  · rw [hn] at ho; cases ho
  · have := (parts w l rf).2 i j y hi hj (by rw [hm, b8, Val.part, hy])
    rw [hn, b8, Val.part] at this
    exact Option.some.inj this

namespace AllReduceSglOneFence
open Front Flow Exec

namespace Hist
open Host (base stop isSum Takes Arrives wordOf)
variable {S : Launches} {h : Hist S} {t u : S.Thread} {e e' : h.E} {a b k n m i j w off : Nat} {x : Ev (Option Nat × Loc)}

theorem bytes_get {o w : Nat} (hb : i < w) : (bytes m o w)[i]? = some (none, .heap m (o + i)) := by simp [bytes, List.getElem?_map, List.getElem?_range hb]

/-- Where byte `b` is, in the piece that holds it. -/
theorem piece_byte (h1 : off ≤ b) : off + (b - off) / w * w + (b - off) % w = b := by
  have := Nat.div_add_mod' (b - off) w; omega

/-- The byte that a store leaves. -/
theorem put_byte {v : Nat → Nat} (he : h.At e t a k x) (p : Puts t i w off b v x) (hw : 0 < w) (h1 : off ≤ b) (hm : S.launches[t.1].memory i = m) :
    Byte (h.X.fp e) (h.X.wv e) (none, .heap m b) (bits (v ((b - off) / w)) (8 * ((b - off) % w)) 8) := by
  have ev := he.ev
  rw [Puts] at p; subst p
  refine ⟨(b - off) % w, _, ?_, by simp [wv, acc?, ev], rfl⟩
  rw [fp_mem he rfl, hm, bytes_get (Nat.mod_lt _ hw), piece_byte (w := w) h1]

/-- The number that a load gets has the byte. -/
theorem got_byte {v : Nat → Val} {y : Nat} (he : h.At e t a k x) (p : Loads t i w off b v x) (hw : 0 < w) (h1 : off ≤ b) (hm : S.launches[t.1].memory i = m) (hy : Byte (h.X.fp e) (h.X.rv e) (none, .heap m b) y) :
    ∃ n < 2 ^ (8 * w), v ((b - off) / w) = .num n ∧ bits n (8 * ((b - off) % w)) 8 = y := by
  have ev := he.ev
  rw [Loads] at p; subst p
  have f := fp_mem he rfl
  rw [hm] at f
  obtain ⟨i', n, hi, hn, rfl⟩ := hy
  have rn : h.X.rv e = v ((b - off) / w) := by simp [rv, acc?, ev, Op.rv?]
  have lt := h.ok.rv_num_lt (r := e) (by simp [Exec.Reads, acc?, ev, Op.reads]) hn
  rw [f, width_sum (k := 8) fun l hl => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hl; rw [heap_space]; rfl] at lt
  rw [f] at hi
  refine ⟨n, by simpa [bytes] using lt, rn ▸ hn, ?_⟩
  have li : i' < w := by simpa [bytes] using (List.getElem?_eq_some_iff.1 hi).1
  rw [bytes_get li] at hi
  have := piece_byte (b := b) (off := off) (w := w) h1
  simp only [Option.some.injEq, Prod.mk.injEq, Loc.heap.injEq, true_and] at hi
  rw [show (b - off) % w = i' by omega]

/-- What a store leaves is in its bytes. -/
theorem some_byte (he : h.At e t a k x) (hl : h.X.In e (none, .heap m b)) (hw : h.X.Writes e) : ∃ y, Byte (h.X.fp e) (h.X.wv e) (none, .heap m b) y := by
  obtain ⟨n, hn⟩ := num_write he hl hw
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hl
  exact ⟨_, i, n, hi, hn, rfl⟩

/-- **A load takes the last store before it.** -/
theorem takes (fed : h.X.Fed) (he : h.At e t a k x) (hl : h.X.In e (none, .heap m b)) (data : m < 8 ∨ 16 ≤ m) (hr : h.X.Reads e) (ob : h.X.obj e = false) (even : a % 2 = 0)
    {p : h.E} {j n : Nat} {y} (hp : h.At p u j n y) (lp : h.X.In p (none, .heap m b)) (wp : h.X.Writes p) (lt : time u j < time t a)
    (last : ∀ {w v c i z}, h.At w v c i z → h.X.Writes w → h.X.In w (none, .heap m b) → time v c < time t a → time v c ≤ time u j) {y : Nat} (hy : Byte (h.X.fp p) (h.X.wv p) (none, .heap m b) y) :
    Byte (h.X.fp e) (h.X.rv e) (none, .heap m b) y := by
  obtain ⟨w, rf⟩ := h.ok.wf.rf_total e _ hr hl
  refine h.ok.carried rf (by rw [heap_space]; rfl) fed ob ?_
  rwa [LemLast.reads_last h.ok rf (not_init_own he.ev) wp lp (not_init_own hp.ev) (by rintro rfl; obtain ⟨rfl, rfl, -⟩ := hp.is he; omega) (timed hp he lp hl data lt) fun w' ww lw iw np _ => ?_]
  obtain ⟨v, c, i, z, hv⟩ := (h.init_or_at w').resolve_left iw
  have odd := parity hv lw data ww
  rcases Nat.lt_or_ge (time v c) (time t a) with l1 | l1
  · rcases Nat.lt_or_eq_of_le (last hv ww lw l1) with l2 | l2
    · exact .inl (timed hv hp lw lp data l2)
    · exact (np (alone hv hp lw lp data ww l2)).elim
  · exact .inr (timed he hv hl lw data (by unfold time at *; omega))

/-- A load with no store before it takes what was there from the start. -/
theorem takes_init (fed : h.X.Fed) (he : h.At e t a k x) (hl : h.X.In e (none, .heap m b)) (data : m < 8 ∨ 16 ≤ m) (hr : h.X.Reads e) (ob : h.X.obj e = false) (even : a % 2 = 0)
    (no : ∀ {w v c i z}, h.At w v c i z → h.X.Writes w → h.X.In w (none, .heap m b) → time t a ≤ time v c) : ∃ y, (S.init m b).map Fin.val = some y ∧ Byte (h.X.fp e) (h.X.rv e) (none, .heap m b) y := by
  obtain ⟨w, rf⟩ := h.ok.wf.rf_total e _ hr hl
  have iw := LemLast.reads_init h.ok rf (not_init_own he.ev) fun w' ww lw iw _ => by
    obtain ⟨v, c, i, z, hv⟩ := (h.init_or_at w').resolve_left iw
    have := no hv ww lw; have odd := parity hv lw data ww
    exact timed he hv hl lw data (by unfold time at *; omega)
  obtain ⟨_, _, lw, _⟩ := h.ok.wf.rf_wf _ _ _ rf
  obtain ⟨l', v, ev⟩ := iw
  obtain rfl : _ = l' := by simpa [In, Exec.fp, ev] using lw
  obtain ⟨n, hn⟩ := fed.source h.ok ob rf
  have wn : h.X.wv w = v := by simp [wv, ev]
  have hv := h.graph.initial_value ev
  change v = S.prog.init (none, .heap m b) at hv
  simp only [Launches.prog] at hv
  cases hi : S.init m b with
  | none => rw [hi] at hv; rw [wn, hv] at hn; cases hn
  | some z =>
    rw [hi] at hv
    refine ⟨z, rfl, h.ok.carried rf (by rw [heap_space]; rfl) fed ob ⟨0, z, by simp [Exec.fp, ev], by rw [wn, hv], by simp [bits]⟩⟩

/-- **A copy's store leaves what its load got.** -/
theorem copied (he : h.At e t 13 k x) (hl : h.X.In e (none, .heap (to_ h.toHost t) b)) : ∃ e' x', h.At e' t 12 0 x' ∧ h.X.Reads e' ∧ h.X.obj e' = false ∧ h.X.In e' (none, .heap (from_ h.toHost t) b) ∧
    ∀ y, Byte (h.X.fp e') (h.X.rv e') (none, .heap (from_ h.toHost t) b) y → Byte (h.X.fp e) (h.X.wv e) (none, .heap (to_ h.toHost t) b) y := by
  rcases he.uses hl with ⟨i, s, hi, hm, b1, b2, rfl, l⟩ | ⟨⟨_, _, ⟨-, hu⟩, -⟩, hm, -⟩ | ⟨s, hn, b1, b2, rfl, ⟨h0, -⟩ | ⟨-, -, l⟩⟩
  · omega
  · have := ends h.toHost t; omega
  · omega
  obtain ⟨e', he'⟩ := he.before (.inl (Nat.lt_succ_self 12)) ((Host.Line.fetch s hn).mem _ _ (by simp [far])) (k := 0) rfl (List.mem_map.2 ⟨(b - 32 * Host.number t) / 8, List.mem_range.2 (by omega), rfl⟩)
  have ev := he'.ev
  refine ⟨e', _, he', by simp [Exec.Reads, acc?, ev, Op.reads], by simp [Exec.obj, acc?, ev, Op.obj], ?_, fun y hy => ?_⟩
  · rw [In, fp_mem he' rfl, mem_bytes]; exact ⟨(memory_source _ t).symm, by omega, by omega⟩
  · obtain ⟨n, ln, on, hb⟩ := got_byte he' (off := 32 * Host.number t) rfl (by decide) b1 (memory_source _ t) hy
    have := put_byte he l (by decide) b1 (memory_target h.toHost t)
    rwa [on, show (Val.num n).loaded 8 _ = n % 2 ^ 64 from rfl, Nat.mod_mod, Nat.mod_eq_of_lt ln, hb] at this

theorem bits_bits {x a w c k : Nat} (le : c + k ≤ w) : bits (bits x a w) c k = bits x (a + c) k := by
  unfold bits; rw [bits_mod _ _ _ _ le, Nat.div_div_eq_div_mul, ← pow_add]

/-- A round that was made has added. -/
theorem adds (en : ∀ t, h.X.Ended (fun _ => True) t) (s : isSum t) (hi : i < h.rounds t) : Adds (h.o t (400 + 2 * i)) := by
  have R := h.rounds_le t; have f : far = 2 ^ 40 := rfl
  have line := (Host.Line.gather s hi).mem _ _ (o := h.o t) (by simp; omega)
  rw [gather_eq] at line
  obtain ⟨e, he⟩ := ended (en t) line (k := 0) rfl (List.mem_map.2 ⟨0, List.mem_range.2 (by decide), rfl⟩)
  obtain ⟨_, m, -⟩ := he.act
  have fair : Fair (400 + 2 * i) (h.o t (400 + 2 * i)) := (h.prefix_ t).good _ m
  clear line m he
  exact fair (by omega) (by omega) (by omega)

/-- **A round adds what the copies in have left.** -/
theorem gathered (fed : h.X.Fed) (en : ∀ t, h.X.Ended (fun _ => True) t) (s : isSum t) (hi : i < h.rounds t) {q : Nat} (hq : q < 8) (b1 : h.tile t i ≤ b) (b2 : b < h.tile t i + 16) :
    ∃ p u y, u.1.val = 24 * (t.1.val / 24) + q ∧ h.At p u 13 0 y ∧ h.X.In p (none, .heap (to_ h.toHost u) b) ∧ h.X.Writes p ∧ ∀ y, Byte (h.X.fp p) (h.X.wv p) (none, .heap (to_ h.toHost u) b) y →
      ∃ n < 2 ^ 16, (h.o t (400 + 2 * i)).1.own (8 * q + (b - h.tile t i) / 2) = .num n ∧ bits n (8 * ((b - h.tile t i) % 2)) 8 = y := by
  have T := tile_lt hi; have tl := t.1.isLt; have R := h.rounds_le t
  have s' := s; unfold isSum at s'
  obtain ⟨u, p, y, hu, hp, lp, wp⟩ := put_at (h := h) ⟨24 * (t.1.val / 24) + q, by omega⟩ (by simp; omega) (b := b) ((show b < h.size t.1 by omega).trans_eq (size_call (by simp only; omega))) fun u _ => en u
  have hu := congrArg Fin.val hu; simp only at hu
  have tm : to_ h.toHost u = q := by unfold to_; rw [ite_eq_left (by omega)]; omega
  have f : far = 2 ^ 40 := rfl
  have line := (Host.Line.gather s hi).mem _ _ (o := h.o t) (by simp; omega)
  rw [gather_eq] at line
  obtain ⟨e, he⟩ := ended (en t) line (k := 0) rfl (List.mem_map.2 ⟨8 * q + (b - h.tile t i) / 2, List.mem_range.2 (by omega), rfl⟩)
  have ev := he.ev
  rw [show (8 * q + (b - h.tile t i) / 2) / 8 = q by omega, show (8 * q + (b - h.tile t i) / 2) % 8 = (b - h.tile t i) / 2 by omega] at he ev
  have me := (memory_work h.toHost t.1 q hq).2.2
  have le : h.X.In e (none, .heap q b) := by rw [In, fp_mem he rfl, mem_bytes, me]; omega
  refine ⟨p, u, y, hu, hp, lp, wp, fun y hy => ?_⟩
  rw [tm] at lp hy
  exact got_byte (v := fun j => (h.o t (400 + 2 * i)).1.own (8 * q + j)) he rfl (by decide) b1 me (takes fed he le (.inl hq) (by simp [Exec.Reads, acc?, ev, Op.reads]) (by simp [Exec.obj, acc?, ev, Op.obj]) (by omega) hp lp wp (by unfold time; omega) (fun _ _ _ lt => by unfold time at *; omega) hy)

/-- **A copy out hands on what a round has stored.** -/
theorem handed (fed : h.X.Fed) (en : ∀ t, h.X.Ended (fun _ => True) t) (s : isSum t) (hi : i < h.rounds t) {q : Nat} (hq : q < 8) (b1 : h.tile t i ≤ b) (b2 : b < h.tile t i + 16) :
    ∃ p u y, u.1.val = 24 * (t.1.val / 24) + 16 + q ∧ h.At p u 13 0 y ∧ h.X.In p (none, .heap (to_ h.toHost u) b) ∧ h.X.Writes p ∧
      Byte (h.X.fp p) (h.X.wv p) (none, .heap (to_ h.toHost u) b) (bits (sums (h.o t (400 + 2 * i))) (8 * (b - h.tile t i)) 8) := by
  have T := tile_lt hi; have tl := t.1.isLt; have R := h.rounds_le t; have len := h.hc.calls.2
  have s' := s; unfold isSum at s'
  obtain ⟨u, p, y, hu, hp, lp, wp⟩ := put_at (h := h) ⟨24 * (t.1.val / 24) + 16 + q, by omega⟩ (by simp; omega) (b := b) ((show b < h.size t.1 by omega).trans_eq (size_call (by simp only; omega))) fun u _ => en u
  have hu := congrArg Fin.val hu; simp only at hu
  have fm : from_ h.toHost u = q := by unfold from_; rw [ite_eq_right (by omega)]; omega
  obtain ⟨e, x, he, re, oe, le, go⟩ := copied hp lp
  have f : far = 2 ^ 40 := rfl
  have line := (Host.Line.scatter s hi).mem _ _ (o := h.o t) (by simp; omega)
  rw [scatter_eq] at line
  obtain ⟨w, hw⟩ := ended (en t) line (k := 0) rfl (List.mem_map.2 ⟨4 * q + (b - h.tile t i) / 4, List.mem_range.2 (by omega), rfl⟩)
  have ev := hw.ev
  rw [show (4 * q + (b - h.tile t i) / 4) / 4 = q by omega, show (4 * q + (b - h.tile t i) / 4) % 4 = (b - h.tile t i) / 4 by omega] at hw ev
  have me := (memory_work h.toHost t.1 q hq).2.2
  have lw : h.X.In w (none, .heap q b) := by rw [In, fp_mem hw rfl, mem_bytes, me]; omega
  refine ⟨p, u, y, hu, hp, lp, wp, go _ ?_⟩
  rw [fm] at le ⊢
  refine takes fed he le (.inl hq) re oe rfl hw lw (by simp [Writes, acc?, ev, Op.writes]) (by unfold time; omega) (fun _ _ _ lt => by unfold time at *; omega) ?_
  have := put_byte (v := fun j => bits (sums (h.o t (400 + 2 * i))) (32 * j) 32) hw rfl (by decide) b1 me
  rwa [bits_bits (by omega), show 32 * ((b - h.tile t i) / 4) + 8 * ((b - h.tile t i) % 4) = 8 * (b - h.tile t i) by omega] at this

/-- **Only copies out store into a tensor**, each into its own. -/
theorem tensor_store (he : h.At e t a k x) (hl : h.X.In e (none, .heap m b)) (hw : h.X.Writes e) (big : 16 ≤ m) : t.1.val % 24 / 8 = 2 ∧ a = 13 ∧ to_ h.toHost t = m ∧ b < h.size t.1 := by
  rcases he.uses hl with ⟨i, s, hi, hm, -⟩ | ⟨⟨_, _, ⟨-, hu⟩, -⟩, hm, -⟩ | ⟨s, hn, b1, b2, rfl, ⟨-, -, l⟩ | ⟨rfl, hm, -⟩⟩
  · omega
  · omega
  · exact (no_write he l hw).elim
  · refine ⟨?_, rfl, hm.symm, by omega⟩
    unfold isSum at s
    by_contra no
    unfold to_ at hm; rw [ite_eq_left (by omega)] at hm; omega

/-- **What a copy in finds** in a byte: what the last call before it that writes there has left, or what was there from the start. -/
theorem brought (fed : h.X.Fed) (en : ∀ t, h.X.Ended (fun _ => True) t) (s : t.1.val % 24 / 8 = 0) (he : h.At e t 12 0 x) (hr : h.X.Reads e) (ob : h.X.obj e = false) (hl : h.X.In e (none, .heap (from_ h.toHost t) b)) :
    ∃ y, Byte (h.X.fp e) (h.X.rv e) (none, .heap (from_ h.toHost t) b) y ∧
      ((∃ p u z, h.At p u 13 0 z ∧ u.1.val % 24 / 8 = 2 ∧ u.1.val / 24 < t.1.val / 24 ∧ u.1.val % 8 = t.1.val % 8 ∧ to_ h.toHost u = from_ h.toHost t ∧ h.X.In p (none, .heap (from_ h.toHost t) b) ∧ h.X.Writes p ∧ b < h.size u.1 ∧
          (∀ i n, u.1.val / 24 < i → i < t.1.val / 24 → h.C.sizes[i]? = some n → h.C.output i (t.1.val % 8) = from_ h.toHost t → n ≤ b) ∧ Byte (h.X.fp p) (h.X.wv p) (none, .heap (from_ h.toHost t) b) y) ∨
        (∀ i n, i < t.1.val / 24 → h.C.sizes[i]? = some n → h.C.output i (t.1.val % 8) = from_ h.toHost t → n ≤ b) ∧ (S.init (from_ h.toHost t) b).map Fin.val = some y) := by
  classical
  obtain ⟨r1, -⟩ := ends h.toHost t
  have fm : from_ h.toHost t = h.C.input (t.1.val / 24) (t.1.val % 8) := by unfold from_; rw [ite_eq_left s]
  have big : 16 ≤ from_ h.toHost t := fm ▸ ((h.hc.tensors _ (h.call_lt t.1) _ (Nat.mod_lt _ (by decide))).1 _ (.head _)).1
  have len := h.hc.calls.2; have tl := t.1.isLt
  generalize hM : from_ h.toHost t = m at *
  let P := fun i => i < t.1.val / 24 ∧ ∃ n, h.C.sizes[i]? = some n ∧ h.C.output i (t.1.val % 8) = m ∧ b < n
  -- a store into this byte is of a call that writes there
  have store {w v c k z} (hw : h.At w v c k z) (ww : h.X.Writes w) (lw : h.X.In w (none, .heap m b)) (lt : time v c < time t 12) : c = 13 ∧ v.1.val % 24 / 8 = 2 ∧ P (v.1.val / 24) := by
    obtain ⟨p1, rfl, p2, p3⟩ := tensor_store hw lw ww big
    have r2 := (ends h.toHost v).2.1.1
    rw [p2] at r2
    refine ⟨rfl, p1, by unfold time at lt; omega, _, h.size_get v.1, ?_, p3⟩
    unfold to_ at p2; rwa [ite_eq_right (by omega), show v.1.val % 8 = t.1.val % 8 by omega] at p2
  by_cases ex : ∃ i, P i
  · obtain ⟨i0, h0⟩ := ex
    obtain ⟨lt, n, hs, ho, hb⟩ := Nat.findGreatest_spec (P := P) h0.1.le h0
    have most : ∀ i, Nat.findGreatest P (t.1.val / 24) < i → i ≤ t.1.val / 24 → ¬P i := fun _ => Nat.findGreatest_is_greatest
    generalize Nat.findGreatest P (t.1.val / 24) = i at *
    have es : h.size (24 * i + 16 + t.1.val % 8) = n := by unfold Host.size; rw [show (24 * i + 16 + t.1.val % 8) / 24 = i by omega, List.getD_eq_getElem?_getD, hs]; rfl
    obtain ⟨u, p, z, hu, hp, lp, wp⟩ := put_at (h := h) ⟨24 * i + 16 + t.1.val % 8, by omega⟩ (by simp; omega) (b := b) (by simp only [es]; exact hb) fun u _ => en u
    have hu := congrArg Fin.val hu; simp only at hu
    have ui : u.1.val / 24 = i := by omega
    have tm : to_ h.toHost u = m := by unfold to_; rw [ite_eq_right (by omega), ui, show u.1.val % 8 = t.1.val % 8 by omega, ho]
    rw [tm] at lp
    obtain ⟨y, hy⟩ := some_byte hp lp wp
    refine ⟨y, takes fed he hl (.inr big) hr ob rfl hp lp wp (by unfold time; omega) (fun hw ww lw lt' => ?_) hy, .inl ⟨p, u, z, hp, by omega, by omega, by omega, tm, lp, wp, by rw [hu, es]; exact hb, fun i' n' l1 l2 hs' ho' => ?_, hy⟩⟩
    · obtain ⟨rfl, c1, c2⟩ := store hw ww lw lt'
      by_contra l
      exact most _ (by unfold time at l; omega) c2.1.le c2
    · by_contra l
      exact most i' (by omega) l2.le ⟨l2, n', hs', ho', by omega⟩
  · obtain ⟨y, y1, y2⟩ := takes_init fed he hl (.inr big) hr ob rfl fun hw ww lw => by
      by_contra l
      exact ex ⟨_, (store hw ww lw (by omega)).2.2⟩
    exact ⟨y, y2, .inr ⟨fun i n l1 l2 l3 => by by_contra l; exact ex ⟨i, l1, n, l2, l3, by omega⟩, y1⟩⟩

/-- **Every sixteen bytes of a call are some round's.** -/
theorem round_of (h : Hist S) (κ : Fin S.launches.length) (hb : b < h.size κ) : ∃ (t : S.Thread) (i : Nat), isSum t ∧ t.1.val / 24 = κ.val / 24 ∧ i < h.rounds t ∧ h.tile t i ≤ b ∧ b < h.tile t i + 16 := by
  have sz := (h.size_ok κ).2.1
  have len := h.hc.calls.2; have kl := κ.isLt
  have whose : ∀ r ≤ 8, b / 16 < first (h.size κ / 16) r → ∃ q < r, first (h.size κ / 16) q ≤ b / 16 ∧ b / 16 < first (h.size κ / 16) q + share (h.size κ / 16) q := fun r => by
    induction r with
    | zero => intro _ l; simp [first] at l
    | succ r ih =>
      intro hr l
      by_cases l' : b / 16 < first (h.size κ / 16) r
      · obtain ⟨q, hq, r⟩ := ih (by omega) l'; exact ⟨q, by omega, r⟩
      · refine ⟨r, by omega, by omega, l.trans_le (le_of_eq ?_)⟩
        unfold first share; rw [Nat.succ_mul]; split <;> omega
  obtain ⟨q, hq, l1, l2⟩ := whose 8 le_rfl (by unfold first; omega)
  have s : (24 * (κ.val / 24) + 8 + q) % 24 / 8 = 1 := by omega
  let g := b / 16 - first (h.size κ / 16) q
  obtain ⟨t, h1, h2, h3⟩ := h.thread ⟨24 * (κ.val / 24) + 8 + q, by omega⟩ (c := g % 16384 / 512) (u := g % 512) (by unfold Host.blocks; rw [ite_eq_left s]; omega) (by unfold Host.threads; rw [ite_eq_left s]; omega)
  have h1 := congrArg Fin.val h1; simp only at h1
  have st : isSum t := by unfold isSum; rw [h1]; exact s
  have eq : h.size t.1 = h.size κ := size_call (by omega)
  have nu := (number_lt h st).2.1
  have q' : t.1.val % 8 = q := by omega
  have gd : g = b / 16 - first (h.size κ / 16) q := rfl
  refine ⟨t, g / 16384, st, by omega, ?_, ?_⟩
  · unfold Host.rounds Host.share AllReduceSglOneFence.rounds; rw [eq, q']; omega
  · unfold Host.tile; rw [eq, q']; omega

/-- **In a run that is complete every thread has ended.** -/
theorem all_ended (hx : S.prog.Executes h.runs h.X) (done : S.prog.Complete h.runs) (t : S.Thread) : h.X.Ended (fun _ => True) t := by
  obtain ⟨z, run, stop⟩ := done t
  have exited := stop.resolve_right fun ⟨t', i, r, j, own, _⟩ => let ⟨_, he⟩ := hx.own_event own; no_request he
  obtain ⟨P⟩ := (Script.trace (h.follows t) (h.script_inc t) run.issues).2
  rcases P.stop with ⟨j, _, hz, m, p, w', off, v, hq, -, rfl, ne⟩ | ⟨r, y, v⟩ | ⟨-, eq | ⟨p, hp, hf⟩⟩
  · obtain ⟨e, he⟩ := hx.own_event (t := t) (i := j) (k := 0) (j := 0) (x := .acc ⟨par t.1 p.name w' off, .read .weak .ret v⟩) (by rw [ownAt, hz]; rfl)
    exact (ne (h.param_load hq he)).elim
  · exact (exited.no_valid _ _ v).elim
  · have m : (Host.stop t, one .exit) ∈ P.acts := eq ▸ stop_mem P.o
    obtain ⟨e, he⟩ := hx.own_event (t := t) (i := P.pos (Host.stop t)) (k := 0) (j := 0) (x := .exit) (by rw [ownAt, P.record _ m]; rfl)
    exact ⟨e, trivial, .inl ⟨_, _, he⟩⟩
  · obtain ⟨e, he⟩ := hx.own_event (t := t) (i := P.pos p.1) (k := 1) (j := 0) (x := .fail) (by rw [ownAt, P.record p hp, Option.bind_some, hf]; rfl)
    exact (no_failure hx ⟨e, _, _, _, he⟩).elim

end Hist
end AllReduceSglOneFence
end Lachesis

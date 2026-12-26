import Kernels.MegaMoeEightGpus.OutM
import Kernels.MegaMoeEightGpus.OutEndT
import Kernels.MegaMoeEightGpus.CellsA
import Kernels.MegaMoeEightGpus.DataFirst
import Kernels.MegaMoeEightGpus.OwnRec
import Kernels.MegaMoeEightGpus.OutTake
import Kernels.MegaMoeEightGpus.Layer

/-! # A run that ends has written all of the output

Half row `h` is block `h % 1184 % 148`'s, its warp `h % 1184 / 148` of the last eight, in the loop's round `h / 1184`; and in each round each lane makes its fourteen stores. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- From a line on, a thread that has not ended there goes line by line. -/
theorem flat_on {t : Thread k} {p B : Nat} (hf : flat p B = true) (hB : B < tlen) {i I : Nat} (hi : i < I) (hI : I < (W.runs t).length) (hpc : W.pc t i = p) (hz : W.pc t I = 6486) (hB' : B < 6486) : ∀ m ≤ B - p, i + m < I ∧ W.pc t (i + m) = p + m := by
  intro m
  induction m with
  | zero => intro _; exact ⟨hi, hpc⟩
  | succ m ih =>
    intro hm
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 := List.all_eq_true.1 hf m (List.mem_range.2 (by omega))
    have h4 : W.pc t (i + m + 1) = p + m + 1 := by
      rcases (W.way t).goes (i := i + m) (by omega) with h5 | ⟨h5, -⟩
      · exact ((W.way t).goes_len (i := i + m + 1) (by omega) h5).elim
      · rw [show (W.st t (i + m)).pc = p + m from h2, of_decide_eq_true h3, List.mem_singleton] at h5; exact h5
    refine ⟨?_, h4⟩
    rcases Nat.lt_or_eq_of_le (show i + m + 1 ≤ I by omega) with h5 | h5
    · exact h5
    · rw [h5, hz] at h4; omega

/-- **Every round that has a half row is made**: a lane is at the loop's last line in round `q`, if its half row in that round is one. -/
theorem round_there (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) (hd : k.prog.Complete W.X.all) {t : Thread k} (hw : 8 ≤ wp t) {q : Nat} (hq : 148 * (wp t - 8) + t.1.val + 1184 * q < 2 * k.rows) : ∃ i < (W.runs t).length, W.pc t i = 6481 ∧ W.ρ t i 164000 = 148 * (wp t - 8) + t.1.val + 1184 * q := by
  have T := W.way t
  obtain ⟨-, -, -, -, hR⟩ := out_room W
  have hc := W.set.cta t
  have h16 := W.wp_lt t
  have hrk := rk_lt t
  obtain ⟨z, I, qz, hz, hIp⟩ := W.exits hx ok hd t
  have hI := ev_lt hz
  have past : ∀ i, W.Past t i := fun i j _ => W.done_of hx t j
  have total : cnt (W.st t) 6481 I = cnt (W.st t) 5835 I := by
    have := T.pot z6481 (i := I) hI.le (a := 0) (by rw [show (W.st t I).pc = 6486 from hIp]; decide) (by rw [show (W.st t I).pc = 6486 from hIp]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  -- a visit's round, and its half row
  have round : ∀ {n : Nat}, n < cnt (W.st t) 6481 I → ∃ i < I, W.pc t i = 6481 ∧ W.ρ t i 164000 = 148 * (wp t - 8) + t.1.val + 1184 * n := fun {n} hn => by
    have key : ∀ I, n < cnt (W.st t) 6481 I → ∃ i < I, (W.st t i).pc = 6481 ∧ cnt (W.st t) 6481 i = n := fun I => by
      induction I with
      | zero => intro h; simp [cnt] at h
      | succ I ih =>
        intro h
        by_cases h1 : n < cnt (W.st t) 6481 I
        · obtain ⟨i, h2, h3⟩ := ih h1; exact ⟨i, by omega, h3⟩
        · by_cases h2 : (W.st t I).pc = 6481
          · exact ⟨I, by omega, h2, by simp only [cnt, h2, ite_true] at h; omega⟩
          · simp only [cnt, h2, ite_false] at h; omega
    obtain ⟨i, h1, h2, h3⟩ := key I hn
    have h4 := T.pot z6481 (i := i) (by omega) (a := 1) (by rw [h2]; decide) (by rw [h2]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h4
    have h2 : W.pc t i = 6481 := h2
    obtain ⟨-, g1, -⟩ := half_is (W := W) (t := t) (i := i) (by omega) (past i) (by omega)
    exact ⟨i, h1, h2, by omega⟩
  suffices hQ : q < cnt (W.st t) 5835 I by
    obtain ⟨i, h1, h2, h3⟩ := round (total ▸ hQ)
    exact ⟨i, by omega, h2, h3⟩
  by_contra hQ
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, -⟩ := last_brs
  rcases Nat.eq_zero_or_pos (cnt (W.st t) 5835 I) with h0 | h0
  · -- it goes into the loop
    have h1 := potR_at (W := W) (t := t) (z5808 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) hI.le (past I) (a := 1) (by rw [hIp]; decide) (by rw [hIp]; decide)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
    obtain ⟨i, h2, h3, -⟩ := T.last_visit (K := 5808) (i := I) (n := 0) (by omega)
    have h3 : W.pc t i = 5808 := h3
    have hi : i < (W.runs t).length := by omega
    have g1 : W.pc t (i + 1) = 5809 := by
      by_contra hne
      refine (took_br hi h3 b1 b2).1 hne ?_
      have F : W.ρ t i 284 = wp t := (fit hi.le (past i) (by omega)).1.base 284 rfl
      simp only [firstHalfT, Term.eval, op_mov, op_add, op_mad, op_ge, op_shl _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), F, (tid_num hi.le).2, Lachesis.MegaMoeEightGpus.rows_at hi.le (past i) (by omega), twice_mod hR, half0 ⟨hw, h16⟩ hc]
      exact ite_eq_right (by omega)
    have g2 : i + 1 < I := by
      rcases Nat.lt_or_eq_of_le (show i + 1 ≤ I by omega) with h | h
      · exact h
      · rw [h, hIp] at g1; cases g1
    obtain ⟨g3, g4⟩ := flat_on b5 (by decide) g2 hI g1 hIp (by decide) 26 (by decide)
    have := T.cnt_mono (K := 5835) (show i + 1 + 26 + 1 ≤ I by omega)
    simp only [cnt, show (W.st t (i + 1 + 26)).pc = 5835 from g4, ite_true] at this
    omega
  · -- and round again
    obtain ⟨i, h1, h2, h4⟩ := round (n := cnt (W.st t) 5835 I - 1) (by rw [total]; omega)
    have hi : i < (W.runs t).length := by omega
    have g1 : W.pc t (i + 1) = 5835 := by
      by_contra hne
      have := (took_br hi h2 b3 b4).2 hne
      have hr := Lachesis.MegaMoeEightGpus.rows_at hi.le (past i) (by omega)
      simp only [Term.eval, op_add, op_lt, op_shl _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), hr, twice_mod hR, h4] at this
      have := ite01 this
      omega
    have g5 : i + 1 < I := by
      rcases Nat.lt_or_eq_of_le (show i + 1 ≤ I from h1) with h | h
      · exact h
      · rw [h, hIp] at g1; cases g1
    -- the last visit's round is the last
    obtain ⟨-, g6, -⟩ := half_is (W := W) (t := t) (i := i) hi.le (past i) (by omega)
    have := T.cnt_mono (K := 5835) (show i + 1 + 1 ≤ I from g5)
    have g7 : cnt (W.st t) 5835 (i + 1) = cnt (W.st t) 5835 i := by simp only [cnt, show (W.st t i).pc = 6481 from h2]; simp
    simp only [cnt, show (W.st t (i + 1)).pc = 5835 from g1, ite_true] at this
    simp only [cnt] at g7
    omega

/-- **Every number of the output is stored**: which lane does, and where in its half row. -/
theorem out_there (F : Finished W) {x : Nat} (hx : x < 14336 * k.rows) : ∃ (e : W.E) (t : Thread k) (i n q b : Nat), Stores W e t i n q ∧ b < 4 ∧ x = outO W t i n + 4 * q + b ∧ W.ρ t i 164000 = x / 7168 := by
  obtain ⟨-, -, -, -, hR⟩ := out_room W
  obtain ⟨h, hh⟩ : ∃ h, h = x / 7168 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = x % 7168 / 512 := ⟨_, rfl⟩
  obtain ⟨t, t1, t2, t3⟩ := W.thread (h % 1184 % 148) (8 + h % 1184 / 148) (x % 512 / 16) (by omega) (by omega) (by omega)
  have hn8 : n < 14 := by omega
  have hrow : 148 * (wp t - 8) + t.1.val + 1184 * (h / 1184) = h := by omega
  obtain ⟨I, h1, h2, h3⟩ := round_there (t := t) F.runs F.sound F.complete (by omega) (q := h / 1184) (by omega)
  rw [hrow] at h3
  obtain ⟨p, hp⟩ : ∃ p, outLs[n]? = some p := ⟨_, List.getElem?_eq_getElem (by exact hn8)⟩
  have hr := (by decide : ∀ p ∈ outLs, 6367 < p ∧ p < 6481) _ (List.mem_of_getElem? hp)
  obtain ⟨hst, hst2⟩ := (W.way t).stretch h1.le (show (W.st t I).pc = 6481 from h2) (by decide)
  rw [last_brs.2.2.2] at hst hst2
  have hpc : W.pc t (I - (6481 - p)) = p := by
    have := hst2 (6481 - p) (by omega); exact this.trans (by omega)
  obtain ⟨i, hi⟩ : ∃ i, I - (6481 - p) = i := ⟨_, rfl⟩
  rw [hi] at hpc
  have hil : i < (W.runs t).length := by omega
  have past : ∀ i, W.Past t i := fun i j _ => W.done_of F.runs t j
  have hρ : W.ρ t i 164000 = h := by
    rw [← h3]
    exact ((W.way t).hold (H := 5835) (v := 164000) (fun q hq ho => by
      have := List.all_eq_true.1 own5835 q (List.mem_range.2 hq)
      rw [ho] at this; simpa using this) (by decide) (show i ≤ I by omega) h1.le fun m a b h => by
        have := hst2 (I - m) (by omega)
        rw [show I - (I - m) = m by omega, h] at this; omega).symm
  have hv := done_valid F.told hil (W.done_of F.runs t i)
  have hrec := store_rec hil (past i) (by rw [hpc]; exact hp) hv
  have hq4 : x % 16 / 4 < 4 := by omega
  have hown : ownAt W.X.all t i 0 (x % 16 / 4) = some (.acc ⟨outQ k (outO W t i n + 4 * (x % 16 / 4)), .write .weak (W.ρ t i (ans (wordL n (x % 16 / 4)) 0) % 2 ^ 32)⟩) :=
    (own_of (runs := W.X.all) (List.getElem?_eq_getElem hil)).2 (by rw [hrec]; simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, List.getElem?_range hq4, Option.map_some])
  obtain ⟨e, he⟩ := W.done_of F.runs t i hown
  exact ⟨e, t, i, n, x % 16 / 4, x % 4, ⟨hil, past i, by rw [hpc]; exact hp, hq4, hv, he⟩, by omega, by unfold outO; rw [hρ, t3]; omega, by rw [hρ, hh]⟩
/-- **Whoever writes the output is of the launch.** -/
theorem out_mine {e : W.E} (hw : W.H.Writes e) (hi : ¬W.H.IsInit e) {b : Nat} (hl : W.H.In e (tenOf k .output b)) : W.Mine e := by
  obtain ⟨n, hn⟩ := Run.of_some hi
  obtain ⟨κ', rfl, j, r, hk | hk⟩ := Run.of_cases hn
  · obtain ⟨h1, -⟩ := Run.writer_region r.isLt (hk ▸ hn) hw hl
    have := r.isLt; unfold MegaMoeEightGpus.own at h1; omega
  · have h' := W.X.ksetup hk r.isLt
    have hM : (W.X.at (k := ⟨k.S, κ'⟩) h').Mine e := Run.mine_iff.2 hn
    obtain ⟨l0, hK, e0⟩ := hM.kind (.inr hw) hl
    obtain ⟨a, rfl, hm⟩ := named_heap e0.symm hK.mark
    have ha : a < 17 := by
      have hlen : (⟨k.S, κ'⟩ : Job).ℓ.allocs.length = 17 := by
        have := congrArg List.length h'.host.tensors
        exact (List.length_map ..).symm.trans (this.trans (by rw [List.length_append, List.length_replicate, List.length_map]; rfl))
      rcases hK with (⟨c, -, o, -, h⟩ | ⟨c, -, x, -, y, -, h⟩ | ⟨c, -, h | h⟩) | ⟨q, -, y, h⟩ | ⟨i, y, h1, h⟩ | ⟨p, h, hp⟩
      · rw [sm_def] at h; cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h; omega
      · cases h; cases hp
    have h8 : (⟨k.S, κ'⟩ : Job).g.memory a = _ := h'.host.memories a ha
    rw [hm] at h8
    split at h8
    · unfold MegaMoeEightGpus.own at h8; omega
    · have e1 := h'.number
      have e2 := W.set.number
      have : κ' = k.κ := Fin.ext (by unfold MegaMoeEightGpus.own at h8; rw [← e1, ← e2] at h8; change 8 + 9 * k.κ.val + 0 = 8 + 9 * κ'.val + (a - 8) at h8; omega)
      subst this
      exact (Run.mine_iff (h := W.set)).2 hn

/-- **A store of the output is the byte's last write**: nobody else writes there. -/
theorem out_last (T : ToldAll W) {e : W.E} {t : Thread k} {i n q b : Nat} (S : Stores W e t i n q) (hb : b < 4) : Last W.H e (byte (tensor k.j k.r .output) (outO W t i n + 4 * q + b)) ∧ (W.H.fp e)[b]? = some (byte (tensor k.j k.r .output) (outO W t i n + 4 * q + b)) := by
  have hw : W.H.Writes e := by simp [Exec.Writes, Exec.acc?, S.ev, Op.writes, Op.mapR]
  have hf : (W.H.fp e)[b]? = some (byte (tensor k.j k.r .output) (outO W t i n + 4 * q + b)) := by
    rw [fp_own S.ev]
    simp only [outQ, Ev.fp, List.map_map, List.getElem?_map, List.getElem?_range hb, Option.map_some, Function.comp]
    refine congrArg some ?_
    change k.byte (k.own _) = _
    rw [k.byte_heap, mem_eight W.set]; rfl
  have hin := List.mem_of_getElem? hf
  have hM : W.Mine e := ⟨t, by simp [Exec.thOf, S.ev]⟩
  refine ⟨⟨hw, hin, fun e' hl' hco => ?_⟩, hf⟩
  have hw' : W.H.Writes e' := (W.ha.wf.co_wf _ _ hco).2.1
  have hne : e ≠ e' := fun h => W.ha.wf.co_irrefl _ (h ▸ hco)
  by_cases hi : W.H.IsInit e'
  · exact W.ha.co_cycle hco (W.ha.wf.co_init e' e hi hw ⟨_, hl', hin⟩ hne.symm)
  · obtain ⟨t', i', n', q', S', b', hb', h1⟩ := out_use W.cp_tails T (out_mine hw' hi hl') (.inr hw') hl'
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := out_same S.lt S.past S.line S'.lt S'.past S'.line S.el S'.el hb hb' h1
    exact hne (own_same S.ev S'.ev (q := q) fun m hm => store_place S hm)
end World
end Lachesis.MegaMoeEightGpus

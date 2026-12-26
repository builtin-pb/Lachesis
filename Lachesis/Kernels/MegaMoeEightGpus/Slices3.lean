import Kernels.MegaMoeEightGpus.Slices2

/-! # Who has heard a mark, and who has heard them all

What a poll of a tile's word finds has been made by a chain of updates (`Chain`, SlicesW), from the 0 on that the calls before have left: the clearings of this call come after every poll. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- An update of the word at `a`, made at line `U`. -/
def UpdAt (W : World k C) (U a s : Nat) (e : W.E) : Prop := ∃ u m w A n v, W.pc u m = U ∧ W.H.ev e = .own u (u, m) 0 (.acc ⟨MegaMoeEightGpus.bytesOf k k.r a s, .rmw (.strong (.relaxed, w) .gpu) (.atom A [n] s) none v⟩)
/-- An access of the word at `a` that reads it, for the GPU, before all clearings. -/
def SeesAt (W : World k C) (a s : Nat) (e : W.E) : Prop := ∃ (t : Thread k) (i j : Nat) (op : Op Empty .thread), W.H.ev e = .own t (t, i) j (.acc ⟨MegaMoeEightGpus.bytesOf k k.r a s, op⟩) ∧ op.scope? = some .gpu ∧ op.reads = true ∧ W.H.proxy e = .generic ∧
  ∀ {z : W.E} {u : Thread k} {i' j' : Nat} {y : Ev Loc}, W.H.ev z = .own u (u, i') j' y → Aft W u i' → W.H.tcgen05 z = false → W.H.BasePath e z
/-- What an update makes of a number. -/
def makes (W : World k C) (e : W.E) (n : Nat) : Nat := match W.H.ev e with | .own _ _ _ (.acc ⟨_, .rmw _ (.atom A xs s) _ _⟩) => A.apply (n % 2 ^ (8 * s)) xs % 2 ^ (8 * s) | _ => 0

/-- **Each of these words is a chain.** -/
theorem word_chain (S : Sums W) (TN : ToldAll W) (O : Opened W) {lo hi s U P : Nat} (h : (lo, hi, s, U, P) ∈ wordsT) {a : Nat} (h1 : lo ≤ a) (h2 : a + s ≤ hi) (ha : a % s = 0) : Chain W.H (wordAt k.r a s) (W.UpdAt U a s) (W.SeesAt a s) W.makes := by
  have hs : (s = 4 ∨ s = 8) ∧ 37632 ≤ lo ∧ hi ≤ 21140224 ∧ zeroSt U = false := (by decide +kernel : ∀ x ∈ wordsT, (x.2.2.1 = 4 ∨ x.2.2.1 = 8) ∧ 37632 ≤ x.1 ∧ x.2.1 ≤ 21140224 ∧ zeroSt x.2.2.2.1 = false) _ h
  obtain ⟨hs, h3, h4, hz⟩ := hs
  have hg := W.set.gpu
  have use : ∀ {e : W.E} {o : Nat}, W.Mine e → W.H.IsMemOp e → W.H.In e (buf k o) → a ≤ o ∧ o < a + s → ∃ t i j op, W.Use U P s o e t i j a op := fun me hm hl ho => by
    obtain ⟨t, i, j, a', op, X⟩ := use_of S TN h (by omega) (by omega) me hm hl
    obtain rfl := one_word hs X.al ha X.at_ ho
    exact ⟨t, i, j, op, X⟩
  have sees : ∀ {e : W.E}, W.UpdAt U a s e → W.SeesAt a s e := fun {e} he0 => by
    obtain ⟨u, m, w, A, n, v, hpc, he⟩ := he0
    have hin : W.H.In e (buf k a) := by unfold Exec.In; rw [fp_word hg he]; exact mem_word.2 ⟨0, by omega, rfl⟩
    obtain ⟨t, i, j, op, X⟩ := use (o := a) ⟨u, by simp [Exec.thOf, he]⟩ (.inr (by simp [Exec.Writes, Exec.acc?, he, Op.writes])) hin (by omega)
    have hX := X.ev
    have hn : ¬(op = .write .weak 0 ∧ Aft W t i ∧ zeroSt (W.pc t i) = true) := by
      rintro ⟨rfl, -⟩; rw [he] at hX; injection hX with _ _ _ hX; injection hX with hX; injection hX with _ hX; cases hX
    obtain ⟨g1, g2, g3, -, g4⟩ := use_before S O h X hn
    exact ⟨t, i, j, op, hX, g1, g2, g3, g4⟩
  refine ⟨word_ne (by omega), fun l hl => ?_, fun {e} hee => ?_, fun {e} he => ⟨sees he, ?_⟩, fun {x e} hx he => ?_, fun {w l e} he hrf => ?_⟩
  · obtain ⟨b, -, rfl⟩ := mem_word.1 hl
    rw [space_global]; rfl
  · obtain ⟨t, i, j, op, he, -, hr, -⟩ := hee
    exact ⟨by simpa [Exec.Reads, Exec.acc?, he] using hr, fp_word hg he⟩
  · obtain ⟨u, m, w, A, n, v, hpc, he⟩ := he
    refine ⟨by simp [Exec.Writes, Exec.acc?, he, Op.writes], not_init_own he, fun x hx => ?_⟩
    obtain rfl : v = .num x := by simpa [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR] using hx
    rw [word_length]
    refine ⟨by unfold makes; rw [he]; exact Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
    simp only [Exec.wv, he, Exec.acc?, Op.mapR, Upd.eval, makes]; rfl
  · obtain ⟨u, m, w, A, n, v, -, hx⟩ := hx
    obtain ⟨t, i, j, op, he, g1, -⟩ := he
    exact tile_strong hx he rfl g1
  · obtain ⟨t, i, j, op, he, g1, g2, g3, g4⟩ := he
    obtain ⟨hw, hr, hl, hl'⟩ := W.ha.wf.rf_wf _ _ _ hrf
    have hl0 := hl'
    unfold Exec.In at hl0
    rw [fp_word hg he] at hl0
    obtain ⟨b, hb, rfl⟩ := mem_word.1 hl0
    have me : W.Mine e := ⟨t, by simp [Exec.thOf, he]⟩
    have hO : Stands W (a + b) 1 0 := O.zeros _ (by omega) (.inr (.inr ⟨by omega, by omega⟩))
    rcases stands_old (uses_all W) hO Nat.one_pos (by unfold MegaMoeEightGpus.Shared; have e1 : At.token = 165449472 := rfl; omega) me hrf with mw | ⟨q1, q2⟩
    · left
      obtain ⟨u, m, j', op', X⟩ := use mw (.inr hw) hl (by omega)
      have hX := X.ev
      rcases X.how with ⟨rfl, q, -⟩ | ⟨q, rfl, w', A, x, b', v, y, -, -, -, rfl⟩ | ⟨-, -, o0, c, v, rfl | rfl, -⟩
      · exact (W.ha.not_cause_rf hrf (W.ha.base_cause (g4 hX q (by simp [Exec.tcgen05, hX])) g3 (proxy_own hX (by simp)) (same_addr he hX))).elim
      · exact ⟨u, m, w', A, _, v, q, hX⟩
      · simp [Exec.Writes, Exec.acc?, hX, Op.writes, Op.mapR] at hw
      · simp [Exec.Writes, Exec.acc?, hX, Op.writes, Op.mapR] at hw
    · exact .inr ⟨fun i hi => by have h0 := q1.2.2 i hi; simpa using h0, fun x hx => by
        obtain ⟨u, m, w', A, n, v, -, hx⟩ := hx
        exact q2 x ⟨u, by simp [Exec.thOf, hx]⟩ (by simp [Exec.Writes, Exec.acc?, hx, Op.writes]) (by unfold Exec.In; rw [fp_word hg hx]; exact mem_word.2 ⟨b, hb, rfl⟩)⟩

theorem no_init (W : World k C) : Set.Finite {e | ¬W.H.IsInit e} := W.X.fin

/-- An update that has reached an acquiring poll by the word comes before it. -/
theorem hop_sync {a q : W.E} {t u : Thread k} {r r' : k.Th × Nat} {j j' : Nat} {fp : List Loc} {A : AtomOp} {n s : Nat} {v v' : Val} {c : Cond} (h1 : W.H.ev a = .own u r j (.acc ⟨fp, .rmw (.strong (.relaxed, .release) .gpu) (.atom A [n] s) none v⟩)) (h2 : W.H.ev q = .own t r' j' (.acc ⟨fp, .read (.strong .acquire .gpu) (.wait c) v'⟩)) (h : Relation.TransGen W.H.Hop a q) : W.H.BasePath a q := by
  have hne : a ≠ q := by rintro rfl; rw [h1] at h2; cases h2
  exact (Exec.Sync.of_obs (.inl h) (by simp [Exec.rel, Exec.acc?, h1, Op.rel]) (Exec.heads_own h2 rfl fun _ => rfl) (by simp [Exec.acq, Exec.acc?, h2, Op.acq]) (tile_strong h1 h2 rfl rfl) hne).base (not_restrictedFence_acc h1) (not_restrictedFence_acc h2)

/-- A poll of one of the words sees it. -/
theorem poll_sees (S : Sums W) (TN : ToldAll W) (O : Opened W) {lo hi s U P : Nat} (h : (lo, hi, s, U, P) ∈ wordsT) {a : Nat} (h1 : lo ≤ a) (h2 : a + s ≤ hi) (ha : a % s = 0) {t : Thread k} {i j : Nat} {e : W.E} {sm : Strength Rd} {c : Cond} {v : Val} (he : W.H.ev e = .own t (t, i) j (.acc ⟨MegaMoeEightGpus.bytesOf k k.r a s, .read sm (.wait c) v⟩)) : W.SeesAt a s e := by
  have hs : s = 4 ∨ s = 8 := (by decide : ∀ x ∈ wordsT, x.2.2.1 = 4 ∨ x.2.2.1 = 8) _ h
  have hin : W.H.In e (buf k a) := by unfold Exec.In; rw [fp_word W.set.gpu he]; exact mem_word.2 ⟨0, by omega, rfl⟩
  obtain ⟨t', i', j', a', op, X⟩ := use_of S TN h h1 (by omega) (e := e) ⟨t, by simp [Exec.thOf, he]⟩ (.inl (by simp [Exec.Reads, Exec.acc?, he, Op.reads])) hin
  obtain rfl := one_word hs X.al ha X.at_ (o := a) (by omega)
  have hX := X.ev
  have hn : ¬(op = .write .weak 0 ∧ Aft W t' i' ∧ zeroSt (W.pc t' i') = true) := by
    rintro ⟨rfl, -⟩; rw [he] at hX; injection hX with _ _ _ hX; injection hX with hX; injection hX with _ hX; cases hX
  obtain ⟨g1, g2, g3, -, g4⟩ := use_before S O h X hn
  exact ⟨t', i', j', op, hX, g1, g2, g3, g4⟩

/-- **Whose bits a poll of a tile's word has**: each bit that is up is of a mark that comes before the poll. -/
theorem bit_heard (S : Sums W) (TN : ToldAll W) (O : Opened W) {t : Thread k} {i j b q n : Nat} {e : W.E} {c : Cond} (hb : b < 640) (he : W.H.ev e = .own t (t, i) j (.acc ⟨MegaMoeEightGpus.bytesOf k k.r (8426240 + 8 * b) 8, .read (.strong .acquire .gpu) (.wait c) (.num n)⟩)) (hq : n.testBit q = true) :
    ∃ s w u m, W.MarkAt b s w u m ∧ 2 * s + rk u = q ∧ W.H.BasePath w e := by
  have hT : (8426240, 8431360, 8, 5183, 1387) ∈ wordsT := .tail _ (.tail _ (.head _))
  have hC := word_chain S TN O hT (a := 8426240 + 8 * b) (by omega) (by omega) (by omega)
  have mark : ∀ {a : W.E}, W.UpdAt 5183 (8426240 + 8 * b) 8 a → ∃ s u m, W.MarkAt b s a u m := fun {a} ha0 => by
    obtain ⟨u, m, w, A, x, v, hpc, ha⟩ := ha0
    obtain ⟨b', s, hb', hM⟩ := mark_is S ha hpc
    obtain ⟨v', ha'⟩ := hM.2.2.2.2
    have h1 : wordAt k.r (8426240 + 8 * b) 8 = wordAt k.r (8426240 + 8 * b') 8 := (fp_word W.set.gpu ha).symm.trans (fp_word W.set.gpu ha')
    obtain ⟨-, h2⟩ := word_get (m := k.r) (off := 8426240 + 8 * b') (n := 8) (i := 0) (l := (none, .heap k.r (8426240 + 8 * b + 0))) (by rw [← h1]; rfl)
    injection h2 with _ h2; injection h2 with _ h2
    obtain rfl : b = b' := by omega
    exact ⟨s, u, m, hM⟩
  obtain ⟨a, h1, ⟨s, u, m, hM, hqs⟩, h3⟩ := hC.marks W.ha (no_init W) (q := q) (bit := fun a => ∃ s u m, W.MarkAt b s a u m ∧ 2 * s + rk u = q) (fun {a x} ha hx => by
    obtain ⟨s, u, m, hM⟩ := mark ha
    obtain ⟨v, hev⟩ := hM.2.2.2.2
    by_cases hs : 2 * s + rk u = q
    · exact .inl ⟨s, u, m, hM, hs⟩
    right
    have hq64 : q < 64 := by
      by_contra hc
      unfold makes at hx
      rw [hev] at hx
      rw [Nat.testBit_lt_two_pow ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) (show 8 * 8 ≤ q by omega)))] at hx; cases hx
    have e1 : W.makes a x = AluOp.apply (.xor 64) [x % 2 ^ 64, 2 ^ (2 * s + rk u)] % 2 ^ 64 := by unfold makes; rw [hev]; rfl
    rw [e1, op_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_of_ne hs] at hx
    simpa [hq64] using hx) (poll_sees S TN O hT (by omega) (by omega) (by omega) he) (by simp [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR]) hq
  obtain ⟨v, hev⟩ := hM.2.2.2.2
  exact ⟨s, a, u, m, hM, hqs, hop_sync hev he h3⟩

theorem count_line : soleOk 5165 5176 = true ∧ onceOk 3436 [5176] [(5177, 5178), (5187, 5189), (3428, 3437)] = true := by decide +kernel
/-- **A slice of the shared expert's is counted once by each block of its pair**: its task is told once, and one lane counts it. -/
theorem counted_once (S : Sums W) (O : Opened W) {b s : Nat} {w w' : W.E} {u u' : Thread k} {m m' : Nat} (h : W.CountAt b s w u m) (h' : W.CountAt b s w' u' m') (hr : rk u = rk u') : w = w' := by
  obtain ⟨a1, a2, -, ⟨n, a3, a4⟩, v, a5⟩ := h
  obtain ⟨b1, b2, -, ⟨n', b3, b4⟩, v', b5⟩ := h'
  obtain ⟨c1, rfl⟩ := job_once (uses_all W) S O a4 b4 (by decide)
  have hc : u.1 = u'.1 := Fin.ext (by unfold ld at c1; unfold rk at hr; omega)
  have hm : Mate u u' := ⟨hc, a2.trans b2.symm⟩
  obtain rfl := soles hm (ev_len a5) (ev_len b5) a1 b1 (W.clean (past_of a5)) (W.clean (past_of b5)) count_line.1 count_line.1
  have hK := epi_lp (t := u) (by omega)
  have a3 : cnt (W.st u) (lp u).K m = n + 1 := a3
  have b3 : cnt (W.st u) (lp u).K m' = n + 1 := b3
  obtain rfl : m = m' := (W.way u).once_eq count_line.2 (ev_len a5) (ev_len b5) (by rw [show (W.st u m).pc = 5176 from a1]; exact .head _) (by rw [show (W.st u m').pc = 5176 from b1]; exact .head _) (by rw [← hK]; omega)
  obtain ⟨_, _, rc, e, hr, hx⟩ := own_pos a5
  cases e
  have hv := valid_of_ev a5 (by simp) hr
  obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
  have hl := (congrArg line a1).trans line5176.1
  obtain ⟨told, pick, hs⟩ := (W.nx hr).step_of (show line (W.st u m).pc = _ from hl) hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨_, -, ls, g2, ys, -, _, -, rfl, -⟩ := hs
  have hlen : ls.length = 1 := by
    simp only [Env.elems, List.range_one, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at g2
    obtain ⟨_, -, _, -, _, rfl, rfl⟩ := g2; rfl
  obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 hlen
  exact own_one hr (y := _) (by rfl) a5 b5

theorem all_pairs (S : Finset (Nat × Nat)) (h : ∀ x ∈ S, x.1 < 24 ∧ x.2 < 2) (hc : 48 ≤ S.card) {s r : Nat} (hs : s < 24) (hr : r < 2) : (s, r) ∈ S := by
  have h1 : S ⊆ Finset.range 24 ×ˢ Finset.range 2 := fun x hx => by rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; exact h x hx
  rw [Finset.eq_of_subset_of_card_le h1 (by rw [Finset.card_product, Finset.card_range, Finset.card_range]; exact hc)]
  exact Finset.mem_product.2 ⟨Finset.mem_range.2 hs, Finset.mem_range.2 hr⟩

/-- **Who has read 48 on a tile of the shared expert has heard of each of its slices, of both blocks.** -/
theorem all_counted (S : Sums W) (TN : ToldAll W) (O : Opened W) {t : Thread k} {i j b n : Nat} {e : W.E} {c : Cond} (hb : b < 640) (he : W.H.ev e = .own t (t, i) j (.acc ⟨MegaMoeEightGpus.bytesOf k k.r (21009152 + 4 * b) 4, .read (.strong .acquire .gpu) (.wait c) (.num n)⟩)) (hn : n % 2 ^ 32 = 48) {s r : Nat} (hs : s < 24) (hr : r < 2) :
    ∃ w u m, W.CountAt b s w u m ∧ rk u = r ∧ W.H.BasePath w e := by
  classical
  have hT : (21009152, 21013472, 4, 5176, 1348) ∈ wordsT := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have hC := word_chain S TN O hT (a := 21009152 + 4 * b) (by omega) (by omega) (by omega)
  have cnt_ : ∀ {a : W.E}, W.UpdAt 5176 (21009152 + 4 * b) 4 a → ∃ s u m, W.CountAt b s a u m := fun {a} ha0 => by
    obtain ⟨u, m, w, A, x, v, hpc, ha⟩ := ha0
    obtain ⟨b', s, hb', hM⟩ := count_is S ha hpc
    obtain ⟨v', ha'⟩ := hM.2.2.2.2
    have h1 : wordAt k.r (21009152 + 4 * b) 4 = wordAt k.r (21009152 + 4 * b') 4 := (fp_word W.set.gpu ha).symm.trans (fp_word W.set.gpu ha')
    obtain ⟨-, h2⟩ := word_get (m := k.r) (off := 21009152 + 4 * b') (n := 4) (i := 0) (l := (none, .heap k.r (21009152 + 4 * b + 0))) (by rw [← h1]; rfl)
    injection h2 with _ h2; injection h2 with _ h2
    obtain rfl : b = b' := by omega
    exact ⟨s, u, m, hM⟩
  obtain ⟨F, n', h1, h2, h3⟩ := hC.count W.ha (no_init W) (amt := fun _ => 1) (m := 2 ^ 32) (fun {a x} ha => by
    obtain ⟨s, u, m, hM⟩ := cnt_ ha
    obtain ⟨v, hev⟩ := hM.2.2.2.2
    have e1 : W.makes a x = AluOp.apply (.add 32) [x % 2 ^ 32, 1] % 2 ^ 32 := by unfold makes; rw [hev]; rfl
    rw [e1, op_add]; omega) (poll_sees S TN O hT (by omega) (by omega) (by omega) he)
  obtain rfl : n = n' := Val.num.inj ((show W.H.rv e = .num n by simp [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR]).symm.trans h1)
  have hF : 48 ≤ F.card := by
    simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one] at h3
    have := Nat.mod_le F.card (2 ^ 32)
    omega
  -- each of them is another slice, or of the other block
  have pick : ∀ a : F, ∃ x : Nat × Nat, (x.1 < 24 ∧ x.2 < 2) ∧ ∃ u m, W.CountAt b x.1 a.1 u m ∧ rk u = x.2 := fun a => by
    obtain ⟨s, u, m, hM⟩ := cnt_ (h2 a.1 a.2).1
    exact ⟨(s, rk u), ⟨hM.2.2.1, rk_lt u⟩, u, m, hM, rfl⟩
  choose f f1 f2 using pick
  have inj : Function.Injective f := fun a a' haa => by
    obtain ⟨u, m, hM, hu⟩ := f2 a
    obtain ⟨u', m', hM', hu'⟩ := f2 a'
    rw [← haa] at hM' hu'
    exact Subtype.ext (counted_once S O hM hM' (hu.trans hu'.symm))
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (all_pairs (Finset.univ.image f) (fun x hx => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact f1 a) (by rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe]; exact hF) hs hr)
  obtain ⟨u, m, hM, hu⟩ := f2 a
  rw [ha] at hM hu
  obtain ⟨v, hev⟩ := hM.2.2.2.2
  exact ⟨a.1, u, m, hM, hu, hop_sync hev he (h2 a.1 a.2).2⟩
end World
end Lachesis.MegaMoeEightGpus

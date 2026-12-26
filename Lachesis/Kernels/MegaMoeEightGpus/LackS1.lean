import Kernels.MegaMoeEightGpus.Gate
import Kernels.MegaMoeEightGpus.Slices3

/-! # What a word that updates count or mark holds where a kernel has stopped

While nobody has cleared it, the launch writes such a word only by its updates; so its last write is the last update of all, and leaves what all of them together make of nothing (`word_end`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j : Nat} {a : Access Loc Empty .thread}

namespace World
/-- A poll at which a thread halts is not done. -/
theorem Halts.undone (hh : W.Halts t i j a) {l : List Loc} {s : Strength Rd} {c : Cond} {u0 u1 : Val} (hr : (W.runs t)[i]? = some ⟨[[.acc ⟨l, .read s (.test c) u0⟩], [.acc ⟨l, .read s (.wait c) u1⟩]], []⟩) : ¬W.Done t i := fun hd => by
  obtain ⟨m, hm⟩ := hh.at_
  replace hm := (own_of hr).1 hm
  have hbl := hh.blocks
  obtain ⟨rfl, rfl⟩ : j = 1 ∧ a = ⟨l, .read s (.wait c) u1⟩ := by
    match j, m, hm with
    | 0, 0, hs => simp at hs; subst hs; cases hbl
    | 0, n + 1, hs => simp at hs
    | 1, 0, hs => simp at hs; exact ⟨rfl, hs.symm⟩
    | 1, n + 1, hs => simp at hs
    | j + 2, _, hs => simp at hs
  obtain ⟨e, he⟩ := hd ((own_of hr).2 (by rfl) : ownAt W.X.all t i 1 0 = some (.acc ⟨l, .read s (.wait c) u1⟩))
  exact hh.absent hr (by rfl) he

/-- **Nobody is behind the farewell while a lane of a loader's warp waits before it.** -/
theorem none_aft (S : W.Stuck) (h4 : 4 ≤ wp t ∧ wp t < 8) (hd : ¬W.Done t i) (hF : W.Fore t i) {e : W.E} {i2 j2 : Nat} {y : Ev Loc} (he : W.H.ev e = .own u (u, i2) j2 y) : ¬W.Aft u i2 := fun ha => by
  obtain ⟨I, g1, g2, g3⟩ := all_gone S.uses S.opened.begins he ha t h4.1
  unfold Fore at hF
  rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hF
  rcases Nat.lt_trichotomy I i with h1 | h1 | h1
  · have := cntL_mono (L := barLs 9) (st := W.st t) (show I + 1 ≤ i from h1)
    simp only [cntL] at this; rw [ite_eq_left (show (W.st t I).pc ∈ barLs 9 from g3)] at this; omega
  · exact hF.2 (h1 ▸ g3)
  · exact hd (g2 i h1)

/-- Where each last write leaves nothing, the word holds 0. -/
theorem holding_zero (S : W.Stopped) {fp : List Loc} {x : Val} (h1 : W.X.Holding fp x) (h8 : ∀ l ∈ fp, (W.H.space l).bits = 8) (hz : ∀ w l, l ∈ fp → W.LastW w l → LeavesNone W.H w l) : x = .num 0 := by
  have hsum : ∀ fp : List Loc, (∀ l ∈ fp, (W.H.space l).bits = 8) → (fp.map fun l => (W.H.space l).bits).sum = 8 * fp.length := fun fp => by
    induction fp with
    | nil => intro _; rfl
    | cons x xs ih => intro hx; rw [List.map_cons, List.sum_cons, hx x (List.mem_cons_self ..), ih fun l hl => hx l (List.mem_cons_of_mem _ hl), List.length_cons]; ring
  rcases h1 with ⟨ho, w, l, ⟨h3, h4⟩, rfl⟩ | ⟨⟨n', rfl, h3⟩, h4⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h4.2.1
    have h5 := hz w l h3 h4 i hi
    have ho : (W.H.wv w).obj = true := ho
    cases hx : W.H.wv w <;> rw [hx] at h5 ho <;> first | cases h5 | cases ho
  · rw [show (fp.map fun l => (W.X.H.space l).bits).sum = _ from hsum fp h8, pow_mul] at h3
    refine congrArg Val.num (Nat.le_zero.1 (byte_le h3 fun i hi => .inr ?_))
    have h9 : (W.X.H.space fp[i]).bits = 8 := h8 _ (List.getElem_mem hi)
    obtain ⟨w, hw⟩ := S.last_ fp[i]
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hw.2.1
    have := (h4 w fp[i] ⟨List.getElem_mem hi, hw⟩).2 i j 0 (List.getElem?_eq_getElem hi) hj (by rw [h9]; exact hz w _ (List.getElem_mem hi) hw j hj)
    rw [h9] at this
    have := Option.some.inj this
    rw [bits8] at this
    rw [this]; simp

open Classical in
/-- **What such a word holds in the end**: what its updates, all of them, one after another make of 0. -/
theorem word_end (S : W.Stuck) (h : W.Rests t i) (late : ∀ {z : W.E} {u : Thread k} {i' j' : Nat} {y : Ev Loc}, W.H.ev z = .own u (u, i') j' y → W.Aft u i' → W.H.tcgen05 z = false → False)
    {lo hi s U P : Nat} (hT : (lo, hi, s, U, P) ∈ wordsT) {b0 : Nat} (h1 : lo ≤ b0) (h2 : b0 + s ≤ hi) (hal : b0 % s = 0) {x : Val} (hv : W.X.Holding (wordAt k.r b0 s) x)
    {Q : Finset W.E → Nat → Prop} (h0 : Q ∅ 0) (step : ∀ {x : W.E} {B : Finset W.E} {n : Nat}, W.UpdAt U b0 s x → x ∉ B → (∀ y ∈ B, W.UpdAt U b0 s y) → Q B n → Q (insert x B) (W.makes x n)) :
    ∃ (A : Finset W.E) (n : Nat), (∀ x, x ∈ A ↔ W.UpdAt U b0 s x) ∧ x = .num n ∧ Q A n := by
  have T := S.tot.toSums
  have hs : (s = 4 ∨ s = 8) ∧ 37632 ≤ lo ∧ hi ≤ 21140224 := (by decide : ∀ x ∈ wordsT, (x.2.2.1 = 4 ∨ x.2.2.1 = 8) ∧ 37632 ≤ x.1 ∧ x.2.1 ≤ 21140224) _ hT
  have hg := W.set.gpu
  have hC := word_chain T S.told S.opened hT h1 h2 hal
  have priv : ∀ b < s, ¬MegaMoeEightGpus.Shared (b0 + b) := fun b hb => by unfold MegaMoeEightGpus.Shared; have e1 : At.token = 165449472 := rfl; omega
  have bits : ∀ l ∈ wordAt k.r b0 s, (W.H.space l).bits = 8 := fun l hl => Run.space_word l hl
  have ne : wordAt k.r b0 s ≠ [] := word_ne (by omega)
  have inU : ∀ {x}, W.UpdAt U b0 s x → ∀ b < s, W.Mine x ∧ W.H.Writes x ∧ W.H.In x (buf k (b0 + b)) := fun {x} hx b hb => by
    obtain ⟨u, m, w, A, n, v, -, he⟩ := hx
    exact ⟨⟨u, by simp [Exec.thOf, he]⟩, by simp [Exec.Writes, Exec.acc?, he, Op.writes], by unfold Exec.In; rw [fp_word hg he]; exact mem_word.2 ⟨b, hb, rfl⟩⟩
  have isU : ∀ {x b}, b < s → W.Mine x → W.H.Writes x → W.H.In x (buf k (b0 + b)) → W.UpdAt U b0 s x := fun {x b} hb mx wx lx => by
    obtain ⟨u, m, j', a', op, X⟩ := use_of T S.told hT (o := b0 + b) (by omega) (by omega) mx (.inr wx) lx
    obtain rfl := one_word hs.1 X.al hal X.at_ (o := b0 + b) (by omega)
    have hX := X.ev
    rcases X.how with ⟨rfl, q, -⟩ | ⟨q, rfl, w', A, x, b', v, y, -, -, -, rfl⟩ | ⟨-, -, o0, c, v, rfl | rfl, -⟩
    · exact (late hX q (by simp [Exec.tcgen05, hX])).elim
    · exact ⟨u, m, w', A, _, v, q, hX⟩
    · simp [Exec.Writes, Exec.acc?, hX, Op.writes, Op.mapR] at wx
    · simp [Exec.Writes, Exec.acc?, hX, Op.writes, Op.mapR] at wx
  obtain ⟨A, hA⟩ : ∃ A : Finset W.E, ∀ x, x ∈ A ↔ W.UpdAt U b0 s x :=
    ⟨W.X.fin.toFinset.filter (W.UpdAt U b0 s), fun x => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨W.X.fin.mem_toFinset.2 (hC.upds h).2.2.1, h⟩⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · -- nobody has updated it: it is as the calls before have left it
    refine ⟨∅, 0, hA, holding_zero S.toStopped hv bits fun w l hl hw => ?_, h0⟩
    obtain ⟨b, hb, rfl⟩ := mem_word.1 hl
    obtain ⟨z, hz⟩ := S.opened.zeros (b0 + b) (by omega) (.inr (.inr ⟨by omega, by omega⟩)) 0 Nat.one_pos
    rw [Nat.add_zero] at hz
    have lv := hz.leaves
    rcases hz.last w hw.1 hw.2.1 with rfl | h3 | ⟨n, h3, -, h5⟩
    · intro i hi; simpa using lv.2.2 i hi
    · exact (hw.2.2 z lv.1 lv.2.1 h3).elim
    exfalso
    rcases Run.mine_only S.uses hg (priv b hb) w hw.1 hw.2.1 with hi | ⟨n', hn'⟩
    · exact h3.not_init hi
    obtain rfl := h3.unique hn'
    rw [(kernel_call hg).1] at h5
    rcases Nat.lt_or_eq_of_le h5 with lt | e
    · obtain ⟨_, _, hh, -⟩ := h
      obtain ⟨e, m, q, he⟩ := Run.ended (t := k.th t) hn' (by
        show Earlier k.κ.val _
        rw [W.set.number]; exact Run.earlier hg lt)
      exact hh.no_exit he
    · exact Finset.notMem_empty _ ((hA w).2 (isU hb (mine_iff.2 (W.set.number ▸ e ▸ hn')) hw.1 hw.2.1))
  · have hc : W.H.CountedOver (wordAt k.r b0 s) A :=
      { ne := ne
        writes := fun w l hw hl hin => by
          obtain ⟨b, hb, rfl⟩ := mem_word.1 hl
          by_cases mw : W.Mine w
          · exact .inr (.inl ((hA w).2 (isU hb mw hw hin)))
          · rcases other_write S.uses (priv b hb) hw hin mw with h | h
            · exact .inl fun x hx => by obtain ⟨i1, i2, i3⟩ := inU ((hA x).1 hx) b hb; exact h x i1 i2 i3
            · exact .inr (.inr fun x hx => by obtain ⟨i1, i2, i3⟩ := inU ((hA x).1 hx) b hb; exact h x i1 i2 i3)
        rmw := fun x hx => by
          obtain ⟨u1, u2, u3, -⟩ := hC.upds ((hA x).1 hx)
          exact ⟨(hC.reads u1).1, u2, (hC.reads u1).2, u3⟩
        atomic := fun x hx y hy => (hC.strong ((hA x).1 hx) (hC.upds ((hA y).1 hy)).1).atomic
        uniform := ⟨8, bits⟩ }
    have wid : ((wordAt k.r b0 s).map fun l => (W.H.space l).bits).sum = 8 * s := by rw [width_sum (k := 8) fun l hl => Run.space_word l hl, word_length]
    have val : ∀ x ∈ A, ∀ n, W.H.rv x = .num n → W.makes x n < 2 ^ (8 * s) ∧ W.H.wv x = .num (W.makes x n) := fun x hx n hn => by
      have := (hC.upds ((hA x).1 hx)).2.2.2 n hn
      rwa [word_length] at this
    have ins : ∀ x, x ∉ A.filter (W.H.co · x) := fun x h => W.ha.wf.co_irrefl x (Finset.mem_filter.1 h).2
    have sub : ∀ x, ∀ y ∈ A.filter (W.H.co · x), W.UpdAt U b0 s y := fun x y hy => (hA y).1 (Finset.mem_filter.1 hy).1
    have all := CountedOver.count W.ha hc (P := fun B v => ∃ n, v = .num n ∧ n < 2 ^ (8 * s) ∧ ((∀ y ∈ B, W.UpdAt U b0 s y) → Q B n)) (fun B v ⟨n, e, l, _⟩ => ⟨n, e, by rw [wid]; exact l⟩)
      (fun x hx hno => by
        refine ⟨0, ?_, Nat.two_pow_pos _, fun _ => h0⟩
        rcases hC.one W.ha (hC.upds ((hA x).1 hx)).1 with h | ⟨y, hy, hop, -⟩
        · exact h
        · obtain ⟨⟨⟨l, hl⟩, -⟩, -⟩ := hop
          exact (hno l y hl ((hA y).2 hy)).elim)
      (fun x hx ⟨n, e, _, q⟩ => ⟨W.makes x n, (val x hx n e).2, (val x hx n e).1, fun _ => step ((hA x).1 hx) (ins x) (sub x) (q (sub x))⟩)
    have lasts : ∀ {w b}, b < s → W.LastW w (buf k (b0 + b)) → w ∈ A ∧ ∀ x ∈ A, x ≠ w → W.H.co x w := fun {w b} hb hw => by
      obtain ⟨m0, w0, l0⟩ := inU ((hA x0).1 hx0) b hb
      refine ⟨(hA w).2 (isU hb (last_mine S.uses h (priv b hb) hw m0 w0 l0) hw.1 hw.2.1), fun x hx hne => ?_⟩
      obtain ⟨-, w1, l1⟩ := inU ((hA x).1 hx) b hb
      exact (W.ha.wf.co_total x w w1 hw.1 ⟨_, l1, hw.2.1⟩ hne).resolve_right (hw.2.2 x w1 l1)
    obtain ⟨w, hw⟩ := S.last_ (buf k (b0 + 0))
    obtain ⟨hwA, hwt⟩ := lasts (by omega) hw
    obtain ⟨n, e, -, q⟩ := all w hwA
    have full : insert w (A.filter (W.H.co · w)) = A := by
      ext x
      rw [Finset.mem_insert, Finset.mem_filter]
      exact ⟨fun h => h.elim (fun h => h ▸ hwA) (·.1), fun h => (Classical.em (x = w)).imp_right fun h' => ⟨h, hwt x h h'⟩⟩
    have key := step ((hA w).1 hwA) (ins w) (sub w) (q (sub w))
    rw [full] at key
    refine ⟨A, _, hA, holding_num S.toStopped hv bits ne (w0 := w) (hC.reads (hC.upds ((hA w).1 hwA)).1).2 (val w hwA n e).2 ?_ fun w' l hl hw2 => ?_, key⟩
    · have := (val w hwA n e).1
      rw [pow_mul] at this
      rw [word_length]; exact this
    · obtain ⟨b, hb, rfl⟩ := mem_word.1 hl
      obtain ⟨h1, h2⟩ := lasts hb hw2
      by_contra hne
      exact W.ha.co_cycle (h2 w hwA (Ne.symm hne)) (hwt w' h1 hne)

/-- **At a halted poll of such a word nobody is behind the farewell**: the first look at it would come before, and reaches nothing. -/
theorem poll_late (S : W.Stuck) {lo hi s U P : Nat} (hT : (lo, hi, s, U, P) ∈ wordsT) {b0 : Nat} (h1 : lo ≤ b0) (h2 : b0 + s ≤ hi) (hal : b0 % s = 0) (hh : W.Halts t i j a) {o0 : Rd} {c : Cond} {u0 u1 : Val}
    (hr : (W.runs t)[i]? = some ⟨[[.acc ⟨MegaMoeEightGpus.bytesOf k k.r b0 s, .read (.strong o0 .gpu) (.test c) u0⟩], [.acc ⟨MegaMoeEightGpus.bytesOf k k.r b0 s, .read (.strong o0 .gpu) (.wait c) u1⟩]], []⟩) {z : W.E} {i' j' : Nat} {y : Ev Loc} (hz : W.H.ev z = .own u (u, i') j' y) (ha : W.Aft u i') (ht : W.H.tcgen05 z = false) : False := by
  have T := S.tot.toSums
  have hs : s = 4 ∨ s = 8 := (by decide : ∀ x ∈ wordsT, x.2.2.1 = 4 ∨ x.2.2.1 = 8) _ hT
  obtain ⟨⟨r, he, no⟩, -⟩ := hh.poll hr
  have hin : W.H.In r (buf k b0) := by unfold Exec.In; rw [fp_word W.set.gpu he]; exact mem_word.2 ⟨0, by omega, rfl⟩
  obtain ⟨t', i1, j1, a', op, X⟩ := use_of T S.told hT h1 (by omega) (e := r) ⟨t, by simp [Exec.thOf, he]⟩ (.inl (by simp [Exec.Reads, Exec.acc?, he, Op.reads])) hin
  have hX := X.ev
  have hn : ¬(op = .write .weak 0 ∧ W.Aft t' i1 ∧ zeroSt (W.pc t' i1) = true) := by
    rintro ⟨rfl, -⟩; rw [he] at hX; injection hX with _ _ _ hX; injection hX with hX; injection hX with _ hX; cases hX
  exact no z ((use_before T S.opened hT X hn).2.2.2.2 hz ha ht)

/-- An update of a tile's word of marks is a mark on it. -/
theorem upd_mark (S : Sums W) {b : Nat} (hb : b < 640) {x : W.E} (h : W.UpdAt 5183 (8426240 + 8 * b) 8 x) : ∃ s u m, W.MarkAt b s x u m := by
  obtain ⟨u, m, w, A, n, v, hpc, ha⟩ := h
  obtain ⟨b', s, hb', hM⟩ := mark_is S ha hpc
  obtain ⟨v', ha'⟩ := hM.2.2.2.2
  have h1 : wordAt k.r (8426240 + 8 * b) 8 = wordAt k.r (8426240 + 8 * b') 8 := (fp_word W.set.gpu ha).symm.trans (fp_word W.set.gpu ha')
  obtain ⟨-, h2⟩ := word_get (m := k.r) (off := 8426240 + 8 * b') (n := 8) (i := 0) (l := (none, .heap k.r (8426240 + 8 * b + 0))) (by rw [← h1]; rfl)
  injection h2 with _ h2; injection h2 with _ h2
  obtain rfl : b = b' := by omega
  exact ⟨s, u, m, hM⟩
/-- An update of a tile's word of the shared expert's counts is a count on it. -/
theorem upd_count (S : Sums W) {b : Nat} (hb : b < 640) {x : W.E} (h : W.UpdAt 5176 (21009152 + 4 * b) 4 x) : ∃ s u m, W.CountAt b s x u m := by
  obtain ⟨u, m, w, A, n, v, hpc, ha⟩ := h
  obtain ⟨b', s, hb', hM⟩ := count_is S ha hpc
  obtain ⟨v', ha'⟩ := hM.2.2.2.2
  have h1 : wordAt k.r (21009152 + 4 * b) 4 = wordAt k.r (21009152 + 4 * b') 4 := (fp_word W.set.gpu ha).symm.trans (fp_word W.set.gpu ha')
  obtain ⟨-, h2⟩ := word_get (m := k.r) (off := 21009152 + 4 * b') (n := 4) (i := 0) (l := (none, .heap k.r (21009152 + 4 * b + 0))) (by rw [← h1]; rfl)
  injection h2 with _ h2; injection h2 with _ h2
  obtain rfl : b = b' := by omega
  exact ⟨s, u, m, hM⟩
end World
end Lachesis.MegaMoeEightGpus

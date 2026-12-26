import Kernels.MegaMoeEightGpus.Farewell4
import Kernels.MegaMoeEightGpus.FarewellCount

/-! # What the word holds, and whoever has seen it turn has heard all blocks -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The top bit that the calls before call `j` have left in the words of the meetings. -/
def bit (C : Calls) (j : Nat) : Nat := 2 ^ 31 * ((C.before + j) % 2)
/-- What the word holds when some blocks have added: the bit that the calls before left, and their numbers. -/
def turned (C : Calls) (j n : Nat) : Nat := (bit C j + n) % 2 ^ 32
theorem turned_add {j n m c : Nat} (h : n % 2 ^ 32 = turned C j m) : (n % 2 ^ 32 + inc c) % 2 ^ 32 = turned C j (inc c + m) := by
  rw [h]; unfold turned; omega
theorem turned_bit {j n : Nat} (h : n < 2 ^ 31) : 2 ^ 31 ≤ turned C j n ↔ (C.before + j) % 2 = 1 := by unfold turned bit; omega
theorem turned_lt (j n : Nat) : turned C j n < 2 ^ 32 := Nat.mod_lt _ (by decide)
theorem turned_all (j : Nat) : turned C j (2 ^ 31) = bit C (j + 1) := by unfold turned bit; omega
theorem high_byte {m x : Nat} (h : m / 256 ^ 3 % 256 = x / 256 ^ 3 % 256) : 2 ^ 31 ≤ m % 2 ^ 32 ↔ 2 ^ 31 ≤ x % 2 ^ 32 := by omega

namespace World
variable {o p : Nat}

/-- What the call finds in the word. -/
theorem gate_opens (hg : (o, p) ∈ gates) (B : Begins W) : Stands W o 4 (bit C k.j) := by
  rcases gate_o hg with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [B.grid, B.grid']
theorem gate_private (hg : (o, p) ∈ gates) {b : Nat} (hb : b < 4) : ¬Shared (o + b) := by
  have := gate_o hg
  unfold Shared At.token At.sharedInner At.size; omega

open Classical in
/-- The blocks' atoms. -/
noncomputable def adds (W : World k C) (o : Nat) : Finset W.E := W.X.fin.toFinset.filter fun e => W.Mine e ∧ W.H.Writes e ∧ ∃ b < 4, W.H.In e (buf k (o + b))

theorem gate_fp {e : W.E} {t : Thread k} {r : k.Th × Nat} {j : Nat} {op : Op Empty .thread} (h : W.H.ev e = .own t r j (.acc ⟨bytesOf k k.r o 4, op⟩)) : W.H.fp e = wordAt k.r o 4 := fp_word W.set.gpu h
theorem gate_adds (hg : (o, p) ∈ gates) {e : W.E} : e ∈ W.adds o ↔ ∃ (t : Thread k) (i : Nat) (v : Val), W.H.ev e = .own t (t, i) 0 (gateE k o t.1 v) ∧ W.pc t i = p ∧ i < (W.runs t).length ∧ W.Past t i := by
  simp only [adds, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, h1, h2, b, h3, h4⟩; exact gate_writer hg h1 h2 h3 h4
  · rintro ⟨t, i, v, h, -⟩
    exact ⟨not_init_own h, ⟨t, by simp [Exec.thOf, h]⟩, by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR], 0, by decide, by rw [Exec.In, gate_fp h]; exact gate_in 0 (by decide)⟩

theorem gate_strong {a b : W.E} {t u : Thread k} {r r' : k.Th × Nat} {j j' : Nat} {fp : List Loc} {x y : Op Empty .thread} (ha : W.H.ev a = .own t r j (.acc ⟨fp, x⟩)) (hb : W.H.ev b = .own u r' j' (.acc ⟨fp, y⟩)) (hx : x.scope? = some .gpu) (hy : y.scope? = some .gpu) : W.H.MorallyStrong a b := by
  have at_ : ∀ {e : W.E} {t : Thread k} {r j x}, W.H.ev e = .own t r j x → W.H.launchAt e = k.κ.val := fun {e t r j x} h => by
    have h1 := W.X.launch (k.th t)
    have h2 : W.H.launchAt e = W.H.launchOf (k.th t) := by unfold Exec.launchAt Exec.cluOf Exec.launchOf Exec.ctaOf; rw [h, show W.H.thOf e = some (k.th t) by simp [Exec.thOf, h]]
    exact h2.trans h1
  have dev : W.H.deviceOf a = W.H.deviceOf b := by unfold Exec.deviceOf; rw [at_ ha, at_ hb]
  exact MorallyStrong.of_acc ha hb (.inr ⟨by simp [ScopeIncludes, Exec.scope?, Exec.acc?, ha, hx, dev], by simp [ScopeIncludes, Exec.scope?, Exec.acc?, hb, hy, dev]⟩) (by rintro v rfl; cases hx) (by rintro v rfl; cases hy)

/-- The word is a counter of these atoms. -/
theorem gate_counted (U : W.X.Each Uses) (hg : (o, p) ∈ gates) : W.H.CountedOver (wordAt k.r o 4) (W.adds o) where
  ne := word_ne (by decide)
  writes w l hw hl hin := by
    obtain ⟨b, hb, rfl⟩ := mem_word.1 hl
    have inA : ∀ a ∈ W.adds o, W.Mine a ∧ W.H.Writes a ∧ W.H.In a (buf k (o + b)) := fun a ha => by
      obtain ⟨t, i, v, h, -⟩ := (gate_adds hg).1 ha
      exact ⟨⟨t, by simp [Exec.thOf, h]⟩, by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR], by rw [Exec.In, gate_fp h]; exact gate_in b hb⟩
    by_cases hm : W.Mine w
    · exact .inr (.inl ((gate_adds hg).2 (gate_writer hg hm hw hb hin)))
    · rcases other_write U (gate_private hg hb) hw hin hm with h | h
      · exact .inl fun a ha => h a (inA a ha).1 (inA a ha).2.1 (inA a ha).2.2
      · exact .inr (.inr fun a ha => h a (inA a ha).1 (inA a ha).2.1 (inA a ha).2.2)
  rmw a ha := by
    obtain ⟨t, i, v, h, -⟩ := (gate_adds hg).1 ha
    exact ⟨by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR], by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR], gate_fp h, not_init_own h⟩
  atomic a ha b hb := by
    obtain ⟨t, i, n, h, -⟩ := (gate_adds hg).1 ha
    obtain ⟨t', i', n', h', -⟩ := (gate_adds hg).1 hb
    exact (gate_strong h h' rfl rfl).atomic
  uniform := ⟨8, fun l hl => Run.space_word l hl⟩

theorem inA (hg : (o, p) ∈ gates) {a : W.E} (ha : a ∈ W.adds o) : W.Mine a ∧ W.H.Reads a ∧ W.H.Writes a ∧ W.H.fp a = wordAt k.r o 4 ∧ ∀ b < 4, W.H.In a (buf k (o + b)) := by
  obtain ⟨t, i, v, h, -⟩ := (gate_adds hg).1 ha
  exact ⟨⟨t, by simp [Exec.thOf, h]⟩, by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR], by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR], gate_fp h, fun b hb => by rw [Exec.In, gate_fp h]; exact gate_in b hb⟩

theorem adds_one (hg : (o, p) ∈ gates) {a b : W.E} (ha : a ∈ W.adds o) (hb : b ∈ W.adds o) (h : (W.H.ctaOf a).2 = (W.H.ctaOf b).2) : a = b := by
  obtain ⟨t, i, n, h1, h2, h3, h4⟩ := (gate_adds hg).1 ha
  obtain ⟨u, j, m, g1, g2, g3, g4⟩ := (gate_adds hg).1 hb
  rw [cta_own h1, cta_own g1] at h
  have w1 := gate_who hg h3 h4 h2
  have w2 := gate_who hg g3 g4 g2
  obtain rfl : t = u := thr_ext h (w1.1.trans w2.1.symm) (w1.2.trans w2.2.symm)
  obtain rfl := gate_once hg h3 g3 h2 g2
  obtain ⟨v, pk, hrec, -⟩ := gate_rec hg h3 h4 h2
  exact own_one (List.getElem?_eq_getElem h3) (by rw [hrec]; rfl) h1 g1
theorem adds_cta (hg : (o, p) ∈ gates) {a : W.E} (ha : a ∈ W.adds o) : (W.H.ctaOf a).2 < 148 := by
  obtain ⟨t, i, n, h1, -⟩ := (gate_adds hg).1 ha
  rw [cta_own h1]; exact W.set.cta t

/-- What the launch reads of the word, when it reads nothing of its own, is what the calls before have left. -/
theorem gate_first (U : W.X.Each Uses) (hg : (o, p) ∈ gates) (B : Begins W) {r : W.E} (hm : W.Mine r) (hr : W.H.Reads r) (hf : W.H.fp r = wordAt k.r o 4) (h0 : ∀ w l, W.H.rf w l r → ¬W.Mine w) : ∃ n, W.H.rv r = .num n ∧ n % 2 ^ 32 = bit C k.j := by
  refine ⟨_, stands_value U (gate_opens hg B) (fun b hb => gate_private hg hb) hm hr hf h0, ?_⟩
  unfold bit; omega

open Classical in
/-- **What an atom finds, and what it leaves**: the bit of the calls before, and the numbers of the blocks before it. -/
theorem gate_holds (U : W.X.Each Uses) (hg : (o, p) ∈ gates) (B : Begins W) {a : W.E} (ha : a ∈ W.adds o) :
    W.H.rv a = .num (turned C k.j (∑ e ∈ (W.adds o).filter (W.H.co · a), inc (W.H.ctaOf e).2)) ∧
    W.H.wv a = .num (turned C k.j (∑ e ∈ insert a ((W.adds o).filter (W.H.co · a)), inc (W.H.ctaOf e).2)) := by
  have hc := gate_counted U hg
  have wid : ((wordAt k.r o 4).map fun l => (W.H.space l).bits).sum = 32 := by
    rw [width_sum (k := 8) fun l hl => Run.space_word l hl, word_length]
  have step : ∀ a ∈ W.adds o, W.H.rv a = .num (turned C k.j (∑ e ∈ (W.adds o).filter (W.H.co · a), inc (W.H.ctaOf e).2)) →
      W.H.wv a = .num (turned C k.j (∑ e ∈ insert a ((W.adds o).filter (W.H.co · a)), inc (W.H.ctaOf e).2)) := by
    rintro a ha h2
    obtain ⟨t, i, v, h, -⟩ := (gate_adds hg).1 ha
    obtain rfl : v = _ := by simpa [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR] using h2
    have ni : a ∉ (W.adds o).filter (W.H.co · a) := fun h => W.ha.wf.co_irrefl a (Finset.mem_filter.1 h).2
    have lt : ∀ n, turned C k.j n < 2 ^ 32 := fun n => Nat.mod_lt _ (by decide)
    rw [Finset.sum_insert ni, ← turned_add (Nat.mod_eq_of_lt (lt _)), cta_own h]
    simp only [Exec.wv, Exec.acc?, h, Op.mapR, Upd.eval]
    change Val.num ((_ % 2 ^ (8 * 4) + inc t.1) % 2 ^ 32 % 2 ^ (8 * 4)) = _
    rw [show (8 * 4) = 32 from rfl, Nat.mod_mod]
  have all := CountedOver.count W.ha hc (P := fun S v => v = .num (turned C k.j (∑ e ∈ S, inc (W.H.ctaOf e).2))) (fun S v h => ⟨_, h, by rw [wid]; exact Nat.mod_lt _ (by decide)⟩) (fun a ha h0 => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := inA hg ha
    obtain ⟨n, h6, h7⟩ := gate_first U hg B h1 h2 h4 fun w l hrf hm => by
      obtain ⟨g1, -, g3, g4⟩ := W.ha.wf.rf_wf _ _ _ hrf
      rw [Exec.In, h4] at g4
      obtain ⟨b, hb, rfl⟩ := mem_word.1 g4
      exact h0 _ _ hrf ((gate_adds hg).2 (gate_writer hg hm g1 hb g3))
    have h8 := W.ha.rv_num_lt h2 h6
    rw [h4, wid] at h8
    rw [h6, Finset.sum_empty, turned, Nat.add_zero, ← h7, Nat.mod_mod, Nat.mod_eq_of_lt h8]) step
  exact ⟨all a ha, step a ha (all a ha)⟩

/-- What a poll reads next to the atom: the word's top bit as the calls before have left it. -/
theorem gate_found (U : W.X.Each Uses) (hg : (o, p) ∈ gates) (B : Begins W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p + 1) :
    ∃ (i0 : Nat) (a : W.E) (v : Val), i = i0 + 1 ∧ W.pc t i0 = p ∧ W.H.ev a = .own t (t, i0) 0 (gateE k o t.1 v) ∧ (2 ^ 31 ≤ W.ρ t i (ans p 0) % 2 ^ 32 ↔ (C.before + k.j) % 2 = 1) := by
  obtain ⟨hl, -⟩ := gate_lines _ hg
  obtain ⟨-, -, -, hh, -⟩ := gate_terms _ hg
  simp only at hl hh
  obtain ⟨a1, a2, a3, a4⟩ := ans_seen W hi hpc hh (Nat.lt_succ_self p)
  rw [show p + 1 - p = 1 by omega] at a1 a2 a3 a4
  obtain ⟨v, pk, h3, h4⟩ := gate_rec hg a1 (hp.mono a2.le) a3
  obtain ⟨a, ha⟩ := hp (i - 1) a2 ((own_of (runs := W.X.all) (List.getElem?_eq_getElem a1)).2 (by rw [h3]; rfl) : ownAt W.X.all t (i - 1) 0 0 = some (gateE k o t.1 v))
  refine ⟨i - 1, a, v, by omega, a3, ha, ?_⟩
  have hA : a ∈ W.adds o := (gate_adds hg).2 ⟨t, i - 1, v, ha, a3, a1, hp.mono a2.le⟩
  have h5 := (gate_holds U hg B hA).1
  have h6 : W.H.rv a = v := by simp [Exec.rv, Exec.acc?, ha, Op.rv?, Op.mapR]
  rw [a4 0 (by decide), hl]
  change 2 ^ 31 ≤ ((W.st t (i - 1 + 1)).regs (gateR o).1).getD 0 % 2 ^ 32 ↔ _
  rw [h4, ← h6, h5]
  simp only [Option.getD_some, Val.loaded]
  rw [show (8 * 4) = 32 from rfl, Nat.mod_mod, Nat.mod_eq_of_lt (turned_lt _ _)]
  classical
  rcases inc_sum (f := fun e => (W.H.ctaOf e).2) (S := (W.adds o).filter (W.H.co · a)) (fun a ha b hb h => adds_one hg (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 h) (fun a ha => adds_cta hg (Finset.mem_filter.1 ha).1) with h7 | ⟨-, h7⟩
  · convert turned_bit (C := C) (j := k.j) h7
  · obtain ⟨e, h8, h9⟩ := h7 _ (adds_cta hg hA)
    obtain ⟨h8, h10⟩ := Finset.mem_filter.1 h8
    exact absurd (adds_one hg h8 hA h9 ▸ h10) (W.ha.wf.co_irrefl _)

/-- **A poll that has returned has heard every block's atom**, and waited for it. -/
theorem gate_heard (U : W.X.Each Uses) (hg : (o, p) ∈ gates) (B : Begins W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = p + 1) :
    ∃ (r : W.E) (c : Cond) (v : Val), W.H.ev r = .own t (t, i) 1 (pollE k o (.wait c) v) ∧
      ∀ b < 148, ∃ (u : Thread k) (j : Nat) (v : Val) (a : W.E), u.1.val = b ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.pc u j = p ∧ W.H.ev a = .own u (u, j) 0 (gateE k o u.1 v) ∧ W.H.Sync a r ∧ W.H.InTime a r := by
  have hp' := hp.mono (Nat.le_succ i)
  obtain ⟨i0, a0, v0, -, -, -, hbit⟩ := gate_found U hg B hi hp' hpc
  obtain ⟨c, u0, u1, h1, ⟨cb, q, rfl⟩, h2⟩ := gate_poll hg hi hp' hpc
  obtain ⟨r, hr⟩ := hp i (Nat.lt_succ_self i) ((own_of (runs := W.X.all) (List.getElem?_eq_getElem hi)).2 (by rw [h1]; rfl) : ownAt W.X.all t i 1 0 = some (pollE k o (.wait (.exits cb q true)) u1))
  refine ⟨r, _, u1, hr, ?_⟩
  have hc := gate_counted U hg
  have ans : (Cond.exits cb q true).eval u1 = some true := by simpa [Op.answers] using W.ha.blocks_answers hr rfl
  obtain ⟨m, rfl⟩ : ∃ m, u1 = .num m := by cases u1 <;> first | exact ⟨_, rfl⟩ | cases ans
  have hm : ¬(2 ^ 31 ≤ m % 2 ^ 32 ↔ (C.before + k.j) % 2 = 1) := by
    rw [h2] at ans; exact fun h => (of_decide_eq_true (Option.some.inj ans)) (h.trans hbit.symm)
  have f1 := gate_fp hr
  have f2 : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, hr, Op.reads, Op.mapR]
  have f3 : W.H.rv r = .num m := by simp [Exec.rv, Exec.acc?, hr, Op.rv?, Op.mapR]
  have f4 : (W.H.fp r)[3]? = some (buf k (o + 3)) := by rw [f1, wordAt, List.getElem?_map, List.getElem?_range (by decide)]; rfl
  -- the last byte, where the bit is
  obtain ⟨e, hrf, h3⟩ := stands_read U (gate_opens hg B) (show 3 < 4 by decide) (gate_private hg (by decide)) ⟨t, by simp [Exec.thOf, hr]⟩ f2 (by rw [Exec.In, f1]; exact gate_in 3 (by decide))
  obtain ⟨g1, -, g3, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have he : e ∈ W.adds o := by
    rcases h3 with h3 | ⟨-, -, h3⟩
    · exact (gate_adds hg).2 (gate_writer hg h3 g1 (by decide) g3)
    · exfalso
      have h4 := high_byte (h3 f3 f4)
      apply hm; rw [h4]; unfold bit; omega
  classical
  obtain ⟨-, h5⟩ := gate_holds U hg B he
  obtain ⟨-, -, -, h6, -⟩ := inA hg he
  have h7 : 2 ^ 31 ≤ m % 2 ^ 32 ↔ 2 ^ 31 ≤ turned C k.j (∑ x ∈ insert e ((W.adds o).filter (W.H.co · e)), inc (W.H.ctaOf x).2) := by
    have lv : LeavesAt W.X e (buf k (o + 3)) (turned C k.j (∑ x ∈ insert e ((W.adds o).filter (W.H.co · e)), inc (W.H.ctaOf x).2) / 256 ^ 3 % 256) := ⟨g1, g3, fun j hj => by
      obtain ⟨h8, h9⟩ := word_get (h6 ▸ hj)
      obtain rfl : j = 3 := by have h9 := (Prod.mk.inj h9).2; injection h9 with _ h9; omega
      change (W.H.wv e).part 8 3 = _
      rw [h5]; exact part_eight _ _⟩
    have h8 := high_byte (lv.read (by rw [show W.H.space (buf k (o + 3)) = .global from space_global _]; rfl) hrf f3 f4)
    rwa [Nat.mod_eq_of_lt (turned_lt _ _)] at h8
  have hsub : insert e ((W.adds o).filter (W.H.co · e)) ⊆ W.adds o := Finset.insert_subset he (Finset.filter_subset _ _)
  rcases inc_sum (f := fun e => (W.H.ctaOf e).2) (fun a ha b hb h => adds_one hg (hsub ha) (hsub hb) h) (fun a ha => adds_cta hg (hsub ha)) with h8 | ⟨-, h8⟩
  · exact absurd (h7.trans (turned_bit h8)) hm
  intro b hb
  obtain ⟨a, h9, h10⟩ := h8 b hb
  have h11 := hsub h9
  obtain ⟨u, j, v, b1, b2, b3, b4⟩ := (gate_adds hg).1 h11
  obtain ⟨_, _, _, b5, -⟩ := (gate_adds hg).1 he
  have s1 := gate_strong b1 hr rfl rfl
  have s2 : a = e ∨ W.H.co a e := by
    rcases Finset.mem_insert.1 h9 with h | h
    · exact .inl h
    · exact .inr (Finset.mem_filter.1 h).2
  have whole : W.H.ReadsFrom e r := W.ha.readsFrom hrf (gate_strong b5 hr rfl rfl).atomic fun w l hw => by
    obtain ⟨c1, -, c3, c4⟩ := W.ha.wf.rf_wf _ _ _ hw
    obtain ⟨b', hb', rfl⟩ := mem_word.1 (show l ∈ wordAt k.r o 4 by rw [← f1]; exact c4)
    rcases stands_old U (gate_opens hg B) hb' (gate_private hg hb') ⟨t, by simp [Exec.thOf, hr]⟩ hw with hm | ⟨-, old⟩
    · obtain ⟨_, _, _, h, -⟩ := gate_writer hg hm c1 hb' c3
      exact .inr (.inl (gate_strong h hr rfl rfl).atomic)
    · obtain ⟨d1, -, d3, -, d5⟩ := inA hg he
      exact .inr (.inr (old _ d1 d3 (d5 _ hb')))
  have ch := CountedOver.chain_read W.ha hc h11 he s2 whole (gate_strong b5 hr rfl rfl).atomic
  refine ⟨u, j, v, a, by rw [← h10, cta_own b1], b3, b4, b2, b1, ⟨.inr ⟨a, r, ⟨by simp [Exec.rel, Exec.acc?, b1, Op.rel, Op.mapR], .inl rfl⟩, .inr ⟨ch, s1⟩, ⟨Exec.heads_own hr rfl (by simp [Op.query, Op.blocks]), by simp [Exec.acq, Exec.acc?, hr, Op.acq, Op.mapR], .inl rfl⟩⟩, s1, ?_⟩, ?_⟩
  · rintro rfl; rw [b1] at hr; cases hr
  · exact Relation.TransGen.mono (fun _ _ h => .inr (.inl (.inr h.1.1))) _ _ ch
end World
end Lachesis.MegaMoeEightGpus

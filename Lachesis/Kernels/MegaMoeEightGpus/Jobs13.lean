import Kernels.MegaMoeEightGpus.Jobs12
import Kernels.MegaMoeEightGpus.FarewellPoll

/-!
# What the polls before a second product read

At 3089 and 3092 a lane that holds a second ticket of tile `b` waits until both first counters have come to 12 b + 12: so that many first tickets were drawn before it. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look Finset

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem ask_adrs : rd (bankAt 3089) (.disp 2146 64 0) = some (.disp (.binary (.add 64) (.var 1036) (.lit 28)) 64 0) ∧ rd (bankAt 3092) (.disp 2147 64 0) = some (.disp (.binary (.add 64) (.var 1036) (.lit 32)) 64 0) ∧
    rd (bankAt 3089) (.reg 2175) = some (.var 139938) ∧ rd (bankAt 3092) (.reg 2175) = some (.var 139938) ∧ rd (bankAt 3092) (.reg 2181) = some (.var 139937) ∧ rd (bankAt 3092) (.reg 2435) = some (.var 24813) := by decide +kernel
theorem ask_num {z n : Nat} : (some ((if z % 2 ^ 32 < n % 2 ^ 32 then 1 else 0) == 0) : Option Bool) = some (decide (n % 2 ^ 32 ≤ z % 2 ^ 32)) := by
  by_cases h : z % 2 ^ 32 < n % 2 ^ 32
  · rw [ite_eq_left h, decide_eq_false (by omega)]; rfl
  · rw [ite_eq_right h, decide_eq_true (by omega)]; rfl

namespace World
/-- A poll's read of a first counter. -/
abbrev askE (k : Job) (q : Nat) (u : Use .thread) (v : Val) : Ev Loc := .acc ⟨bytesOf k k.r (28 + 4 * q) 4, .read (.strong .relaxed .sys) u v⟩
/-- The line that polls the counter of side `q`. -/
def AskAt (p q : Nat) : Prop := p = 3089 ∧ q = 0 ∨ p = 3092 ∧ q = 1
/-- **What a poll before a second product records**: it ends on the numbers from 12 b + 12 on. -/
theorem ask_rec {t : Thread k} {i q : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : AskAt (W.pc t i) q) :
    ∃ (c : Cond) (u0 u1 : Val), (W.runs t)[i] = ⟨[[askE k q (.test c) u0], [askE k q (.wait c) u1]], []⟩ ∧ (∃ b q, c = .exits b q true) ∧ ∀ z, c.eval (.num z) = some (decide ((W.ρ t i 139938 * 12 + 12) % 2 ^ 32 ≤ z % 2 ^ 32)) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ask_adrs
  have h128 := (W.set.buf_low W.set.gpu).2
  have h64 := (W.set.buf_low W.set.gpu).1
  unfold At.size at h64
  have hb := buf_at hi.le hp (by rcases h with h | h <;> omega) (by unfold tlen; rcases h with h | h <;> omega)
  have hby : (env k t).bytes (.sp .global) 4 4 (C.buffer k.r k.r + (28 + 4 * q)) = some (bytesOf k k.r (28 + 4 * q) 4) :=
    W.set.bytes_buf t W.set.gpu (by unfold At.size; rcases h with h | h <;> omega) (by decide) (by decide) (by rcases h with h | h <;> omega)
  rcases h with ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩
  · have hv := (poll3089 hi hp hpc).1
    have hl := (congrArg line hpc).trans line3089
    have ha : (W.st t i).val (env k t) (.disp 2146 64 0) = some (C.buffer k.r k.r + (28 + 4 * 0)) := by
      rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) _ = _ by rw [show (W.st t i).pc = 3089 from hpc]; exact a1), show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
      simp only [Term.eval, op_add]; rw [hb]; congr 1; omega
    have r1 : (W.st t i).regs 2175 = some (W.ρ t i 139938) := rd_ok N.win N.lt32 N.on.2 (a := .reg 2175) (t := .var 139938) (by rw [show (W.st t i).pc = 3089 from hpc]; exact a3)
    choose S h1 h2 h3 using fun z => iter1 (e := env k t) r1 z
    obtain ⟨c, u0, u1, -, e1, e2, e3, -⟩ := N.rec_spin hl hv ha hby (by decide) h1 h2
    exact ⟨c, u0, u1, e1, e3, fun z => by rw [e2, ask_num, op_mad, Nat.mod_mod]⟩
  · have hl := (congrArg line hpc).trans line3092
    have ha : (W.st t i).val (env k t) (.disp 2147 64 0) = some (C.buffer k.r k.r + (28 + 4 * 1)) := by
      rw [rd_ok N.win N.lt32 N.on.2 (show rd (bankAt (W.st t i).pc) _ = _ by rw [show (W.st t i).pc = 3092 from hpc]; exact a2), show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
      simp only [Term.eval, op_add]; rw [hb]; congr 1; omega
    have hv := poll_valid hi hp (by omega) hl ⟨_, ha, k.r, W.set.gpu, by omega, by unfold At.size; omega, by omega, by decide⟩
    have r1 : (W.st t i).regs 2175 = some (W.ρ t i 139938) := rd_ok N.win N.lt32 N.on.2 (a := .reg 2175) (t := .var 139938) (by rw [show (W.st t i).pc = 3092 from hpc]; exact a4)
    have r2 : (W.st t i).regs 2181 = some (W.ρ t i 139937) := rd_ok N.win N.lt32 N.on.2 (a := .reg 2181) (t := .var 139937) (by rw [show (W.st t i).pc = 3092 from hpc]; exact a5)
    have r3 : (W.st t i).regs 2435 = some (W.ρ t i 24813) := rd_ok N.win N.lt32 N.on.2 (a := .reg 2435) (t := .var 24813) (by rw [show (W.st t i).pc = 3092 from hpc]; exact a6)
    choose S h1 h2 h3 using fun z => iter2 (e := env k t) r2 r1 r3 z
    obtain ⟨c, u0, u1, -, e1, e2, e3, -⟩ := N.rec_spin hl hv ha hby (by decide) h1 h2
    exact ⟨c, u0, u1, e1, e3, fun z => by rw [e2, ask_num, told3092 hi hp hpc, Nat.mod_mod]⟩

/-- A read of a word has it from one of those atomic with it, or from older writes alone. -/
theorem _root_.Lachesis.MegaMoeEightGpus.source_one {I : Ids} {E : Type} {G : Exec I E} (ha : G.Admitted) {r : E} (hr : G.Reads r) {Old : E → Prop} (h : ∀ {e l}, G.rf e l r → Old e ∧ (∀ a, ¬Old a → G.Writes a → G.In a l → G.co e a) ∨ ¬Old e ∧ G.AtomicWith r e ∧ ∀ l, G.In r l → G.In e l) :
    (∀ e l, G.rf e l r → Old e) ∨ ∃ e, ¬Old e ∧ ∀ l, G.In r l → G.rf e l r := by
  by_cases h0 : ∀ e l, G.rf e l r → Old e
  · exact .inl h0
  simp only [not_forall] at h0
  obtain ⟨e, l0, h1, h2⟩ := h0
  refine .inr ⟨e, h2, fun l hl => ?_⟩
  obtain ⟨-, h3, h4⟩ := (h h1).resolve_left fun h => h2 h.1
  obtain ⟨e', h5⟩ := ha.wf.rf_total r l hr hl
  by_cases he : e' = e
  · exact he ▸ h5
  exfalso
  have hw := (ha.wf.rf_wf _ _ _ h1).1
  obtain ⟨hw', -, hl', -⟩ := ha.wf.rf_wf _ _ _ h5
  have no := ha.atomic h5 h3 (.inr ⟨_, h1⟩)
  rcases h h5 with ⟨-, h6⟩ | ⟨-, h6, h7⟩
  · exact no (h6 e h2 hw (h4 l hl))
  · rcases ha.wf.co_total _ _ hw' hw ⟨l, hl', h4 l hl⟩ he with h8 | h8
    · exact no h8
    · exact ha.atomic h1 h6 (.inr ⟨_, h5⟩) h8

/-- What the launch reads of a private byte from others came before all that it writes there itself. -/
theorem other_first (U : W.X.Each Uses) {o n v b : Nat} (O : Stands W o n v) (hb : b < n) (ho : ¬MegaMoeEightGpus.Shared (o + b)) {a w : W.E} (ha : W.Mine a) (ra : W.H.Reads a) (la : W.H.In a (buf k (o + b))) (hw : W.H.rf w (buf k (o + b)) a) (hm : ¬W.Mine w) :
    ∀ x, W.Mine x → W.H.Writes x → W.H.In x (buf k (o + b)) → W.H.co w x := by
  have hr : k.r < 8 := W.set.gpu
  have oa := mine_iff.1 ha
  have hkc := kernel_call (j := k.j) hr
  have hk := W.set.number
  obtain ⟨z, hz⟩ := O b hb
  obtain ⟨g1, -, g3, -⟩ := W.ha.wf.rf_wf w _ a hw
  obtain ⟨pa, ta, -⟩ := (U k.κ W.set ⟨a, ha⟩).plain (e := a) ha (.inl ra) la
  have key : w = z := by
    have ne : a ≠ z := by
      rintro rfl
      rcases hz.old with i | ⟨n', a', -, d⟩
      · exact oa.not_init i
      · have := oa.unique a'; subst this; rw [hk, hkc.1] at d; omega
    rcases hz.read_after hw ne (hz.seen oa (by rw [hk]; exact hkc.2) (by rw [hk, hkc.1]) (no_start la) pa ta) with e | ⟨n', a', c, d⟩
    · exact e
    exfalso
    have iw := a'.not_init
    obtain ⟨i, hi⟩ := (Run.mine_only U hr ho w g1 g3).resolve_left iw
    obtain rfl := a'.unique hi
    rw [(kernel_call hr).1] at d
    rcases Nat.lt_or_eq_of_le d with lt | e
    · obtain ⟨κ', hκ'⟩ := hi.fin
      have mw := (Run.mine_iff (h := W.X.ksetup hκ' hr)).2 (hκ' ▸ hi)
      have pw := ((U κ' _ ⟨w, mw⟩).plain mw (.inr g1) g3).1
      exact W.ha.not_cause_rf hw (Run.cause oa a' (by rw [hk]; exact Run.earlier hr lt) (no_start g3) pw g1.proxy_ne)
    · exact hm (mine_iff.2 (by rw [hk, e]; exact a'))
  subst key
  intro x mx wx lx
  exact hz.next (mine_iff.1 mx) (by rw [hk]; exact hkc.2) (by rw [hk, hkc.1]) wx lx ((U k.κ W.set ⟨x, mx⟩).plain mx (.inr wx) lx).1

/-- **A poll's number is a draw's**: the last draw that it saw left it. -/
theorem poll_from (U : W.X.Each Uses) (S : Sums W) (O : Opened W) {t : Thread k} {i q n : Nat} {e : W.E} {c : Cond} (h : AskAt (W.pc t i) q) (he : W.H.ev e = .own t (t, i) 1 (askE k q (.wait c) (.num n))) (hn : 0 < n) :
    ∃ a ∈ W.drawsOf 1 false q, (∀ l, W.H.In e l → W.H.rf a l e) ∧ W.H.Before a e ∧ n = W.rank_ 1 false q a + 1 := by
  have hi := ev_len he
  have hp := past_of he
  have hq : q < 2 := by rcases h with h | h <;> omega
  have hx : ∃ d ∈ pulls, d.m = 1 ∧ d.two = false := kinds_all.2.1
  have hc : ctrOf 1 false q = 28 + 4 * q := by unfold ctrOf; simp
  have me : W.Mine e := ⟨t, by simp [Exec.thOf, he]⟩
  have hR : W.H.Reads e := by simp [Exec.Reads, Exec.acc?, he, Op.reads, Op.mapR]
  have hrv : W.H.rv e = .num n := by simp [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR]
  have hfp : W.H.fp e = wordAt k.r (28 + 4 * q) 4 := fp_word W.set.gpu he
  have hF := draw_early hi hp (by rcases h with h | h <;> omega)
  have src : ∀ {w l}, W.H.rf w l e → W.Mine w → w ∈ W.drawsOf 1 false q := fun {w l} hrf hm => by
    obtain ⟨g1, -, g3, g4⟩ := W.ha.wf.rf_wf _ _ _ hrf
    rw [Exec.In, hfp] at g4
    obtain ⟨b, hb, rfl⟩ := mem_word.1 g4
    rcases ctr_writer (by decide) hq hx hm g1 hb (by rw [hc]; exact g3) with h | ⟨u, i2, x, hx', k1, k2⟩
    · exact h
    · exfalso
      obtain ⟨-, -, c2, c3, c4⟩ := wipe_ev k1 hx' k2
      have hw := wipe_word (m := 1) (two := false) (by decide) hq hx' k1 hb (by rw [hc]; exact g3)
      rw [hw, hc] at k1
      exact W.ha.not_cause_rf hrf (W.ha.base_cause (grid_cross U O.begins he k1 hF c4 (by simp [Exec.tcgen05, he]) c2) (proxy_own he (by simp)) c3 (by simp [Exec.address, he, k1, Ev.fp]))
  have St : Stands W (28 + 4 * q) 4 0 := O.counter (by omega) (by omega)
  have pr : ∀ b < 4, ¬MegaMoeEightGpus.Shared (28 + 4 * q + b) := fun b hb => own_low (by omega) (by omega)
  rcases source_one W.ha hR (Old := fun x => ¬W.Mine x) (fun {w l} hrf => by
    obtain ⟨g1, -, g3, g4⟩ := W.ha.wf.rf_wf _ _ _ hrf
    rw [Exec.In, hfp] at g4
    obtain ⟨b, hb, rfl⟩ := mem_word.1 g4
    by_cases hm : W.Mine w
    · right
      have hw := src hrf hm
      obtain ⟨d, hd, u, j, v, k1, -⟩ := mem_draws.1 hw
      rw [hc] at k1
      refine ⟨not_not.2 hm, (strong_two he k1 (.inr rfl) (.inl rfl)).atomic, fun l hl => ?_⟩
      have := (draw_facts hw).2.2.2
      rw [Exec.In, this, hc, ← hfp]; exact hl
    · exact .inl ⟨hm, fun a ha wa la => other_first U St hb (pr b hb) me hR (by rw [Exec.In, hfp]; exact mem_word.2 ⟨b, hb, rfl⟩) hrf hm a (not_not.1 ha) wa la⟩) with h0 | ⟨w, hw, h1⟩
  · exfalso
    have := stands_value U St pr me hR hfp fun w l hrf => h0 w l hrf
    rw [hrv] at this; injection this with this
    simp at this; omega
  · have hm : W.Mine w := not_not.1 hw
    have hin : W.H.In e (buf k (28 + 4 * q + 0)) := by rw [Exec.In, hfp]; exact mem_word.2 ⟨0, by decide, rfl⟩
    have hrf := h1 _ hin
    have hD := src hrf hm
    refine ⟨w, hD, h1, .single (.inr (.inr ⟨_, hrf⟩)), ?_⟩
    obtain ⟨d, hd, u, j, v, k1, -⟩ := mem_draws.1 hD
    have hR' := draw_reads U O (by decide) hq hx hD
    obtain rfl : v = _ := by simpa [Exec.rv, Exec.acc?, k1, Op.rv?, Op.mapR] using hR'
    have hN := few_draws U S O (m := 1) (by decide) hx q hq
    have hlt := rank_lt hD
    have hwv : W.H.wv w = .num (W.rank_ 1 false q w + 1) := by
      simp only [Exec.wv, Exec.acc?, k1, Op.mapR, Upd.eval]
      generalize W.rank_ 1 false q w = r at *
      change Val.num ((r % 2 ^ 32 % 2 ^ (8 * 4) + 1) % 2 ^ 32 % 2 ^ (8 * 4)) = _
      congr 1; omega
    have wid : ((W.H.fp e).map fun l => (W.H.space l).bits).sum = 32 := by
      rw [hfp, width_sum (k := 8) fun l hl => Run.space_word l hl, word_length]
    have := W.ha.rv_eq hR h1 (by rw [(draw_facts hD).2.2.2, hfp, hc]) (.inr ⟨_, 8, hwv, by rw [hfp]; exact fun l hl => Run.space_word l hl, by rw [hfp, word_length]; change _ + 1 < 2 ^ 32; omega⟩)
    rw [hrv, hwv] at this
    exact Val.num.inj this
end World
end Lachesis.MegaMoeEightGpus

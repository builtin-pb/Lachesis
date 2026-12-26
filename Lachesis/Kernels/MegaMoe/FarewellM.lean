import Kernels.MegaMoe.Farewell
import Kernels.MegaMoe.Farewell10

/-! # The buffer's first 28 bytes are safe

The words of the two meetings are only added to and polled, in the device's scope. Bytes 8 to 16 nobody touches. The count of the launches and the two signals are one thread's, but that its warps' lanes all read the count, before the barrier behind which it adds to it. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem cntL0 {st : Nat → State} (i : Nat) : cntL (barLs 0) st i = cnt st 280 i + (cnt st 310 i + (cnt st 867 i + (cnt st 1127 i + (cnt st 1141 i + (cnt st 1159 i + (cnt st 1168 i + 0)))))) := by
  rw [show barLs 0 = [280, 310, 867, 1127, 1141, 1159, 1168] from rfl, cntL_head (by decide), cntL_head (by decide), cntL_head (by decide), cntL_head (by decide), cntL_head (by decide), cntL_head (by decide), cntL_head (by decide), cntL_none]
theorem first_bars : ∀ q < len, potOk (tab [(0, 281, 0), (281, 311, 1), (311, 1128, 2), (1128, 1142, 3), (1142, 1160, 4), (1160, 1166, 5), (5924, 5929, 2)]) [(280, 1), (310, 1), (1127, 1), (1141, 1), (1159, 1), (1168, 1)] q = true := tab_ok (by decide +kernel)
theorem dom852 : domOk 852 [(853, 868)] = true := by decide +kernel
theorem dom1142 : domOk 1142 [(1143, 1166)] = true := by decide +kernel
def notFirst : Term := .binary (.setp .ne 32 false) (.unary .mov (.var 3)) (.lit 0)
theorem block_lines : line 579 = (some (440, true), .bra 852) ∧ look (bankAt 579) 440 = some notFirst ∧ predT 852 = [579] ∧ (cutOf 852).isSome ∧ line 1142 = (some (846, true), .bra 5923) ∧ look (bankAt 1142) 846 = some notFirst ∧
    (∀ p ∈ [1155, 1163, 1165], tryAt p (.lit 0) (fun w _ l _ _ => Nat.beq (32 * w + l) 0) = true) ∧ tryAt 1144 (.lit 0) (fun w _ _ _ _ => Nat.blt w 4) = true := by decide +kernel

namespace World
theorem block_num {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) : W.ρ t i 3 = t.1.val := by
  rw [((W.tape t).inv hi).2.2 3 (by decide)]
  change ((env k d t).start.regs 3).getD 0 = _
  rw [W.set.initial t]; rfl
theorem not_first {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) : notFirst.eval (W.ρ t i) = if t.1.val = 0 then 0 else 1 := by
  have := W.set.cta t
  simp only [notFirst, Term.eval, op_ne, op_mov, block_num hi]
  rw [Nat.mod_eq_of_lt (by omega)]
  by_cases h : t.1.val = 0 <;> simp [h]

/-- The count of the launches is block 0's. -/
theorem in_first {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : 1143 ≤ W.pc t i ∧ W.pc t i < 1166) : t.1.val = 0 := by
  have T := W.way t
  have hw : ∀ {q}, 1143 ≤ q ∧ q < 1166 → within [(1143, 1166)] q = true := fun h => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h
  obtain ⟨j, hj, h1, h2⟩ := T.since_dom dom1142 hi.le (hw h) (T.pc_lt hi)
  obtain ⟨-, -, -, -, l1, l2, -⟩ := block_lines
  have hjl : j < (W.runs t).length := by omega
  have c := (took_br hjl h1 l1 l2).2 (by
    intro h3
    have h4 := h2 (j + 1) (by omega) hj
    rw [show (W.st t (j + 1)).pc = _ from h3] at h4; cases h4)
  rw [not_first hjl.le] at c
  by_contra h0
  rw [ite_eq_right h0] at c; cases c
/-- Its threads do not pass the barrier of the blocks that clear. -/
theorem no867 {t : Thread k} (h0 : t.1.val = 0) {i : Nat} (hi : i ≤ (W.runs t).length) : cnt (W.st t) 867 i = 0 := by
  have T := W.way t
  by_contra hc
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hc
  obtain ⟨j, h1, h2, -⟩ := T.last_visit hn
  obtain ⟨m, h3, h4, -⟩ := T.since_dom dom852 (i := j) (by omega) (by rw [h2]; rfl) (by rw [h2]; decide)
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    cases m with
    | zero => exact absurd (T.pc0.symm.trans h4) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  obtain ⟨l1, l2, l3, l4, -⟩ := block_lines
  have h5 := came_from W hm h4 (by decide) l4
  rw [l3, List.mem_singleton] at h5
  have c := (took_br hm h5 l1 l2).1 (by change (W.st t (m + 1)).pc ≠ _; rw [h4]; decide)
  rw [not_first hm.le, ite_eq_left h0] at c; exact c rfl

/-- The one thread that counts. -/
theorem counts_one {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ [1155, 1163, 1165]) : t.1.val = 0 ∧ wp t = 0 ∧ ln t = 0 := by
  obtain ⟨-, -, -, -, -, -, l, -⟩ := block_lines
  have hb : 1143 ≤ W.pc t i ∧ W.pc t i < 1166 := (by decide : ∀ p ∈ [1155, 1163, 1165], 1143 ≤ p ∧ p < 1166) _ h
  obtain ⟨σ, h1, -⟩ := tried hi hp (by omega) (l _ h)
  rw [Nat.beq_eq] at h1
  exact ⟨in_first hi hb, by omega, by omega⟩

theorem tc_plain {e : W.E} {t : Thread k} {r : Thread k × Nat} {j : Nat} {b : Access Loc Empty .thread} (h : W.H.ev e = .own t r j (.acc b)) (hb : b.op.obj = false) : W.H.tcgen05 e = false := by
  obtain ⟨fp, op⟩ := b
  cases op with
  | rmw s u w v => cases u <;> first | (cases hb; done) | simp [Exec.tcgen05, h]
  | _ => simp [Exec.tcgen05, h]

/-- **The lanes that read the count have done so before it is added to.** -/
theorem count_read {a b : W.E} {t u : Thread k} {i j ja jb : Nat} {x y : Ev Loc} (ha : W.H.ev a = .own t (t, i) ja x) (hb : W.H.ev b = .own u (u, j) jb y) (h1 : W.pc t i = 1163) (h2 : W.pc u j = 1144) (c1 : W.H.tcgen05 a = false) (c2 : W.H.tcgen05 b = false) : W.H.BasePath b a := by
  have hi := in_run ha
  have hj := in_run hb
  obtain ⟨g1, g2, -⟩ := counts_one hi (past_of ha) (by rw [h1]; decide)
  have g3 := in_first hj (by rw [h2]; decide)
  obtain ⟨-, -, -, -, -, -, -, l⟩ := block_lines
  obtain ⟨σ, h3, -⟩ := tried hj (past_of hb) (by rw [h2]; decide) (h2 ▸ l)
  rw [Nat.blt_eq] at h3
  have k1 := (W.way t).pot first_bars hi.le (a := 5) ((W.way t).pc_lt hi) (by rw [show (W.st t i).pc = _ from h1]; rfl)
  have k2 := (W.way u).pot first_bars hj.le (a := 4) ((W.way u).pc_lt hj) (by rw [show (W.st u j).pc = _ from h2]; rfl)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at k1 k2
  have n1 := no867 g1 hi.le
  have n2 := no867 g3 hj.le
  refine bar_cross (b := 0) hb ha (g3.trans g1.symm) ((by decide : ∀ w < 4, w ∈ barW 0) _ h3) (by rw [g2]; decide) (by rw [h2]; decide) ?_ c2 c1
  change cntL (barLs 0) _ _ < cntL (barLs 0) _ _
  rw [cntL0, cntL0]; omega

/-- **Every use of the buffer's first 28 bytes is safe.** -/
theorem safe_head {N : Nat → Nat} (TN : Totals W N) : SafeBuf W 0 28 := by
  intro o l _ h28 hal
  have hd : Head k l := ⟨o, by omega, hal⟩
  obtain ⟨_, A, _, _, _, hlh⟩ := allocLoc_byte hal
  have hsp : W.H.space l = .global := by
    obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
    rw [hsp, hlh]; rfl
  -- an event there: its line, its record's stage, its access
  have use : ∀ {e : W.E}, W.H.In e l → ¬W.H.IsInit e → W.H.IsMemOp e → ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread) (rc : Rec), W.H.ev e = .own t (t, i) j (.acc b) ∧ (W.runs t)[i]? = some rc ∧ rc.own[j]? = some [.acc b] ∧ Answers b.op ∧ (W.H.Writes e → W.pc t i ∈ [1132, 5411, 1155, 1163]) ∧
      ∃ x ∈ firstU, x.1 = W.pc t i ∧ x.2.1 ≤ o ∧ o < x.2.2 ∧ (x.2.1 < 8 → b.fp = gl k (bufA k + x.2.1) 4 ∧ b.op.scope? = some .gpu) := by
    intro e hl hi hm
    obtain ⟨t, i, j, b, rc, h1, h2, h3, h4, x, h6, h7, h8, h9⟩ := first_use TN hl hi hal h28
    obtain ⟨hil, hrc⟩ := List.getElem?_eq_some_iff.1 h2
    subst hrc
    obtain ⟨i', n, rc, g1, g2, g3⟩ := own_pos h1
    cases g1
    rw [h2] at g2; cases g2
    obtain ⟨st, g4, g5⟩ := Option.bind_eq_some_iff.1 g3
    obtain ⟨b', g6, g7, g8, g9⟩ := first_rec hil h4 h3 h6 h7 g4
    subst g6
    have g5 := List.mem_singleton.1 (List.mem_of_getElem? g5)
    cases g5
    refine ⟨t, i, j, b, _, h1, h2, g4, g7, fun hw => g8 ?_, x, h6, h7, h8, h9, g9⟩
    obtain ⟨fp, op⟩ := b
    simp only [Exec.Writes, h1, Exec.acc?] at hw
    cases op <;> simp [Op.writes, Op.mapR] at hw ⊢
  have num : ∀ {w : W.E}, W.H.Writes w → ¬W.H.IsInit w → W.H.In w l → ∃ n, W.H.wv w = .num n := fun hw hi hl => head_num W _ hi hw ⟨l, hl, hd⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- one word, or one thread, or the reading of the count
    intro a b hne hw hm hia hib hla hlb _
    obtain ⟨t, i, j, x, rc, a1, a2, a3, a4, a5, p, a6, a7, a8, a9, a10⟩ := use hla hia (.inr hw)
    obtain ⟨u, i', j', y, rc', b1, b2, b3, b4, -, q, b6, b7, b8, b9, b10⟩ := use hlb hib hm
    have ca := tc_plain a1 a4.plain
    have cb := tc_plain b1 b4.plain
    have pa : W.H.proxy a = .generic := proxy_own a1 fun fp v h => a4.rv v (by cases h; rfl)
    have pb : W.H.proxy b = .generic := proxy_own b1 fun fp v h => b4.rv v (by cases h; rfl)
    have same : t = u → W.H.Cause a b ∨ W.H.Cause b a := by
      rintro rfl
      rcases Nat.lt_trichotomy i i' with h | rfl | h
      · exact .inl (W.ha.base_cause (path a1 b1 (.inl h) ca cb) pa pb)
      · rcases Nat.lt_trichotomy j j' with h | rfl | h
        · exact .inl (W.ha.base_cause (path a1 b1 (.inr ⟨rfl, h⟩) ca cb) pa pb)
        · exact absurd (own_one a2 a3 a1 b1) hne
        · exact .inr (W.ha.base_cause (path b1 a1 (.inr ⟨rfl, h⟩) cb ca) pb pa)
      · exact .inr (W.ha.base_cause (path b1 a1 (.inl h) cb ca) pb pa)
    have one : ∀ {v : Thread k} {m : Nat} {rc : Rec}, (W.runs v)[m]? = some rc → W.Past v m → W.pc v m ∈ [1155, 1163, 1165] → t.1.val = 0 ∧ wp t = 0 ∧ ln t = 0 → t = v := fun h1 h2 h3 h4 => by
      have := counts_one (List.getElem?_eq_some_iff.1 h1).1 h2 h3
      exact thr_ext (h4.1.trans this.1.symm) (h4.2.1.trans this.2.1.symm) (h4.2.2.trans this.2.2.symm)
    by_cases h8 : o < 8
    · left
      obtain ⟨c1, c2⟩ := a10 (by omega)
      obtain ⟨d1, d2⟩ := b10 (by omega)
      have : p.2.1 = q.2.1 := by
        have key : ∀ x ∈ firstU, ∀ y ∈ firstU, x.2.1 ≤ o → o < x.2.2 → y.2.1 ≤ o → o < y.2.2 → x.2.1 = y.2.1 ∨ 8 ≤ o := by
          intro x hx y hy h1 h2 h3 h4
          have r : ∀ z ∈ firstU, z.2.1 = 0 ∧ z.2.2 = 4 ∨ z.2.1 = 4 ∧ z.2.2 = 8 ∨ 16 ≤ z.2.1 := by decide
          rcases r x hx with h | h | h <;> rcases r y hy with h' | h' | h' <;> omega
        exact (key p a6 q b6 a8 a9 b8 b9).resolve_right (by omega)
      obtain ⟨fp, op⟩ := x
      obtain ⟨fp', op'⟩ := y
      simp only at c1 c2 d1 d2
      subst c1
      rw [← this] at d1; subst d1
      exact (gate_strong a1 b1 c2 d2).atomic
    · right
      have wa : (W.pc t i = 1163 ∧ o < 20) ∨ W.pc t i = 1155 ∧ 20 ≤ o := by
        have r : ∀ z ∈ firstU, z.1 ∈ [1132, 5411, 1155, 1163] → z.2.2 ≤ 8 ∨ z = (1155, 20, 28) ∨ z = (1163, 16, 20) := by decide
        rcases r p a6 (a7 ▸ a5 hw) with h | rfl | rfl
        · omega
        · exact .inr ⟨a7.symm, a8⟩
        · exact .inl ⟨a7.symm, a9⟩
      have ht := counts_one (List.getElem?_eq_some_iff.1 a2).1 (past_of a1) (by rcases wa with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide)
      have r : ∀ z ∈ firstU, z.2.2 ≤ 8 ∨ z = (1144, 16, 20) ∨ z.1 ∈ [1155, 1163, 1165] := by decide
      rcases r q b6 with h | rfl | h
      · omega
      · rcases wa with ⟨h, -⟩ | ⟨-, h⟩
        · exact .inr (.inl (W.ha.base_cause (count_read a1 b1 h b7.symm ca cb) pb pa))
        · have b9 : o < 20 := b9
          omega
      · exact (same (one b2 (past_of b1) (b7 ▸ h) ht)).imp_right .inl
  · intro r w hr hi _ hl hw hwl
    left
    by_cases hiw : W.H.IsInit w
    · obtain ⟨_, _, _, _, _, -, -, -, -, -, x, h6, -, h8, h9, -⟩ := use hl hi (.inl hr)
      have key : ∀ x ∈ firstU, x.2.1 ≤ o → o < x.2.2 → ∃ y ∈ after C.before, y.1 ≤ o ∧ o < y.1 + 4 := by
        intro x hx h1 h2
        have r : ∀ z ∈ firstU, z.2.1 ∈ [0, 4, 16] ∧ z.2.2 = z.2.1 + 4 ∨ z.2.1 = 20 ∧ z.2.2 = 28 := by decide
        have r' : ∀ z ∈ [0, 4, 16, 20, 24], ∃ y ∈ after C.before, y.1 = z := by
          intro z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp [after]
        rcases r x hx with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · obtain ⟨y, h5, h6⟩ := r' x.2.1 ((by decide : ∀ z ∈ [0, 4, 16], z ∈ [0, 4, 16, 20, 24]) _ h3)
          exact ⟨y, h5, by omega, by omega⟩
        · by_cases h7 : o < 24
          · obtain ⟨y, h5, h6⟩ := r' 20 (by decide)
            exact ⟨y, h5, by omega, by omega⟩
          · obtain ⟨y, h5, h6⟩ := r' 24 (by decide)
            exact ⟨y, h5, by omega, by omega⟩
      obtain ⟨y, h1, h2, h3⟩ := key x h6 h8 h9
      obtain ⟨l', v, hz⟩ := hiw
      obtain rfl : l' = l := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hwl
      have h4 := KLaunch.Holds.init W.set.admits (W.set.host.words.1 y h1) (j := o - y.1) (by omega) (l := l') (by
        rw [show inBuffer k y.1 + (o - y.1) = bufA k + o by unfold inBuffer; change bufA k + _ + _ = _; omega]; exact hal)
      exact ⟨_, by simp only [Exec.wv, hz, Exec.acc?, W.he.initial_value hz]; exact h4⟩
    · exact num hw hiw hwl
  · intro hf e hi hm hl op hop
    obtain ⟨t, i, j, b, rc, h1, -, -, h4, -⟩ := use hl hi hm
    obtain ⟨n, hn⟩ : ∃ n, W.H.rv e = .num n := by
      refine hf.value W.ha ?_ ?_
      · obtain ⟨fp, op⟩ := b
        have := h4.reads
        simp only [Exec.Reads, h1, Exec.acc?]
        cases op <;> simp [Op.reads, Op.mapR] at this ⊢
      · have := h4.plain
        simpa [Exec.obj, h1, Exec.acc?] using this
    obtain ⟨fp, o'⟩ := b
    have h5 := h4.all n (by
      have := h4.reads
      cases o' <;> simp [Exec.rv, h1, Exec.acc?, Op.rv?, Op.mapR, Op.reads] at hn this ⊢ <;> exact hn)
    simp only [Exec.acc?, h1, Option.mem_def, Option.some.injEq] at hop
    subst hop
    cases o' with
    | read s u v => cases u <;> simpa [Op.defined, Op.mapR] using h5
    | _ => simpa [Op.defined, Op.mapR] using h5
  · intro a b hc _ ho _ _ hla _
    have hw := (W.ha.wf.co_wf _ _ hc).1
    by_cases hi : W.H.IsInit a
    · rw [init_num W hi hla hd] at ho; cases ho
    · obtain ⟨n, hn⟩ := num hw hi hla
      rw [hn] at ho; cases ho
  · intro _ e _ _ _ _; rw [hsp]; decide
  · intro _ e h
    obtain ⟨-, -, h, -⟩ := h
    rw [hsp] at h; rcases h with h | h <;> cases h
  · intro _ _ a hw hi hla _
    obtain ⟨n, hn⟩ := num hw hi hla
    rw [hn]; rfl
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.safe_head

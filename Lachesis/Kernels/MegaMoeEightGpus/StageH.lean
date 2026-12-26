import Kernels.MegaMoeEightGpus.StageC
import Kernels.MegaMoeEightGpus.StageV
import Kernels.MegaMoeEightGpus.GenericFar
import Kernels.MegaMoeEightGpus.Spots
import Kernels.MegaMoeEightGpus.Free

/-! # Who writes a stage's word -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-! ## Events of records of these forms -/
namespace World

/-- The event of a record of one access. -/
theorem own_lone {t : Thread k} {i j : Nat} {a e0 : W.E} {y : Ev Loc} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (he0 : W.H.ev e0 = .own t (t, i) j y) (hroot : e0 = a ∨ W.H.issueOf a = some e0) {x : Access Loc Empty .thread} (hrc : rc = ⟨[[.acc x]], []⟩) : e0 = a ∧ W.H.ev a = .own t (t, i) 0 (.acc x) := by
  rcases hroot with rfl | hu
  · refine ⟨rfl, ?_⟩
    obtain ⟨i', n, rc', h1, h2, h3⟩ := own_pos he0
    cases h1
    obtain rfl := Option.some.inj (hr.symm.trans h2)
    rw [hrc] at h3
    match j, n, h3 with
    | 0, 0, h3 => cases h3; exact he0
    | 0, n + 1, h3 => simp at h3
    | j + 1, _, h3 => simp at h3
  · exfalso
    obtain ⟨b, hb⟩ : ∃ b, W.H.ev a = .unit e0 b := by
      unfold Exec.issueOf at hu; split at hu
      · rename_i b hb; cases hu; exact ⟨b, hb⟩
      · cases hu
    obtain ⟨t', n, u, j', rc', b0, x', h18, h19, h20, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, he0⟩)
    rw [he0] at h20
    cases h20
    obtain rfl := Option.some.inj (hr.symm.trans h18)
    rw [hrc] at h19; simp at h19

/-- A writing event of a record whose own events are all issues is one of its units'. -/
theorem unit_lone {t : Thread k} {i j : Nat} {a e0 : W.E} {y : Ev Loc} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (he0 : W.H.ev e0 = .own t (t, i) j y) (hroot : e0 = a ∨ W.H.issueOf a = some e0) (hw : W.H.Writes a) (hrc : ∀ st ∈ rc.own, ∀ e ∈ st, ∃ c, e = .issue c) :
    ∃ (b : Access Loc W.E .unit) (b0 : Access Loc Nat .unit) (u j' : Nat) (x : Ev Loc), W.H.ev a = .unit e0 b ∧ (rc.unit[u]?).bind (·[j']?) = some b0 ∧ W.H.ev e0 = .own t (t, i) 0 x ∧ (rc.own[0]?).bind (·[u]?) = some x ∧ b.fp = b0.fp ∧ (∀ s q v, b0.op = .rmw s q none v → b.op = .rmw s q none v) ∧ b.op.writes = b0.op.writes := by
  rcases hroot with rfl | hu
  · exfalso
    obtain ⟨i', n, rc', h1, h2, h3⟩ := own_pos he0
    cases h1
    obtain rfl := Option.some.inj (hr.symm.trans h2)
    obtain ⟨st, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
    obtain ⟨c, rfl⟩ := hrc st (List.mem_of_getElem? h4) y (List.mem_of_getElem? h5)
    unfold Exec.Writes at hw; rw [he0] at hw; simp [Exec.acc?, he0] at hw
  · obtain ⟨b, hb⟩ : ∃ b, W.H.ev a = .unit e0 b := by
      unfold Exec.issueOf at hu; split at hu
      · rename_i b hb; cases hu; exact ⟨b, hb⟩
      · cases hu
    obtain ⟨t', n, u, j', rc', b0, x', h18, h19, h20, h21, h22, h23, -, h24, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, he0⟩)
    have h25 := h20
    rw [he0] at h25
    cases h25
    obtain rfl := Option.some.inj (hr.symm.trans h18)
    exact ⟨b, b0, u, j', _, hb, h19, h20, h21, h22, h23, h24⟩

theorem signal_eq {b : Access Loc W.E .unit} {b0 : Access Loc Nat .unit} (h1 : b.fp = b0.fp) (h2 : ∀ s q v, b0.op = .rmw s q none v → b.op = .rmw s q none v) {l : List Loc} {u : Upd} {v : Val} (h : b0 = Access.signal l u v) : b = Access.signal l u v := by
  subst h
  have h3 := h2 _ _ _ rfl
  cases b with
  | mk f x =>
    change f = l at h1
    change x = _ at h3
    subst h1 h3; rfl

/-- A barrier's word that has a byte of another's is it. -/
theorem word_eq {c c' o o' x : Nat} (h : sm k c x ∈ mb k c' o') (h1 : o ≤ x ∧ x < o + 8) (h2 : o % 8 = 0) (h3 : o' % 8 = 0) : c' = c ∧ o' = o := by
  obtain ⟨h4, h5, h6⟩ := mem_mb.1 h
  exact ⟨h4.symm, by omega⟩

end World

/-! ## The lines -/

theorem text_line {p : Nat} (h : p < len) (h1 : line p ≠ (none, .asyncWait .start)) (h2 : line p ≠ (none, .bra 0)) : p < 6503 := by
  by_contra hc
  unfold len at h
  rcases (by omega : p = 6503 ∨ p = 6504) with rfl | rfl
  · exact h1 line_wait
  · exact h2 line_start
theorem small_tap {i : Instr Nat} : ∀ x ∈ taps i, wordOf i = some x.src → x.n ≤ 8 := by
  intro x hx h
  unfold taps at hx
  split at hx <;> simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hx <;> first | (subst hx; first | exact le_rfl | (revert h; simp [wordOf])) | (rcases hx with rfl | rfl <;> (revert h; simp [wordOf])) | exact hx.elim
namespace World
/-- The words from `lo` to `hi` of a block are written by the lines `L` only. -/
theorem zone_write {lo hi0 : Nat} {L L2 : List Nat} (hz : 229472 ≤ lo ∧ hi0 ≤ 229600) (all24 : ∀ p ∈ L, 24 ≤ p ∧ p < 6503) (all24' : ∀ p ∈ L2, 24 ≤ p ∧ ∀ x ∈ (taps (line p).2), wordOf (line p).2 = some x.src) (okA : zoneA lo hi0 (L ++ L2) = true) (okB : zoneB lo hi0 (L ++ L2) = true)
    (away : ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → W.Past t i → W.pc t i ∈ L2 → ∀ {a v}, wordOf (line (W.pc t i)).2 = some a → (W.st t i).val (env k t) a = some v → v < 2 ^ 25 ∧ outside lo hi0 8 v = true) {e : W.E} {c o : Nat} (hl : W.H.In e (sm k c o)) (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) (h1 : lo ≤ o) (h2 : o < hi0) :
    ∃ (t : Thread k) (i : Nat) (rc : Rec), (W.runs t)[i]? = some rc ∧ Valid (env k t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧ (∃ e0 j y, W.H.ev e0 = .own t (t, i) j y ∧ (e0 = e ∨ W.H.issueOf e = some e0)) ∧ ld c = ld t.1 ∧ W.pc t i ∈ L ∧ (24 ≤ W.pc t i ∧ W.pc t i < 6503) ∧ i < (W.runs t).length := by
  have ho : o < smBytes := by unfold smBytes; omega
  obtain ⟨t, i, rc, hr, hv, hp, hroot, hld, h⟩ := control hl hi hw (by omega) (by omega)
  have hil : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hr).1
  have N := W.nx hr
  have far := List.all_eq_true.1 okB _ (List.mem_range.2 N.lt)
  have rest := rest_no hil hp
  have mem : L.any (Nat.beq (W.pc t i)) = true → W.pc t i ∈ L ∧ (24 ≤ W.pc t i ∧ W.pc t i < 6503) := fun h => by
    obtain ⟨q, h6, h7⟩ := List.any_eq_true.1 h
    rw [Nat.beq_eq] at h7
    exact ⟨h7 ▸ h6, all24 _ (h7 ▸ h6)⟩
  have mem2 : (L ++ L2).any (Nat.beq (W.pc t i)) = true → W.pc t i ∈ L ∨ W.pc t i ∈ L2 := fun h => by
    obtain ⟨q, h6, h7⟩ := List.any_eq_true.1 h
    rw [Nat.beq_eq] at h7
    exact List.mem_append.1 (h7 ▸ h6)
  refine ⟨t, i, rc, hr, hv, hp, hroot, hld, ?_⟩
  rcases h with ⟨h3, x, hx, hxw, v, j, hval, hj, he, -⟩ | ⟨a, m, v, v', p, j, hln, hval, hj, hm, he⟩ | ⟨dw, sw, dst, src, sz, q, v, j, hln, hval, hj, he⟩
  · obtain ⟨p, hp', h4⟩ := List.any_eq_true.1 h3
    rw [Nat.beq_eq] at h4
    have h5 := List.all_eq_true.1 okA _ hp'
    rw [← h4] at h5 hp'
    have h24 : 24 ≤ W.pc t i ∧ W.pc t i < 6503 := (by decide : ∀ p ∈ ctl, 24 ≤ p ∧ p < 6503) _ hp'
    simp only [Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h5
    rcases h5 with ((((h5 | h5) | h5) | h5) | h5) | h5
    · rcases mem2 h5 with h | h
      · exact ⟨h, h24, hil⟩
      · refine (outside_no (away hil hp h ((all24' _ h).2 x hx) hval).2 (by omega) (show j < 8 from ?_) he h1 h2 ho).elim
        have := (all24' _ h).2 x hx
        exact lt_of_lt_of_le hj (small_tap x hx this)
    · rw [rest] at h5; cases h5
    · omega
    · exfalso
      obtain ⟨h5z, h5⟩ := h5
      obtain ⟨p', h6, h7⟩ := List.any_eq_true.1 h5
      rw [Nat.beq_eq] at h7
      have key : ∀ a b y sm n tx, (p', a, b, y) ∈ freeL → (line p').2 = .arrive sm .cluster n (.disp y 32 0) (.imm 1) tx → False := fun a b y sm' n tx h8 h9 => by
        have h10 : (W.st t i).val (env k t) (.disp y 32 0) = some (1024 + 229584 + 8 * (W.ρ t i 144545 % 2)) := by first | exact free_addr hil hp h7 h8 | exact free_at hil hp h7 h8
        rw [h7, h9] at hx
        obtain rfl := List.mem_singleton.1 hx
        rw [show _ = _ from hval] at h10
        cases h10
        rw [adr_def] at he
        simp only at hj; omega
      simp only [backL, List.mem_cons, List.not_mem_nil, or_false] at h6
      rcases h6 with rfl | rfl | rfl | rfl
      · exact key _ _ _ _ _ _ (.tail _ (.head _)) rfl
      · exact key _ _ _ _ _ _ (.tail _ (.tail _ (.tail _ (.head _)))) rfl
      · exact key _ _ _ _ _ _ (.head _) rfl
      · exact key _ _ _ _ _ _ (.tail _ (.tail _ (.head _))) rfl
    · exfalso
      rw [Nat.beq_eq] at h5
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := line135
      obtain ⟨g1, -⟩ := at_head W hil.le h5 (by decide) c3 (by decide)
      obtain ⟨m, hm⟩ : ∃ m, i - (135 - 130) = m + 1 := by
        cases h : i - (135 - 130) with
        | zero => rw [h] at g1; have := (W.way t).pc0; have := (W.way t).code.cases; have g1 : (W.st t 0).pc = 130 := g1; omega
        | succ m => exact ⟨m, rfl⟩
      rw [hm] at g1
      have hml : m < (W.runs t).length := by omega
      have g2 := came_from W hml g1 (by decide) (by decide) (by decide +kernel)
      rw [c4, List.mem_singleton] at g2
      have g3 := (took_br hml g2 c5 c6).1 (by rw [g1]; decide)
      simp only [Term.eval, op_mov, op_lt, ln_num hml.le] at g3
      have g4 : ln t < 4 := by
        by_contra hc
        have := ln_lt t
        rw [ite_eq_right (by omega)] at g3; exact g3 rfl
      rw [h5, c1] at hx
      obtain rfl := List.mem_singleton.1 hx
      have g5 := val hil hp h5 (by decide) _ _ c2 (fun _ => rfl)
      rw [show _ = _ from hval] at g5; cases g5
      rw [adr_def] at he
      have := rk_lt t
      unfold sa at he
      simp only at hj; omega
    · exfalso
      have h6 := List.all_eq_true.1 h5 x hx
      rw [hxw, Bool.not_true, Bool.false_or] at h6
      have h7 := List.all_eq_true.1 (List.all_eq_true.1 taps_small _ (List.mem_range.2 N.lt)) x hx
      rw [ble_dec, decide_eq_true_eq] at h7
      exact outside_no (apart hil hp h24 h6 hval) (by omega) hj he h1 h2 ho
  · have hlt := text_line N.lt (by rw [show line (W.st t i).pc = _ from hln]; simp) (by rw [show line (W.st t i).pc = _ from hln]; simp)
    have h6 : W.pc t i ∈ L ∨ v < 2 ^ 25 ∧ outside lo hi0 8 v = true := by
      rw [show line (W.st t i).pc = _ from hln] at far
      simp only [Bool.or_eq_true, Bool.and_eq_true, ble_dec, decide_eq_true_eq, Option.any_eq_true] at far
      rcases far with (far | far) | far
      · rcases mem2 far with h | h
        · exact .inl h
        · exact .inr (away hil hp h (by rw [hln]; rfl) hval)
      · rw [show within restL (W.st t i).pc = false from rest] at far; cases far
      obtain ⟨h24, tm, h4, h5⟩ := far
      obtain ⟨σ, h6, -⟩ := tried hil hp ⟨h24, hlt⟩ h5
      have h7 := rd_ok N.win N.lt32 N.on.2 h4
      rw [hval] at h7
      rw [← Option.some.inj h7, Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h6
      exact .inr h6
    rcases h6 with h6 | h6
    · exact ⟨h6, all24 _ h6, hil⟩
    exfalso
    have h8 : p < 2 := by by_contra h; rw [W.set.mapa_none t (by omega)] at hm; cases hm
    rw [W.set.hmap t _ _ h6.1 h8] at hm
    cases hm
    refine outside_no (v := p * 2 ^ 24 + v % 2 ^ 24) ?_ (show 8 ≤ 1024 + lo by omega) hj he h1 h2 ho
    have h9 := h6.2
    simp only [outside, Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h9 ⊢
    omega
  · have hlt := text_line N.lt (by rw [show line (W.st t i).pc = _ from hln]; simp) (by rw [show line (W.st t i).pc = _ from hln]; simp)
    rw [show line (W.st t i).pc = _ from hln] at far
    simp only [Bool.or_eq_true, Bool.and_eq_true, ble_dec, decide_eq_true_eq] at far
    rcases far with (far | far) | far
    · rcases mem2 far with h | h
      · exact ⟨h, all24 _ h, hil⟩
      · exact (outside_no (away hil hp h (by rw [hln]; rfl) hval).2 (by omega) hj he h1 h2 ho).elim
    · rw [show within restL (W.st t i).pc = false from rest] at far; cases far
    exfalso
    exact outside_no (apart hil hp ⟨far.1, hlt⟩ far.2 hval) (by omega) hj he h1 h2 ho

/-- The accumulators' words are written by their lines only. -/
theorem acc_write {e : W.E} {c o : Nat} (hl : W.H.In e (sm k c o)) (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) (h1 : 229568 ≤ o) (h2 : o < 229600) :
    ∃ (t : Thread k) (i : Nat) (rc : Rec), (W.runs t)[i]? = some rc ∧ Valid (env k t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧ (∃ e0 j y, W.H.ev e0 = .own t (t, i) j y ∧ (e0 = e ∨ W.H.issueOf e = some e0)) ∧ ld c = ld t.1 ∧ W.pc t i ∈ acW ∧ (24 ≤ W.pc t i ∧ W.pc t i < 6503) ∧ i < (W.runs t).length :=
  zone_write (L := acW) (L2 := siL) (by decide) (by decide) (fun p hp => ⟨(by decide : ∀ p ∈ siL, 24 ≤ p) p hp, fun x hx => of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 si_taps p hp) x hx)⟩) acW_ok ac_far (fun h1 h2 h3 => acc_away h1 h2 h3) hl hi hw h1 h2
theorem stage_write {e : W.E} {c o : Nat} (hl : W.H.In e (sm k c o)) (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) (h1 : 229472 ≤ o) (h2 : o < 229568) :
    ∃ (t : Thread k) (i : Nat) (rc : Rec), (W.runs t)[i]? = some rc ∧ Valid (env k t) (W.st t i) rc (W.st t (i + 1)) ∧ W.Past t i ∧ (∃ e0 j y, W.H.ev e0 = .own t (t, i) j y ∧ (e0 = e ∨ W.H.issueOf e = some e0)) ∧ ld c = ld t.1 ∧ W.pc t i ∈ stW ∧ (24 ≤ W.pc t i ∧ W.pc t i < 6503) ∧ i < (W.runs t).length :=
  zone_write (L := stW) (L2 := []) (by decide) (by decide) (by simp) (by rw [List.append_nil]; exact stW_ok) st_far (fun _ _ h => by cases h) hl hi hw h1 h2

end World
end Lachesis.MegaMoeEightGpus

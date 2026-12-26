import Kernels.MegaMoe.Told2
import Kernels.MegaMoe.Told3
import Kernels.MegaMoe.Told4
import Kernels.MegaMoe.BarX
import Kernels.MegaMoe.Trap

/-! # The counts between the opening and the barriers

What stands before what, of the uses of a block's 16 counts. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- Every line of barrier `b`, own_count once. -/
def bw (b : Nat) : List (Nat × Int) := (barLs b).map fun K => (K, 1)
theorem lap_weigh {L : List Nat} (hL : L.Nodup) {st : Nat → State} : ∀ i, (cntL L st i : Int) = weigh st (L.map fun K => (K, 1)) i := by
  induction L with
  | nil =>
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp only [cntL, List.not_mem_nil, ite_false, Nat.add_zero]; exact ih
  | cons K L ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hL
    intro i
    have h3 : ∀ i, cntL (K :: L) st i = cnt st K i + cntL L st i := fun i => by
      induction i with
      | zero => rfl
      | succ i ih =>
        simp only [cntL, cnt, ih, List.mem_cons]
        by_cases h : (st i).pc = K
        · simp [h, h1]; omega
        · simp only [h, false_or, ite_false]; omega
    rw [h3]; push_cast; rw [ih h2 i]; simp [weigh]
theorem ct0 : ∀ q < len, potOk (tab [(0, 281, 0), (281, 311, 1), (311, 365, 2)]) (bw 0) q = true := tab_ok (by decide +kernel)
theorem ct1 : ∀ q < len, potOk (tab [(0, 365, 0), (365, 578, 1), (616, 852, 1), (5924, 5929, 1), (578, 616, 2), (852, 1170, 2)]) (bw 1) q = true := tab_ok (by decide +kernel)
theorem ct1' : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1177, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 2759, 0), (2759, 5431, 1), (5431, 5432, 2)]) (bw 1) q = true := tab_ok (by decide +kernel)
theorem ct9 : ∀ q < len, potOk (tab [(0, 248, 0), (1170, 1172, 0), (1184, 1188, 0), (1189, 1202, 0)]) (bw 9) q = true := tab_ok (by decide +kernel)
theorem bar0_far : ∀ p ∈ barLs 0, p = 280 ∨ p = 310 ∨ 867 ≤ p := by decide
theorem once287 : onceOk len [287] [(288, len)] = true ∧ onceOk len [153] [(154, len)] = true := by decide +kernel
theorem late_roles : roleAt 5507 % 2 ^ 16 = 0 ∧ roleAt 5613 % 2 ^ 16 = 0 := by decide +kernel
/-- What is known of a lane at the lines of the count. -/
theorem few_lanes : ([287, 292, 293, 304, 306].all fun p => tryAt p (.lit 0) fun w _ l _ _ => Nat.beq w 0 && Nat.blt l 16) = true ∧ tryAt 153 (.lit 0) (fun w _ l _ _ => Nat.beq w 0 && Nat.blt l 16) = true := by decide +kernel
theorem word_ops : isAt 153 (.disp 121 32 0) [] (fun _ r l _ => r * 2 ^ 24 + 1024 + 4 * l) = true ∧ isAt 287 (.disp 202 32 0) [] (fun _ r l _ => r * 2 ^ 24 + 1024 + 4 * l) = true ∧ isAt 293 (.disp 202 32 0) [] (fun _ r l _ => r * 2 ^ 24 + 1024 + 4 * l) = true := by decide +kernel
theorem word_lines : line 153 = (none, .st .weak (.sp .shared) 4 (.disp 121 32 0) [.imm 0]) ∧ line 287 = (none, .ld .weak (.sp .shared) 4 [203] (.disp 202 32 0)) ∧ line 293 = (none, .st .weak (.sp .shared) 4 (.disp 202 32 0) [.reg 208]) := by decide +kernel

namespace World
/-- What a copy's unit has. -/
theorem mem_copy {rc : Rec} {l1 l2 l3 : List Loc} {u0 : Val} {A : AsyncOp} {sg : Option (Access Loc Nat .unit)} (h : rc = ⟨[[.issue A]], [[⟨l1, .read .weak (.feed .src) u0⟩, ⟨l2, .copy 0⟩] ++ sg.toList ++ (if l3.isEmpty then [] else [⟨l3, .write .weak 0⟩])]⟩) {a j : Nat} {b0 : Access Loc Nat .unit} (hb : (rc.unit[a]?).bind (·[j]?) = some b0) :
    (∃ u, b0 = ⟨l1, .read .weak (.feed .src) u⟩) ∨ b0 ∈ sg.toList ∨ (b0.op = .copy 0 ∧ b0.fp = l2) ∨ b0.op = .write .weak 0 ∧ b0.fp = l3 := by
  rw [h] at hb
  obtain ⟨un, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
  have h1 := List.mem_singleton.1 (List.mem_of_getElem? h1)
  have h2 := List.mem_of_getElem? h2
  rw [h1] at h2
  rcases List.mem_append.1 h2 with h2 | h2
  · rcases List.mem_append.1 h2 with h2 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact .inl ⟨_, rfl⟩
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inl h2)
  · split at h2
    · cases h2
    · rw [List.mem_singleton.1 h2]; exact .inr (.inr (.inr ⟨rfl, rfl⟩))
theorem lap_at {b : Nat} {l : List (Nat × Nat × Int)} (h : ∀ q < len, potOk (tab l) (bw b) q = true) (hb : (barLs b).Nodup) {t : Thread k} {i : Nat} {a : Int} (hi : i < (W.runs t).length) (ha : tab l (W.pc t i) = some a) : (cntL (barLs b) (W.st t) i : Int) = a := by
  rw [lap_weigh hb]; exact (W.way t).pot h hi.le ((W.way t).pc_lt hi) ha

/-- An event's record is among its thread's. -/
theorem ev_len {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (h : W.H.ev e = .own t (t, i) j y) : i < (W.runs t).length := by
  obtain ⟨_, _, _, h1, h2, -⟩ := own_pos h; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1

/-- **What a lane of the count does is before the late copies into its block's counts.** -/
theorem late_after {x w : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} {o : Nat} (hx : W.H.ev x = .own t (t, i) j y) (htc : W.H.tcgen05 x = false) (hpx : W.H.proxy x = .generic) (hw4 : wp t < 4) (hpc : W.pc t i < 364) (hl : W.H.In w (sm t.1 o)) (ho : o < 64) (hw : W.H.Writes w)
    {u : Thread k} {i' : Nat} {rc : Rec} (hr : (W.runs u)[i']? = some rc) (hv : Valid (env k d u) (W.st u i') rc (W.st u (i' + 1))) (hp : W.Past u i') (hroot : ∃ e0 j y, W.H.ev e0 = .own u (u, i') j y ∧ (e0 = w ∨ W.H.issueOf w = some e0)) (hc : t.1.val = u.1.val) (hlate : lateB (W.pc u i') = true) : W.H.Cause x w := by
  have hi' := (List.getElem?_eq_some_iff.1 hr).1
  have hlt := (W.way u).pc_lt hi'
  have h1 : W.pc u i' = 5507 ∨ W.pc u i' = 5613 := by simpa [lateB, Nat.beq_eq] using hlate
  obtain ⟨g, i1, hln⟩ : ∃ g i1, line (W.pc u i') = (g, i1) := ⟨_, _, rfl⟩
  have N := W.nx hr
  have h24 : 24 ≤ W.pc u i' := by omega
  have hwu : 8 ≤ wp u := by
    have hrole := role hi' hp h24
    have key : ∀ m n j, m % 2 ^ n = 0 → m.testBit j = true → n ≤ j := fun m n j h0 h1 => by
      by_contra h2
      have := Nat.testBit_mod_two_pow m n j
      rw [h0, Nat.zero_testBit, h1] at this; simp at this; omega
    have := key _ 16 _ (by rcases h1 with h | h <;> rw [h] <;> [exact late_roles.1; exact late_roles.2]) hrole
    have := rk_lt u; omega
  -- its copy
  have h14 := List.all_eq_true.1 late_own (W.pc u i') (by rcases h1 with h | h <;> rw [h] <;> decide)
  have hb := List.all_eq_true.1 bulks_ptr _ (List.mem_range.2 hlt)
  have hs := List.all_eq_true.1 low_sig _ (List.mem_range.2 hlt)
  unfold bulkPtr at hb
  rw [hln] at h14 hb hs
  have hsp := home_sm W t.1 o
  cases i1 with
  | cpBulk dw sw dst src sz mb cm gg =>
    cases dw with
    | sp _ => cases h14
    | generic => cases h14
    | cluster =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hb
    obtain ⟨⟨⟨rfl, rfl⟩, -⟩, hsp'⟩ := hb
    obtain ⟨rfl, hsp'⟩ : sw = .sp .global ∧ spanOk (W.pc u i') src sz = true := by simpa using hsp'
    cases sz with
    | tile _ => cases h14
    | im2col _ _ => cases h14
    | bytes n0 =>
    have hg : g = none := by
      have := List.all_eq_true.1 special_plain _ (List.mem_range.2 hlt)
      rw [hln] at this; simpa [special] using this
    subst hg
    obtain ⟨vd, vs, vm, ps, ls, ld', lf, sg, u0, u1, hvd, -, h3, hps, -, hld, hlf, hsg, hrc⟩ := N.rec_bulk hln hv (.inl ⟨_, rfl⟩)
    obtain ⟨e0, j0, y0, he0, h4⟩ := hroot
    -- it is the copy's own write
    obtain ⟨b, hb, hob, hfp⟩ : ∃ b, W.H.ev w = .unit e0 b ∧ W.H.obj w = false ∧ ∀ l ∈ W.H.fp w, ∃ o, l = sm u.1 o := by
      rcases h4 with rfl | h4
      · exfalso
        obtain ⟨_, n, rc', q1, q2, q3⟩ := own_pos he0
        cases q1
        obtain rfl := Option.some.inj (hr.symm.trans q2)
        rw [hrc] at q3
        obtain ⟨st, q4, q5⟩ := Option.bind_eq_some_iff.1 q3
        have q6 := List.mem_singleton.1 (List.mem_of_getElem? q4)
        rw [q6] at q5
        have q7 := List.mem_singleton.1 (List.mem_of_getElem? q5)
        rw [q7] at he0
        simp [Exec.Writes, Exec.acc?, he0] at hw
      · obtain ⟨b, hb⟩ := unitOf_some h4
        refine ⟨b, hb, ?_⟩
        obtain ⟨t', n, u', j', rc', b0, x', q1, q2, q3, -, q4, -, q6, q5, -, -⟩ := unit_pos hb
        rw [he0] at q3; cases q3
        obtain rfl := Option.some.inj (hr.symm.trans q1)
        have hsg' : ∀ {s q w' v}, b0.op = .rmw s q w' v → False := fun {s q w' v} q8 => by
          have hin : sm t.1 o ∈ b0.fp := by simp only [Exec.In, Exec.fp, hb] at hl; rw [← q4]; exact hl
          rcases mem_copy hrc q2 with q9 | q9 | ⟨q9, -⟩ | ⟨q9, -⟩
          · obtain ⟨u2, rfl⟩ := q9; cases q8
          · cases vm with
            | none => cases hsg; cases q9
            | some m =>
              cases mb with
              | none => cases h3
              | some mq =>
              simp only [Option.mapM_some, Option.bind_eq_bind, Option.map_eq_map, Option.map_eq_some_iff] at h3 hsg
              obtain ⟨m', g1, g2⟩ := h3
              cases g2
              obtain ⟨sg', ⟨l1, g3, rfl⟩, rfl⟩ := hsg
              cases Option.mem_toList.1 q9
              obtain ⟨j1, g4, g5⟩ := mem_bytes g3 hin
              obtain ⟨c', o', g6, g7, g8, g9, g10⟩ := W.set.both_inv u g5
              obtain ⟨rfl, rfl⟩ := sm_inj g10
              have hs' := hs
              rw [Bool.and_eq_true, Bool.or_eq_true] at hs'
              have := hs'.2.elim (fun h => (far_out hi' hp h g1).1) fun h => apart hi' hp h24 h g1
              exact outside_no this (by decide) g4 g9 (Nat.zero_le _) ho g8
          · rw [q9] at q8; cases q8
          · rw [q9] at q8; cases q8
        refine ⟨?_, fun l hl' => ?_⟩
        swap
        · have hw0 : b0.op.writes = true := by rw [← q5]; simpa [Exec.Writes, Exec.acc?, hb] using hw
          have hl' : l ∈ b0.fp := by rw [← q4]; simpa only [Exec.fp, hb] using hl'
          have own : ∀ {f : Option Nat × Nat → Bool} {ls : List Loc}, (ps.filter f).mapM (fun p => (env k d u).locate .cluster 1 p.2) = some ls → l ∈ ls → ∃ o, l = sm u.1 o := fun {f ls} g1 g2 => by
            obtain ⟨p, g3, g4⟩ := mapM_mem g1 l g2
            obtain ⟨c', o', g6, g7, g8, g9, g10⟩ := W.set.both_inv u g4
            obtain ⟨tm, h15, h16⟩ := (Option.any_eq_true _ _).1 h14
            obtain ⟨σ, h17, -⟩ := tried hi' hp h24 h16
            rw [rd_ok N.win N.lt32 N.on.2 h15] at hvd
            rw [Option.some.inj hvd, Bool.and_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at h17
            obtain ⟨tm', h18, h19⟩ := (Option.any_eq_true _ _).1 hsp'
            obtain ⟨σ', h20, -⟩ := tried hi' hp h24 h19
            rw [ble_dec, decide_eq_true_eq] at h20
            have hps := hps
            unfold Env.copies at hps
            replace hps := bind_iff.1 hps
            obtain ⟨kv, h21, hps⟩ := hps
            rw [rd_ok N.win N.lt32 N.on.2 h18] at h21
            cases h21
            replace hps := bind_iff.1 hps
            obtain ⟨_, -, hps⟩ := hps
            cases hps
            obtain ⟨j, h22, rfl⟩ := List.mem_map.1 (List.mem_filter.1 g3).1
            rw [List.mem_range] at h22
            simp only at g9
            have h23 : rk u = u.1.val % 2 := rfl
            refine ⟨o', ?_⟩
            rw [g10]; congr 1
            rw [adr_def] at g9; unfold smBytes at g8; unfold ld at g6; omega
          rcases mem_copy hrc q2 with q9 | q9 | ⟨-, q9⟩ | ⟨-, q9⟩
          · obtain ⟨u2, rfl⟩ := q9; cases hw0
          · exfalso
            cases vm with
            | none => cases hsg; cases q9
            | some m =>
              simp only [Option.mapM_some, Option.bind_eq_bind, Option.map_eq_map, Option.map_eq_some_iff] at hsg
              obtain ⟨sg', ⟨l1, g3, rfl⟩, rfl⟩ := hsg
              cases Option.mem_toList.1 q9
              exact hsg' rfl
          · rw [q9] at hl'; exact own hld hl'
          · rw [q9] at hl'; exact own hlf hl'
        rw [obj_unit hb]
        cases ho' : b.op with
        | rmw s q w' v =>
          exact (hsg' (q6 s q w' v ho')).elim
        | _ => rfl
    -- the fence behind the barrier
    obtain ⟨jf, k1, k2, -⟩ := (W.way u).since_dom late_there.1 hi'.le (by rcases h1 with h | h <;> rw [show (W.st u i').pc = _ from h] <;> decide) hlt
    have k2 : W.pc u jf = 5431 := k2
    obtain ⟨f, hf⟩ := fence_there he0 k1 (by rw [k2]; exact late_there.2)
    have hjf : jf < (W.runs u).length := by omega
    have c1 := lap_at ct1 (by decide) (ev_len hx) (show tab _ (W.pc t i) = some 0 by simp only [tab]; rw [show (Nat.ble 0 (W.pc t i) && Nat.blt (W.pc t i) 365) = true by rw [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq]; omega]; rfl)
    have c2 := lap_at ct1' (by decide) hjf (show tab _ (W.pc u jf) = some 2 by rw [k2]; rfl)
    have tf : W.H.tcgen05 f = false := by simp [Exec.tcgen05, hf]
    have t0 : W.H.tcgen05 e0 = false := by
      obtain ⟨_, n, rc', q1, q2, q3⟩ := own_pos he0
      cases q1
      obtain rfl := Option.some.inj (hr.symm.trans q2)
      rw [hrc] at q3
      obtain ⟨st, q4, q5⟩ := Option.bind_eq_some_iff.1 q3
      have q6 := List.mem_singleton.1 (List.mem_of_getElem? q4)
      rw [q6] at q5
      rw [List.mem_singleton.1 (List.mem_of_getElem? q5)] at he0
      simp only [Exec.tcgen05, he0]; split <;> rfl
    have hxf : W.H.BasePath x f := bar_cross (b := 1) hx hf hc (by change wp t ∈ [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by have := W.wp_lt u; change wp u ∈ [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by change W.pc t i ∉ [364, 577, 2758, 5430]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by change cntL (barLs 1) _ _ < cntL (barLs 1) _ _; omega) htc tf
    have hfw : W.H.BasePath f w := (path hf he0 (.inl k1) tf t0).trans (IssueEdge.base ⟨hob, by simp [Exec.issueOf, hb]⟩)
    have hne : x ≠ w := fun he => by rw [he, hb] at hx; cases hx
    refine .inl (.cross hne hxf.reach (.inl hpx) ?_ hfw)
    have hall : ∀ l, W.H.In w l → W.H.space l = .shared ∧ W.H.home l = u.1.val := fun l hl => by
      obtain ⟨o', rfl⟩ := hfp l hl
      exact ⟨(home_sm W _ _).2.1, (home_sm W _ _).1⟩
    have hcf : W.H.ctaOf f = u.1.val := cta_own hf
    cases hpw : W.H.proxy w with
    | generic => exact .inl rfl
    | async => exact .inr (ProxyFence.shared hf hpw ((ctaOf_shared hpw hall (List.ne_nil_of_mem hl)).trans hcf.symm) fun l hl => hcf ▸ hall l hl)
    | texture => exact (unit_ne_texture (i := e0) (by simp [Exec.issueOf, hb]) hpw).elim
    | tensormap => exact (Writes.proxy_ne hw hpw).elim
  | _ => cases h14
end World
end Lachesis.MegaMoe

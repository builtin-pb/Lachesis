import Kernels.MegaMoeEightGpus.ToldW
import Kernels.MegaMoeEightGpus.OwnShut
import Kernels.MegaMoeEightGpus.ToldB
import Kernels.MegaMoeEightGpus.Turn
import Kernels.MegaMoeEightGpus.BarX
import Kernels.MegaMoeEightGpus.Spec

/-! # Who writes a block's counters -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The last part's lines at the front of shared memory: two copies of results into the block's own, and loads of them. -/
theorem last_lines : (lastUse.all fun p => Nat.beq (roleAt p % 2 ^ 16) 0 && Nat.ble 5805 p && Nat.blt p 6483 && match line p with
  | (none, .cpBulk .cluster (.sp .global) dst _ (.bytes n) (some q) none false) => awayB (clearB 0 1536) p q 8 && ((rd (bankAt p) dst).any fun t => tryAt p t fun _ r _ _ v => Nat.beq (v / 2 ^ 24) r && Nat.blt (v % 2 ^ 24) (2 ^ 22)) && (rd (bankAt p) n).any fun t => tryAt p t fun _ _ _ _ v => Nat.blt v (2 ^ 22)
  | (none, .ld ..) => true
  | _ => false) = true := by decide +kernel
theorem late_fence : domOk 5804 [(5805, 6483)] = true ∧ line 5804 = (none, .fence (.proxy (.sp .shared))) := by decide +kernel
theorem bar1_first : ∀ q < tlen, potOk (tab [(0, 531, 0)]) ((barLs 1).map fun K => (K, 1)) q = true := tab_ok (by decide +kernel)
theorem bar1_late : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 3279, 0), (3279, 5804, 1), (5804, 6483, 2), (6492, 6502, 1)]) ((barLs 1).map fun K => (K, 1)) q = true := tab_ok (by decide +kernel)

namespace World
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

/-- **Who writes the first 1,536 bytes of a block's shared array**: a line of the count, or of the last part. -/
theorem low_write {e : W.E} {c o : Nat} (hl : W.H.In e (sm k c o)) (hi : ¬W.H.IsInit e) (hw : W.H.Writes e) (ho : o < 1536) :
    ∃ (t : Thread k) (i : Nat), i < (W.runs t).length ∧ W.Past t i ∧ (W.pc t i ∈ cntUse ∨ W.pc t i ∈ lastUse) ∧ W.Of e t i := by
  obtain ⟨t, i, h1, h2, h3, h4⟩ := shut_write (fun {_ _} h1 h2 {_ _ _ _} h3 {_ _ _ _} h4 h5 => generic_far h1 h2 h3 h4 h5) cntShut (.inr ⟨by decide, by decide⟩) (by unfold smBytes; decide) hl hi hw (Nat.zero_le o) ho
  exact ⟨t, i, h1, h2, List.mem_append.1 h3, h4⟩

/-- **What a lane of the count does is before what the last part writes into its block's counters.** -/
theorem late_after {x w : W.E} {t u : Thread k} {i j i' c o : Nat} {y : Ev Loc} (hx : W.H.ev x = .own t (t, i) j y) (htc : W.H.tcgen05 x = false) (hpx : W.H.proxy x = .generic) (hw4 : wp t < 4) (hpc : W.pc t i < 530) (hl : W.H.In w (sm k c o)) (ho : o < 1536) (hw : W.H.Writes w)
    (hi' : i' < (W.runs u).length) (hp : W.Past u i') (hu : W.Of w u i') (hm : W.pc u i' ∈ lastUse) (ad : W.H.address x = some 0) : u.1.val = c ∧ (t.1.val = c → W.H.Cause x w) := by
  have hln := List.all_eq_true.1 last_lines _ hm
  simp only [Bool.and_eq_true, Nat.beq_eq, ble_dec, blt_dec, decide_eq_true_eq] at hln
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hln⟩ := hln
  have hrole := role hi' hp (by omega)
  have hwu : 8 ≤ wp u := by
    by_contra h
    have h4 := Nat.testBit_mod_two_pow (roleAt (W.pc u i')) 16 (2 * wp u + rk u)
    have := rk_lt u
    rw [h1, hrole, Nat.zero_testBit, decide_eq_true (by omega)] at h4; cases h4
  have hr := List.getElem?_eq_getElem hi'
  have N := W.nx hr
  obtain ⟨e0, j0, y0, he0, h4⟩ := hu
  have wrote : ∀ {b : Ev Loc}, W.H.ev w = .own u (u, i') j0 b → ∃ a, b = .acc a ∧ a.op.writes = true := fun {b} h => by
    unfold Exec.Writes at hw; rw [h] at hw
    cases b with
    | acc a => exact ⟨a, rfl, by simpa [Exec.acc?, h] using hw⟩
    | _ => simp [Exec.acc?, h] at hw
  have hv : Valid (env k u) (W.st u i') (W.runs u)[i'] (W.st u (i' + 1)) := by
    rcases N.next with hv | hf
    · exact hv
    · exfalso
      have hrc := (N.fails (hl := (rfl : line (W.st u i').pc = ((line (W.st u i').pc).1, (line (W.st u i').pc).2))) hf).1
      rcases h4 with rfl | h4
      · obtain ⟨_, n, rc', q1, q2, q3⟩ := own_pos he0
        cases q1
        obtain rfl := Option.some.inj (hr.symm.trans q2)
        obtain ⟨a, rfl, -⟩ := wrote he0
        rw [hrc] at q3; obtain ⟨st, q4, q5⟩ := Option.bind_eq_some_iff.1 q3
        have q6 := List.mem_singleton.1 (List.mem_of_getElem? q4)
        rw [q6] at q5
        have q7 := List.mem_singleton.1 (List.mem_of_getElem? q5); cases q7
      · obtain ⟨b, hb⟩ := unitOf_some h4
        obtain ⟨t', n, u', j', rc', b0, x', q1, q2, q3, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, he0⟩)
        rw [he0] at q3; cases q3
        obtain rfl := Option.some.inj (hr.symm.trans q1)
        rw [hrc] at q2; simp at q2
  split at hln
  · rename_i dst src n q hl0
    rw [Bool.and_eq_true, Bool.and_eq_true] at hln
    obtain ⟨⟨m1, m2⟩, m3⟩ := hln
    obtain ⟨vd, vs, vm, ps, ls, ld', lf, sg, u0, u1, hvd, -, hvm, hps, -, hld, hlf, hsg, hrc⟩ := N.rec_bulk hl0 hv (.inl ⟨_, rfl⟩)
    -- the event is of the copy's unit: its own stores, or its signal
    have hsp : ∀ c' o', W.H.space (sm k c' o') = .shared ∧ W.H.home (sm k c' o') = (k.κ.val, c') := fun c' o' => ⟨(home_sm W _ _).2, (home_sm W _ _).1⟩
    obtain ⟨b, hb⟩ : ∃ b, W.H.ev w = .unit e0 b := by
      rcases h4 with rfl | h4
      · exfalso
        obtain ⟨_, n', rc', q1, q2, q3⟩ := own_pos he0
        cases q1
        obtain rfl := Option.some.inj (hr.symm.trans q2)
        obtain ⟨a, rfl, -⟩ := wrote he0
        rw [hrc] at q3
        obtain ⟨st, q4, q5⟩ := Option.bind_eq_some_iff.1 q3
        have q6 := List.mem_singleton.1 (List.mem_of_getElem? q4)
        rw [q6] at q5
        cases List.mem_singleton.1 (List.mem_of_getElem? q5)
      · exact unitOf_some h4
    obtain ⟨t', n', u', j', rc', b0, x', q1, q2, q3, -, q4, -, q6, q5, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, he0⟩)
    rw [he0] at q3; cases q3
    obtain rfl := Option.some.inj (hr.symm.trans q1)
    have hin : sm k c o ∈ b0.fp := by rw [← q4]; exact (in_unit hb).1 hl
    have hw0 : b0.op.writes = true := by rw [← q5]; simpa [Exec.Writes, Exec.acc?, hb] using hw
    -- where it lands
    have own : ∀ {f : Option Nat × Nat → Bool} {ls : List Loc}, (ps.filter f).mapM (fun p => (env k u).locate .cluster 1 p.2) = some ls → ∀ l ∈ ls, ∃ o, l = sm k u.1 o := fun {f ls} g1 l g2 => by
      obtain ⟨p, g3, g4⟩ := mapM_mem g1 l g2
      obtain ⟨c', o', g6, g7, g8, g9, g10⟩ := W.set.both_inv u g4
      obtain ⟨tm, h15, h16⟩ := (Option.any_eq_true _ _).1 m2
      obtain ⟨σ, h17, -⟩ := tried hi' hp ⟨by omega, by omega⟩ h16
      rw [rd_ok N.win N.lt32 N.on.2 h15] at hvd
      rw [Option.some.inj hvd, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h17
      obtain ⟨tm', h18, h19⟩ := (Option.any_eq_true _ _).1 m3
      obtain ⟨σ', h20, -⟩ := tried hi' hp ⟨by omega, by omega⟩ h19
      rw [decide_eq_true_eq] at h20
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
    have hsg : b0 ∉ sg.toList := fun q9 => by
      obtain ⟨vq, r1, r2⟩ : ∃ vq, (W.st u i').val (env k u) q = some vq ∧ vm = some vq := by
        simp only [Option.mapM_some, Option.bind_eq_bind, Option.map_eq_map, Option.map_eq_some_iff] at hvm
        obtain ⟨m', g1, g2⟩ := hvm; exact ⟨m', g1, g2.symm⟩
      subst r2
      simp only [Option.mapM_some, Option.bind_eq_bind, Option.map_eq_map, Option.map_eq_some_iff] at hsg
      obtain ⟨sg', ⟨l1, g3, rfl⟩, rfl⟩ := hsg
      cases Option.mem_toList.1 q9
      obtain ⟨j1, g4, g5⟩ := mem_bytes g3 hin
      obtain ⟨c', o', g6, g7, g8, g9, g10⟩ := W.set.both_inv u g5
      obtain ⟨rfl, rfl⟩ := sm_inj g10
      exact shut_no (apartB hi' hp ⟨by omega, by omega⟩ m1 r1) (by decide) g4 g9 (Nat.zero_le _) ho g8
    obtain ⟨hob0, hfp⟩ : b0.op.obj = false ∧ ∀ l ∈ b0.fp, ∃ o, l = sm k u.1 o := by
      rw [hrc] at q2
      obtain ⟨un, g1, g2⟩ := Option.bind_eq_some_iff.1 q2
      have g1 := List.mem_singleton.1 (List.mem_of_getElem? g1)
      have g2 := List.mem_of_getElem? g2
      rw [g1] at g2
      rcases List.mem_append.1 g2 with g2 | g2
      · rcases List.mem_append.1 g2 with g2 | g2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at g2
          rcases g2 with rfl | rfl
          · cases hw0
          · exact ⟨rfl, own hld⟩
        · exact (hsg g2).elim
      · split at g2
        · cases g2
        · rw [List.mem_singleton.1 g2]; exact ⟨rfl, own hlf⟩
    obtain ⟨o1, h5⟩ := hfp _ hin
    obtain ⟨rfl, -⟩ := sm_inj h5
    refine ⟨rfl, fun hc => ?_⟩
    have hob : W.H.obj w = false := by
      rw [obj_unit hb]
      cases ho' : b.op with
      | rmw s q w' v => rw [q6 s q w' v ho'] at hob0; exact hob0
      | _ => rfl
    have hall : ∀ l, W.H.In w l → ∃ o, l = sm k u.1 o := fun l hl' => by
      unfold Exec.In at hl'
      rw [fp_unit_lone hb fun l h => by rw [q4] at h; obtain ⟨o, rfl⟩ := hfp l h; infer_instance, q4] at hl'
      exact hfp l hl'
    -- the fence behind the barrier
    obtain ⟨jf, k1, k2, -⟩ := (W.way u).since_dom late_fence.1 hi'.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨h2, h3⟩) (by change W.pc u i' < _; unfold tlen; omega)
    have k2 : W.pc u jf = 5804 := k2
    obtain ⟨f, hf⟩ := fence_there he0 k1 (by rw [k2]; exact late_fence.2)
    have hjf : jf < (W.runs u).length := by omega
    have hil : i < (W.runs t).length := by obtain ⟨_, _, _, q1, q2, -⟩ := own_pos hx; cases q1; exact (List.getElem?_eq_some_iff.1 q2).1
    have c1 : (cntL (barLs 1) (W.st t) i : Int) = 0 := by
      rw [lap_weigh (by decide)]
      refine (W.way t).pot bar1_first hil.le (by change W.pc t i < _; unfold tlen; omega) ?_
      change tab _ (W.pc t i) = _
      simp only [tab]; rw [show (Nat.ble 0 (W.pc t i) && Nat.blt (W.pc t i) 531) = true by rw [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq]; omega]; rfl
    have c2 : (cntL (barLs 1) (W.st u) jf : Int) = 2 := by
      rw [lap_weigh (by decide)]
      exact (W.way u).pot bar1_late hjf.le (by change W.pc u jf < _; rw [k2]; decide) (by change tab _ (W.pc u jf) = _; rw [k2]; rfl)
    have tf : W.H.tcgen05 f = false := by simp [Exec.tcgen05, hf]
    have t0 : W.H.tcgen05 e0 = false := by
      obtain ⟨_, n1, rc1, q7, q8, q9⟩ := own_pos he0
      cases q7
      obtain rfl := Option.some.inj (hr.symm.trans q8)
      rw [hrc] at q9
      obtain ⟨st, q10, q11⟩ := Option.bind_eq_some_iff.1 q9
      have q12 := List.mem_singleton.1 (List.mem_of_getElem? q10)
      rw [q12] at q11
      rw [List.mem_singleton.1 (List.mem_of_getElem? q11)] at he0
      simp only [Exec.tcgen05, he0]; split <;> rfl
    have hxf : W.H.BasePath x f := bar_cross (b := 1) hx hf hc (by change wp t ∈ [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by have := W.wp_lt u; change wp u ∈ [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by change W.pc t i ∉ [530, 784, 3278, 5803]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by change cntL (barLs 1) _ _ < cntL (barLs 1) _ _; omega) htc tf
    have hfw : W.H.BasePath f w := (path hf he0 (.inl k1) tf t0).trans (IssueEdge.base ⟨hob, by simp [Exec.issueOf, hb]⟩)
    have hne : x ≠ w := fun he => by rw [he, hb] at hx; cases hx
    have hcf : W.H.ctaOf f = (k.κ.val, u.1.val) := W.he.own_cta hf
    have hall' : ∀ l, W.H.In w l → W.H.space l = .shared ∧ W.H.home l = (k.κ.val, u.1.val) := fun l hl => by obtain ⟨o', rfl⟩ := hall l hl; exact hsp _ _
    have adw : W.H.address w = some 0 := by
      unfold Exec.address; rw [hb]
      change k.S.host.address b.fp = some 0
      rw [q4]
      cases h : b0.fp with
      | nil => rw [h] at hin; cases hin
      | cons l ls =>
        obtain ⟨o', rfl⟩ := hfp l (by rw [h]; exact .head _)
        rw [sm_def]; exact Launches.address_own (by intro _ _ h; cases h) _
    refine .inl (.cross hne hxf.reach (.inl hpx) ?_ hfw (ad.trans adw.symm))
    cases hpw : W.H.proxy w with
    | generic => exact .inl rfl
    | async => exact .inr (ProxyFence.shared hf hpw ((ctaOf_shared hpw hall' (List.ne_nil_of_mem hl) fun l hl => by obtain ⟨o', rfl⟩ := hall l hl; infer_instance).trans hcf.symm) fun l hl => hcf ▸ hall' l hl)
    | texture => exact (unit_ne_texture (i := e0) (by simp [Exec.issueOf, hb]) hpw).elim
    | tensormap => exact (Writes.proxy_ne hw hpw).elim
  · rename_i hl0
    exfalso
    obtain ⟨v, ls, u1, pk, -, -, hrc, -⟩ := N.rec_ld hl0 hv
    rcases h4 with rfl | h4
    · obtain ⟨_, n, rc', q1, q2, q3⟩ := own_pos he0
      cases q1
      obtain rfl := Option.some.inj (hr.symm.trans q2)
      obtain ⟨a, rfl, ha⟩ := wrote he0
      rw [hrc] at q3; obtain ⟨st, q4, q5⟩ := Option.bind_eq_some_iff.1 q3
      have q6 := List.mem_singleton.1 (List.mem_of_getElem? q4)
      rw [q6] at q5
      obtain ⟨⟨l, j⟩, -, q8⟩ := List.mem_map.1 (List.mem_of_getElem? q5)
      injection q8 with q8; subst q8; cases ha
    · obtain ⟨b, hb⟩ := unitOf_some h4
      obtain ⟨t', n, u', j', rc', b0, x', q1, q2, q3, -⟩ := unit_pos hb (.inr ⟨_, _, _, _, he0⟩)
      rw [he0] at q3; cases q3
      obtain rfl := Option.some.inj (hr.symm.trans q1)
      rw [hrc] at q2; simp at q2
  · cases hln
end World
end Lachesis.MegaMoeEightGpus

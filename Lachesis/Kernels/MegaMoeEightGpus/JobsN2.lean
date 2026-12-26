import Kernels.MegaMoeEightGpus.JobsN

/-! # The tasks' words are safe

The scheduler's lanes write a slot's words in every second round, each time after all lanes that hear of tasks have freed it, and a lane reads them between its wait for the slot and its release. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

namespace World
/-- **What a load of a task reads**: a word of its block's slot, of the round that the lane is in. -/
structure TaskLoad (W : World k C) (c n x : Nat) (e : W.E) (t : Thread k) (i j : Nat) (v : Val) : Prop where
  con : Con t
  home : t.1.val = c
  low : x < 8
  lt : i < (W.runs t).length
  after : (lp t).K < W.pc t i
  upto : W.pc t i < fen (lp t)
  round : rnd W t i = n + 1
  line : W.pc t i ∈ taskLd
  ev : W.H.ev e = .own t (t, i) j (.acc ⟨slot4 k c (n % 2) x, .read .weak .ret v⟩)

theorem load_ev {e : W.E} {t : Thread k} {i j m0 : Nat} {b : Access Loc Empty .thread} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hpc : W.pc t i ∈ taskLd) (h4 : W.H.ev e = .own t (t, i) j (.acc b)) (h5 : (rc.own[j]?).bind (·[m0]?) = some (.acc b)) : ∃ n x v, W.TaskLoad t.1 n x e t i j v := by
  obtain ⟨x, m, a, hx⟩ := ld_infos _ hpc
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have hp := past_of h4
  have h := List.all_eq_true.1 infos_ok _ hx
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h24⟩, h65⟩, hxm, hm4⟩, h3⟩ := h
  have hrole := role hi hp (by omega)
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 h3 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [hrole] at h3
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h3
  obtain ⟨⟨⟨⟨⟨⟨g4, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩ := h3
  have hcon : Con t := ⟨g4, g5⟩
  have g8 : (lp t).K < W.pc t i := g8
  have g9 : W.pc t i < fen (lp t) := g9
  have hpl : W.pc t i < tlen := h65
  obtain ⟨s1, -, s3⟩ := (lp1 t).slot (p := W.pc t i) ⟨g7, lt_trans (lp2 t).pK.2.1 g8, hpl⟩ (by rw [ite_eq_left g8]; exact g10) hi rfl
  rw [ite_eq_left g8] at s1
  have s3 := s3 g8
  have hrn : rnd W t i = rnd W t i - 1 + 1 := (Nat.sub_add_cancel s3).symm
  split at h1
  swap
  · cases h1
  rename_i ds s hl
  simp only [Bool.and_eq_true, beq_dec, decide_eq_true_eq] at h1
  obtain ⟨⟨h11, h12⟩, h13⟩ := h1
  have N' := W.nx hr
  have hv := valid_of_ev h4 (by simp) hr
  have e1 := val hi hp rfl ⟨h24, h65⟩ _ _ h13 (fun h => by rw [h _ (List.mem_singleton.2 rfl)])
  have ea : W.ρ t i a = (rnd W t i - 1) % 2 := by rw [← g6]; exact s1
  rw [ea] at e1
  have hel : (env k t).elems (.sp .shared) 4 ds.length (sa (rk t) (229376 + 32 * ((rnd W t i - 1) % 2) + 4 * x)) = some ((List.range ds.length).map fun j => slot4 k t.1 ((rnd W t i - 1) % 2) (x + j)) := by
    rw [h11]
    have hm : m = 1 ∨ m = 2 ∨ m = 4 := by
      obtain ⟨q, hq, hq'⟩ := List.any_eq_true.1 hm4
      rw [Nat.beq_eq] at hq'; subst hq'
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hq
    rw [Nat.beq_eq] at hxm
    have hs2 : (rnd W t i - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
    generalize (rnd W t i - 1) % 2 = s0 at hs2
    have ho : ∀ o al, o < smBytes → o % al = 0 → 1024 % al = 0 → (env k t).locate (.sp .shared) al (sa (rk t) o) = some (sm k t.1 o) := fun o al h1 h2 h3 => by
      have := W.set.own t (o := o) (al := al) h1 h2 h3
      rw [adr_def] at this; exact this
    unfold Env.elems
    refine bind_eq (a := ()) ?_ (mapM_all fun j hj => mapM_all fun q hq => ?_)
    · rw [guard_iff, ho _ _ (by unfold smBytes; omega) (by rcases hm with rfl | rfl | rfl <;> omega) (by rcases hm with rfl | rfl | rfl <;> decide)]; rfl
    · rw [List.mem_range] at hj hq
      rw [show sa (rk t) (229376 + 32 * s0 + 4 * x) + j * 4 + q = sa (rk t) (229376 + 32 * s0 + 4 * (x + j) + q) by unfold sa; omega]
      exact ho _ _ (by unfold smBytes; omega) (Nat.mod_one _) (Nat.mod_one _)
  obtain ⟨v1, ls, u, pk, k1, k2, k3, -⟩ := N'.rec_ld hl hv
  rw [show (W.st t i).val (env k t) s = _ from e1] at k1; cases k1
  rw [hel] at k2; cases k2
  rw [k3] at h5
  match j, h5 with
  | j + 1, h5 => simp at h5
  | 0, h5 =>
  simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add] at h5
  have hj : m0 < ds.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by simpa using hn)] at h5; simp at h5
  rw [List.getElem?_range hj] at h5
  simp only [Option.map_some, Option.some.injEq, Ev.acc.injEq] at h5
  subst h5
  exact ⟨rnd W t i - 1, x + m0, _, hcon, rfl, by omega, hi, g8, g9, hrn, hpc, h4⟩

/-- **Who uses a task's words**: the scheduler's half that writes it, or a load of it. -/
theorem slot_use (TN : ToldAll W) {e : W.E} {c o : Nat} (hl : W.H.In e (sm k c o)) (h1 : 229376 ≤ o) (h2 : o < 229440) (hi : ¬W.H.IsInit e) (hm : W.H.IsMemOp e) :
    (∃ n x, x < 8 ∧ W.SlotW c n x e) ∨ ∃ n x t i j v, W.TaskLoad c n x e t i j v := by
  by_cases hw : W.H.Writes e
  · exact .inl (slot_of hl hi hw h1 h2)
  right
  rcases shut TN (UseOk.slot taskUse_ok) (by decide) (by decide) hl hi hm h1 h2 with ⟨t, i, hil, hp, hpc, e0, j, y, he0, hroot⟩ | ⟨i0, b, h3, h4⟩
  swap
  · exact (no_feed TN h3 h4 ((in_unit h3).1 hl) h1).elim
  have hr := List.getElem?_eq_getElem hil
  have hrec := rec_of he0 hroot hr hm
  rcases List.mem_append.1 hpc with hpc | hpc
  · exfalso
    have hf : W.pc t i ∈ ringW := List.mem_append_right _ hpc
    have hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
      rcases (W.nx hr).next with h | h
      · exact h
      · rw [((W.nx hr).fails rfl h).1] at hrec
        rcases hrec with ⟨j', n', b, -, h5⟩ | ⟨u, n', b0, b, -, h5, -⟩
        · obtain ⟨-, h6⟩ := one_own h5; cases h6
        · simp at h5
    rcases ringW_rec hr hv hp hf with ⟨p, o', n0, n1, n, h3, h4, h5, h0⟩ | ⟨n, sm, u, w', v, h0⟩ | ⟨n, sm, u, w', v, h0⟩ | ⟨un, h0, h3⟩ <;> rw [h0] at hrec <;>
      rcases hrec with ⟨j', n', b, h6, h7⟩ | ⟨u, n', b0, b, h6, h7, h8, h9⟩
    · obtain ⟨rfl, h8⟩ := one_own h7; cases h8; exact hw (by simp [Exec.Writes, Exec.acc?, h6, Op.writes, Op.mapR])
    · simp at h7
    · obtain ⟨rfl, h8⟩ := one_own h7; cases h8; exact hw (by simp [Exec.Writes, Exec.acc?, h6, Op.writes, Op.mapR])
    · simp at h7
    · obtain ⟨rfl, h8⟩ := one_own h7; cases h8; exact hw (by simp [Exec.Writes, Exec.acc?, h6, Op.writes, Op.mapR])
    · simp at h7
    · obtain ⟨-, h8⟩ := one_own h7; cases h8
    · have h10 : b0 ∈ un := by
        match u, h7 with
        | 0, h7 => exact List.mem_of_getElem? (by simpa using h7)
        | u + 1, h7 => simp at h7
      rw [(h3 b0 h10).1] at h9
      exact hw (by unfold Exec.Writes; rw [h6]; simpa [Exec.acc?, h6] using h9)
  · rcases hrec with ⟨j', n', b, h4, h5⟩ | ⟨u, n', b0, b, h4, h5, -⟩
    · obtain ⟨n, x, v, hL⟩ := load_ev hr hpc h4 h5
      have hc : t.1.val = c := by
        have h6 := (in_own hL.ev).1 hl
        exact (mem_slot4.1 (show sm k c o ∈ slot4 k _ _ _ from h6)).1.symm
      rw [hc] at hL
      exact ⟨n, x, t, i, j', v, hL⟩
    · -- a load starts nothing
      exfalso
      have h6 : special (line (W.pc t i)).2 = false := by
        have key : ∀ p ∈ taskLd, special (line p).2 = false := by decide +kernel
        exact key _ hpc
      obtain ⟨un, h7, h8⟩ := Option.bind_eq_some_iff.1 h5
      have hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
        rcases (W.nx hr).next with h | h
        · exact h
        · rw [((W.nx hr).fails rfl h).1] at h5; simp at h5
      have h9 := unit_writes hr hv h6 (List.mem_of_getElem? h7) (List.mem_of_getElem? h8)
      obtain ⟨_, _, b1, b2, g1, g2, -, g4⟩ := (rec_of he0 hroot hr hm).resolve_left (by rintro ⟨_, _, _, h, -⟩; rw [h4] at h; cases h)
      rw [h4] at g1; cases g1
      obtain ⟨un', h7', h8'⟩ := Option.bind_eq_some_iff.1 g2
      rw [unit_writes hr hv h6 (List.mem_of_getElem? h7') (List.mem_of_getElem? h8')] at g4
      exact hw (by unfold Exec.Writes; rw [h4]; simpa [Exec.acc?, h4] using g4)

theorem TaskLoad.facts {c n x : Nat} {e : W.E} {t : Thread k} {i j : Nat} {v : Val} (L : W.TaskLoad c n x e t i j v) : W.H.Reads e ∧ ¬W.H.Writes e ∧ (∀ l, W.H.In e l ↔ l ∈ slot4 k c (n % 2) x) ∧ W.H.proxy e = .generic ∧ W.H.tcgen05 e = false :=
  ⟨by simp [Exec.Reads, Exec.acc?, L.ev, Op.reads, Op.mapR], by simp [Exec.Writes, Exec.acc?, L.ev, Op.writes, Op.mapR], fun l => by unfold Exec.In; rw [fp_own_lone L.ev slot4_lone]; exact Iff.rfl, proxy_own L.ev (by simp), by simp [Exec.tcgen05, L.ev]⟩

theorem TaskLoad.adr {c n x : Nat} {e : W.E} {t : Thread k} {i j : Nat} {v : Val} (L : W.TaskLoad c n x e t i j v) : W.H.address e = some 0 := by unfold Exec.address; rw [L.ev]; exact slot4_address

/-- **A load comes after what was written of its round, or of one before.** -/
theorem load_after {c n n' x : Nat} {e w : W.E} {t : Thread k} {i j : Nat} {v : Val} (L : W.TaskLoad c n x e t i j v) (h : W.SlotW c n' x w) (hn : n' ≤ n) : W.H.Cause w e := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := L.facts
  obtain ⟨m1, m2, m3, m4, m5⟩ := slot_mem h
  obtain ⟨jq, q, vq, g1, g2, g3, g4⟩ := cons_there L.ev (n := n') (by have := L.round; omega)
  obtain ⟨w', hw', hbase⟩ := slot_heard L.con L.home (g1.trans L.lt) g2 g3 g4 L.low
  obtain rfl := slot_unique hw' h
  exact .inl ((hbase.path (path g4 L.ev (.inl g1) (by simp [Exec.tcgen05, g4]) a5)).one_proxy (fun h1 => a2 (h1 ▸ m2)) (m4.trans a4.symm) (.inl m4) ((slot_adr h).trans L.adr.symm))

/-- **And before what is written of any later round.** -/
theorem load_before {c n n' x x' : Nat} {e w : W.E} {t : Thread k} {i j : Nat} {v : Val} (L : W.TaskLoad c n x e t i j v) (h : W.SlotW c n' x' w) (hn : n + 2 ≤ n') : W.H.Cause e w := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := L.facts
  obtain ⟨m1, m2, m3, m4, m5⟩ := slot_mem h
  obtain ⟨u', iu', i0', y', k1', k2', k3', k4', k5', k6', k7', k8', k9', k10', k11', -⟩ := id h
  have hal := turn (e1 := e) (i0 := i0') (x := e) L.con L.home L.ev a5 (.inl ⟨L.after, L.upto, L.round⟩) k5' k10' k2' k8' k7' hn (.inl a1) fun l hl => by
    obtain ⟨j1, -, rfl⟩ := List.mem_map.1 ((a3 l).1 hl); exact ⟨_, rfl⟩
  have hbc : W.H.BaseCause e w := BaseCause.trans (G := W.H) (a := i0') ⟨e, .refl, hal⟩ (.single (.inr (.inr (.inr (.inr (.inl ⟨by simp [Exec.issueOf, k11'], by simp [Exec.obj, Exec.acc?, k11', Op.obj]⟩))))))
  exact .inl (hbc.one_proxy (fun h1 => a2 (h1 ▸ m2)) (a4.trans m4.symm) (.inl a4) (L.adr.trans (slot_adr h).symm))

/-- **Of two rounds that write one word the earlier writes first.** -/
theorem slot_order {c n n' x x' : Nat} {w w' : W.E} (h : W.SlotW c n x w) (h' : W.SlotW c n' x' w') (hx : x < 8) (hn : n + 2 ≤ n') : W.H.Cause w w' := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := slot_mem h
  obtain ⟨m1', m2', m3', m4', m5'⟩ := slot_mem h'
  obtain ⟨u', iu', i0', y', k1', k2', k3', k4', k5', k6', k7', k8', k9', k10', k11', -⟩ := id h'
  -- a lane of the block that freed the slot in between
  have hc : c < 148 := by have := W.set.cta u'; unfold ld at k3' k5'; omega
  obtain ⟨t, t1, t2, -⟩ := W.thread c 4 0 hc (by decide) (by decide)
  have hcon : Con t := ⟨by omega, by omega⟩
  obtain ⟨jq, q2, v2, g1, g2, g3, g4⟩ := sc_there k10' (n := n + 2) (by
    rcases Nat.lt_or_ge (n + 2) n' with h | h
    · exact .inl (by omega)
    · exact .inr ⟨by omega, behind_fill (.inr k8')⟩)
  have hw : (taskP W).wait ⟨false, ld c, n % 2⟩ (n / 2 + 1) q2 := wait_free.2 ⟨by omega, u', jq, n + 2, v2, by omega, k5', by omega, .inl ⟨g2, g3⟩, by omega, by
    rw [g4, k5', show (n + 2) % 2 = n % 2 by omega, show (n + 2) / 2 = n / 2 + 1 by omega]⟩
  obtain ⟨ia, a, v, e1, e2, e3, e4, -, -⟩ := heard_free hw (Nat.lt_succ_self _) hcon (by rw [t1])
  obtain ⟨n1, _, q1, q2', -⟩ := cons_arr e1 e2 (past_of e4) (List.getElem?_eq_getElem e1) (valid_of_ev e4 (by simp) (List.getElem?_eq_getElem e1))
  obtain ⟨jr, r, vr, p1, p2, p3, p4⟩ := cons_there e4 (n := n) (by omega)
  obtain ⟨w2, hw2, hbase⟩ := slot_heard hcon t1 (p1.trans e1) p2 p3 p4 hx
  obtain rfl := slot_unique hw2 h
  have hal := turn (e1 := r) (i0 := i0') (x := w2) hcon t1 p4 (by simp [Exec.tcgen05, p4]) (.inr ⟨p2, p3⟩) k5' k10' k2' k8' k7' hn m1 fun l hl => by
    obtain ⟨j1, -, rfl⟩ := List.mem_map.1 ((m3 l).1 hl); exact ⟨_, rfl⟩
  have hbc : W.H.BaseCause w2 w' := (hbase.trans hal).trans (.single (.inr (.inr (.inr (.inr (.inl ⟨by simp [Exec.issueOf, k11'], by simp [Exec.obj, Exec.acc?, k11', Op.obj]⟩))))))
  refine .inl (hbc.one_proxy (fun h1 => ?_) (m4.trans m4'.symm) (.inl m4) ((slot_adr h).trans (slot_adr h').symm))
  subst h1
  obtain ⟨u, iu, i0, y, -, -, r3, -, r5, r6, r7, -, -, r10, r11, -⟩ := id h
  rw [k11'] at r11
  injection r11 with r11
  subst r11
  rw [k10'] at r10
  injection r10 with r10 r12
  obtain rfl := k.th_inj r10
  obtain rfl := (Prod.mk.inj r12).2
  omega

/-- **The tasks' words are safe.** -/
theorem safe_slots (U : W.X.Each Uses) (S : Sums W) (O : Opened W) (TN : ToldAll W) (ok : ¬W.H.Failed) (hx : k.prog.Executes W.X.all W.H) : SafeSm W 229376 229440 := by
  intro c o h1 h2
  obtain ⟨hs1, hs2⟩ := home_sm W c o
  have spot : ∀ {n x : Nat}, sm k c o ∈ slot4 k c (n % 2) x → x < 8 → x = (o - 229376) % 32 / 4 ∧ n % 2 = (o - 229376) / 32 := fun {n x} h hx => by
    have := mem_slot4.1 h; omega
  refine Protected.of_shared (T := fun e => (∃ n x, x < 8 ∧ W.SlotW c n x e) ∨ ∃ n x t i j v, W.TaskLoad c n x e t i j v) W.ha (fun hi hm hl => slot_use TN hl h1 h2 hi hm) ?_ ?_ ?_ ?_ ?_ ?_
  · intro w e _ _ hv hvl
    exact init_sm hv hvl
  · rintro e (⟨n, x, -, h⟩ | ⟨n, x, t, i, j, v, h⟩)
    · obtain ⟨_, _, i0, y, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h
      refine ⟨by simp [Exec.obj, Exec.acc?, h, Op.obj], by simp [Exec.strong, Exec.scope?, Exec.acc?, h, Op.scope?], fun op hop _ => ?_⟩
      simp only [Exec.acc?, h, Option.mem_def, Option.some.injEq] at hop
      subst hop; rfl
    · have h := h.ev
      refine ⟨by simp [Exec.obj, Exec.acc?, h, Op.obj, Op.mapR], by simp [Exec.strong, Exec.scope?, Exec.acc?, h, Op.scope?, Op.mapR], fun op hop hn => ?_⟩
      obtain ⟨m, hm⟩ := hn (by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR])
      have hv : v = .num m := by simpa [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR] using hm
      subst hv
      simp only [Exec.acc?, h, Option.mem_def, Option.some.injEq] at hop
      subst hop; rfl
  · rintro hd e (⟨n, x, hx8, h⟩ | ⟨n, x, t, i, j, v, h⟩) -
    · rw [hs1]
      obtain ⟨u, iu, i0, y, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, -⟩ := id h
      have hc : c < 148 := by have := W.set.cta u; unfold ld at k3 k5; omega
      obtain ⟨v, jq, q, z, g1, g2, g3, g4, g5, g6, g7⟩ := waited_for U S O ok hx hd k2 k1 k3 k4 k5 k6 k7
      obtain ⟨w', hw', hb⟩ := slot_heard g1 g2 g3 g4 g5 g7 hx8
      obtain rfl := slot_unique hw' h
      refine lives U O hx ok hd hc k10 ?_ (by rw [k5]; unfold ld; omega) (.inr (by simp [Exec.issueOf, k11])) g7 g6 (by simp [Exec.tcgen05, g7]) (.inr hb)
      exact (by decide : ∀ p ∈ fillsS, 120 ≤ p ∧ p < 6503) _ (fillS_mem.1 k8)
    · rw [hs1]
      have hC : W.pc t i ∈ conLs := List.mem_append_left _ (List.mem_append_left _ h.line)
      exact lives U O hx ok hd (by rw [← h.home]; exact W.set.cta t) h.ev ⟨(con_text.1 _ hC).1, (con_text.1 _ hC).2.1⟩ (by rw [h.home]) (.inl rfl) h.ev (fore_con h.con h.lt (past_of h.ev) hC) h.facts.2.2.2.2 (.inl rfl)
  · rintro e (⟨n, x, -, h⟩ | ⟨n, x, t, i, j, v, h⟩) hw
    · obtain ⟨_, _, i0, y, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h
      exact ⟨y, by simp [Exec.wv, Exec.acc?, h]⟩
    · exact (h.facts.2.1 hw).elim
  · rintro e e' (⟨n, x, hx8, h⟩ | ⟨n, x, t, i, j, v, h⟩) h' hl hl' hw hne -
    swap
    · exact (h.facts.2.1 hw).elim
    obtain ⟨a1, a2⟩ := spot (((slot_mem h).2.2.1 _).1 hl) hx8
    rcases h' with ⟨n', x', hx8', h'⟩ | ⟨n', x', t, i, j, v, h'⟩
    · obtain ⟨b1, b2⟩ := spot (((slot_mem h').2.2.1 _).1 hl') hx8'
      obtain rfl : x = x' := a1.trans b1.symm
      rcases Nat.lt_trichotomy n n' with h3 | h3 | h3
      · exact .inl (slot_order h h' hx8 (by omega))
      · subst h3; exact (hne (slot_unique h h')).elim
      · exact .inr (slot_order h' h hx8 (by omega))
    · obtain ⟨b1, b2⟩ := spot ((h'.facts.2.2.1 _).1 hl') h'.low
      obtain rfl : x = x' := a1.trans b1.symm
      rcases Nat.lt_or_ge n' n with h3 | h3
      · exact .inr (load_before h' h (by omega))
      · exact .inl (load_after h' h h3)
  · rintro e (⟨n, x, hx8, h⟩ | ⟨n, x, t, i, j, v, h⟩) hl hr
    · obtain ⟨_, _, i0, y, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h
      simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr
    · obtain ⟨jq, q, vq, g1, g2, g3, g4⟩ := cons_there h.ev (n := n) (by have := h.round; omega)
      obtain ⟨w, hw, -⟩ := slot_heard h.con h.home (g1.trans h.lt) g2 g3 g4 h.low
      obtain ⟨m1, m2, m3, -, -⟩ := slot_mem hw
      exact ⟨w, .inl ⟨n, x, h.low, hw⟩, m2, (m3 _).2 ((h.facts.2.2.1 _).1 hl), fun h1 => h.facts.2.1 (h1 ▸ m2), load_after h hw le_rfl⟩
end World
end Lachesis.MegaMoeEightGpus

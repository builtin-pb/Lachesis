import Kernels.MegaMoeEightGpus.StageI
import Kernels.MegaMoeEightGpus.Reads
import Kernels.MegaMoeEightGpus.Turn
import Proofs.Kit.Launches

/-! # The words of the stages: who reads them, and that they are set up before -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
namespace World

/-- **An event that reads a barrier's word**: an access of a thread's own, or an update that a thread's record issued. In both cases thread `t`, at line 279 or later at its record `i`, comes before it: all that the thread did before, but for its work on Tensor Memory, is a base path to the access, or to the issue. -/
structure ReadBy (W : World k C) (b : W.E) (c : Nat) (t : Thread k) (i : Nat) : Prop where
  obj : W.H.obj b = true
  late : 279 ≤ W.pc t i ∧ W.pc t i < 6503
  pair : ld t.1 = ld c
  at_ : ∃ (e1 : W.E) (j : Nat) (y : Ev Loc), W.H.ev e1 = .own t (t, i) j y ∧
    ((b = e1 ∧ W.H.address b = some 0 ∧ ∃ fp, (∃ s u v, y = .acc ⟨fp, .read s u v⟩) ∨ ∃ s a x u v, y = .acc ⟨fp, .rmw s (.mb a x) u v⟩) ∨
      ∃ e0, W.H.issueOf b = some e0 ∧ ∀ {b' : W.E} {ib jb : Nat} {yb : Ev Loc}, W.H.ev b' = .own t (t, ib) jb yb → ib < i → W.H.tcgen05 b' = false → W.H.BasePath b' e0)

theorem _root_.Lachesis.MegaMoeEightGpus.waitLines_late : ((List.range len).all fun p => match (line p).2 with | .waitLoop .. => Nat.ble 279 p && Nat.blt p 6503 | _ => true) = true := by decide +kernel
/-- What names bytes of shared memory only names them at address 0. -/
theorem address_lone {b : W.E} {u : k.Th} {r : k.Th × Nat} {j : Nat} {y : Ev Loc} (h : W.H.ev b = .own u r j y) (h0 : y.fp ≠ []) (hl : ∀ x ∈ y.fp, ∃ c o, x = sm k c o) : W.H.address b = some 0 := by
  unfold Exec.address; rw [h]
  change k.S.host.address y.fp = some 0
  generalize y.fp = l at h0 hl
  cases l with
  | nil => exact absurd rfl h0
  | cons x l =>
    obtain ⟨c, o, rfl⟩ := hl _ (.head _)
    rw [sm_def]; exact Launches.address_own (by intro _ _ h; cases h) _

theorem address_word {b : W.E} {u : k.Th} {r : k.Th × Nat} {j c o : Nat} {op : Op Empty .thread} (h : W.H.ev b = .own u r j (.acc ⟨mb k c o, op⟩)) : W.H.address b = some 0 :=
  address_lone h (by change mb k c o ≠ []; unfold mb; simp) fun x hx => by obtain ⟨j1, -, rfl⟩ := List.mem_map.1 (show x ∈ mb k c o from hx); exact ⟨_, _, rfl⟩

/-- A read of a control word that does not write, as a barrier's. -/
theorem read_only {b : W.E} {c o : Nat} (hl : W.H.In b (sm k c o)) (ho : 229376 ≤ o ∧ o < 229760) (hi : ¬W.H.IsInit b) (hr : W.H.Reads b) (hob : W.H.obj b ∨ W.H.blocks b) (hw : ¬W.H.Writes b) : ∃ t i, ReadBy W b c t i := by
  cases hev : W.H.ev b with
  | init l v => exact absurd ⟨_, _, hev⟩ hi
  | unit i0 x =>
    exfalso
    obtain ⟨fp, op⟩ := x
    cases op with
    | read s u v => cases u; simp [Exec.obj, Exec.blocks, Exec.acc?, hev, Op.obj, Op.blocks] at hob
    | _ => simp [Exec.Writes, Exec.Reads, Exec.acc?, hev, Op.writes, Op.reads] at hw hr
  | own t0 r0 j y =>
    obtain ⟨t, rfl⟩ : ∃ t : Thread k, t0 = k.th t := by
      rcases mine (by rw [sm_def] at hl; exact hl) with ⟨_, h⟩ | ⟨t, -, ⟨_, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩⟩ <;> rw [hev] at h <;> cases h
      exact ⟨t, rfl⟩
    obtain ⟨i, n, rc, rfl, hrc, hy⟩ := own_pos hev
    cases y with
    | acc x =>
      have hil : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 hrc).1
      have N := W.nx hrc
      have hv := valid_of_ev hev (by simp) hrc
      have hxl : sm k c o ∈ x.fp := (in_own hev).1 hl
      have hxw : x.op.writes = false := by
        unfold Exec.Writes at hw; rw [hev] at hw; simpa [Exec.acc?, hev] using hw
      obtain ⟨st, hs1, hs2⟩ := Option.bind_eq_some_iff.1 hy
      have hs1 := List.mem_of_getElem? hs1
      have hs2 := List.mem_of_getElem? hs2
      obtain ⟨g, i1, hln⟩ : ∃ g i1, line (W.pc t i) = (g, i1) := ⟨_, _, rfl⟩
      have hg : g = none := bare N hv hln hs1
      subst hg
      rcases own_reads W.set N hv hln hs1 hs2 hxw hxl with ⟨o0, sc, d0, a, ph, q, body, p0, pos, hint, rfl⟩ | ⟨sem, w0, ds, n0, a, rfl⟩ | ⟨a, n0, v, j0, rfl, h1, h2, h3⟩
      · have hlate := List.all_eq_true.1 waitLines_late _ (List.mem_range.2 N.lt)
        rw [show line (W.st t i).pc = _ from hln, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, decide_eq_true_eq] at hlate
        obtain ⟨v, l, vq, u0, u1, h1, h2, -, rfl⟩ := N.rec_wait hln hv
        have hx : ∃ s u v, x = ⟨l, .read s u v⟩ ∧ (∃ c, (u = .test (.parity c) ∨ u = .wait (.parity c))) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs1
          rcases hs1 with rfl | rfl <;> (injection List.mem_singleton.1 hs2 with h; subst h)
          · exact ⟨_, _, _, rfl, _, .inl rfl⟩
          · exact ⟨_, _, _, rfl, _, .inr rfl⟩
        obtain ⟨s, u, v', rfl, c', hu⟩ := hx
        obtain ⟨j1, -, h4⟩ := mem_bytes h2 hxl
        obtain ⟨o', -, -, h5⟩ := W.set.own_inv t h4
        obtain ⟨h6, -⟩ := sm_inj h5
        refine ⟨t, i, ?_, hlate, by rw [h6], b, j, _, hev, .inl ⟨rfl, address_lone hev (List.ne_nil_of_mem hxl) (fun x hx => by obtain ⟨j1, -, h⟩ := mem_bytes h2 hx; obtain ⟨o', -, -, h⟩ := W.set.own_inv t h; exact ⟨_, _, h⟩), _, .inl ⟨_, _, _, rfl⟩⟩⟩
        rcases hu with rfl | rfl <;> simp [Exec.obj, Exec.acc?, hev, Op.obj, Cond.obj]
      · exfalso
        obtain ⟨v, ls, u, pk, -, -, rfl, -⟩ := N.rec_ld hln hv
        rw [List.mem_singleton.1 hs1] at hs2
        obtain ⟨_, -, h6⟩ := List.mem_map.1 hs2
        injection h6 with h6; subst h6
        simp [Exec.obj, Exec.blocks, Exec.acc?, hev, Op.obj, Op.blocks] at hob
      · exfalso
        have h4 := List.all_eq_true.1 spins_global _ (List.mem_range.2 N.lt)
        rw [show line (W.st t i).pc = _ from hln] at h4
        simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h4
        have h5 := val hil (past_of hev) rfl ⟨h4.1.2, h4.2⟩ _ _ h4.1.1 (fun _ => rfl)
        rw [h5] at h1; cases h1
        obtain ⟨o', -, h6, h7⟩ := W.set.own_inv t h3
        obtain ⟨-, rfl⟩ := sm_inj h7
        rw [adr_def] at h6; unfold sa at h6; have := rk_lt t; unfold rk at h6; omega
    | _ => simp [Exec.Reads, Exec.acc?, hev] at hr

/-- A record with an update is a step's. -/
theorem hit_valid {t : Thread k} {i c o : Nat} {u : Upd} {a i0 : W.E} (h : Hit W t i c o u a i0) {rc : Rec} (hr : (W.runs t)[i]? = some rc) : Valid (env k t) (W.st t i) rc (W.st t (i + 1)) := by
  rcases h.upd with ⟨-, sm, w', v, h6, -⟩ | ⟨v, h6⟩
  · exact valid_of_ev h6 (by simp) hr
  · obtain ⟨t', n, u', j', rc', b0, x', g1, g2, g3, -⟩ := unit_pos h6 (.inr ⟨_, _, _, _, h.root.choose_spec.choose_spec⟩)
    obtain ⟨j, y, hroot⟩ := h.root
    rw [hroot] at g3; cases g3
    obtain rfl := Option.some.inj (hr.symm.trans g1)
    have N := W.nx hr
    rcases N.next with hv | hf
    · exact hv
    · exfalso; rw [(N.fails rfl hf).1] at g2; simp at g2

/-- What issued the update. -/
theorem hit_issue {t : Thread k} {i c o : Nat} {u : Upd} {a i0 e0 : W.E} (h : Hit W t i c o u a i0) (he : W.H.issueOf a = some e0) {rc : Rec} (hr : (W.runs t)[i]? = some rc) : e0 = i0 ∧ rc.unit ≠ [] ∧ (∃ v, W.H.ev a = .unit i0 (.signal (mb k c o) u v)) ∧ ∃ (n : Nat) (y : Ev Loc), W.H.ev i0 = .own t (t, i) 0 y ∧ (rc.own[0]?).bind (·[n]?) = some y := by
  rcases h.upd with ⟨rfl, sm, w', v, h6, -⟩ | ⟨v, h6⟩
  · simp [Exec.issueOf, h6] at he
  · obtain ⟨t', n, u', j', rc', b0, x', g1, g2, g3, g4, -⟩ := unit_pos h6 (.inr ⟨_, _, _, _, h.root.choose_spec.choose_spec⟩)
    obtain ⟨j, y, hroot⟩ := h.root
    have g5 := g3
    rw [hroot] at g5; cases g5
    obtain rfl := Option.some.inj (hr.symm.trans g1)
    have h7 : W.H.issueOf a = some i0 := by simp [Exec.issueOf, h6]
    exact ⟨Option.some.inj (he.symm.trans h7), by rintro h; rw [h] at g2; simp at g2, ⟨v, h6⟩, u', _, g3, g4⟩

/-- An update that a record made or issued, where the record is ordinary. -/
theorem hit_read {t : Thread k} {i c o c' : Nat} {x : Nat} {z : Int} {b i0 : W.E} (h : Hit W t i c o (.mb x z) b i0) (h242 : 279 ≤ W.pc t i ∧ W.pc t i < 6503) (hld : ld t.1 = ld c')
    (hiss : ∀ e0, W.H.issueOf b = some e0 → W.H.tcgen05 e0 = false) : ReadBy W b c' t i := by
  obtain ⟨j, y, hroot⟩ := h.root
  rcases h.upd with ⟨rfl, sm, w', v, h6, -⟩ | ⟨v, h6⟩
  · exact ⟨by simp [Exec.obj, Exec.acc?, h6, Op.obj, Upd.obj], h242, hld, _, _, _, h6, .inl ⟨rfl, address_word h6, _, .inr ⟨_, _, _, _, _, rfl⟩⟩⟩
  · have hi : W.H.issueOf b = some i0 := by simp [Exec.issueOf, h6]
    exact ⟨by simp [Exec.obj, Exec.acc?, h6, Access.signal, Op.obj, Upd.obj], h242, hld, i0, j, y, hroot, .inr ⟨i0, hi, fun h1 h2 h3 => path h1 hroot (.inl h2) h3 (hiss _ hi)⟩⟩

/-- **A signal of the matrix unit** comes after the fence behind its wait for the stage, which hands on to its work what came before. -/
theorem commit_read {t : Thread k} {i c o c' g : Nat} {x : Nat} {z : Int} {b i0 : W.E} (hw : wp t = 6 ∧ rk t = 0) (hg : stp W t i = g + 1) (h : Hit W t i c o (.mb x z) b i0) (hb : ∃ v, W.H.ev b = .unit i0 (.signal (mb k c o) (.mb x z) v)) (hc : ∃ j, W.H.ev i0 = .own t (t, i) j (.issue .commit)) (hld : ld t.1 = ld c') :
    ∃ i1, ReadBy W b c' t i1 := by
  obtain ⟨j, hroot⟩ := hc
  obtain ⟨v, h6⟩ := hb
  have T := W.way t
  have hil : i < (W.runs t).length := by obtain ⟨i', n, rc, h1, h2, -⟩ := own_pos hroot; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1
  obtain ⟨m, h1, h2, -⟩ := cntL_last (L := stLs (wp t) (rk t)) (st := W.st t) hg
  rw [hw.1, hw.2] at h2
  have hm : m < (W.runs t).length := by omega
  have h3 : (W.pc t m = 2181 ∨ W.pc t m = 2280) := by
    have h2 : W.pc t m ∈ [2181, 2280] := h2
    simpa using h2
  have h4 : W.pc t (m + 1) = W.pc t m + 1 := by
    rcases T.goes hm with h | ⟨h, -⟩
    · exact absurd h (Nat.ne_of_lt (T.pc_in (i := m + 1) (by
        rcases Nat.lt_or_ge (m + 1) (W.runs t).length with h' | h'
        · exact h'
        · omega)))
    · rcases h3 with h3 | h3 <;> rw [show (W.st t m).pc = _ from h3] at h <;> rw [h3]
      · exact List.mem_singleton.1 (show W.pc t (m + 1) ∈ [2182] from h)
      · exact List.mem_singleton.1 (show W.pc t (m + 1) ∈ [2281] from h)
  have hne : m + 1 ≠ i := by
    rintro rfl
    obtain ⟨i', n, rc, k1, k2, k3⟩ := own_pos hroot
    cases k1
    have N := W.nx k2
    have hv := valid_of_ev hroot (by simp) k2
    have hl : line (W.st t (m + 1)).pc = (none, .fence .tcAfter) := by
      rcases h3 with h3 | h3 <;> rw [show (W.st t (m + 1)).pc = _ from h4, h3] <;> rfl
    obtain ⟨told, pick, k4⟩ := N.step_of hl hv
    obtain ⟨k5, -⟩ := Prod.mk.inj (Option.some.inj k4)
    subst k5
    match j, n, k3 with
    | 0, 0, k3 => cases k3
    | 0, n + 1, k3 => simp at k3
    | j + 1, _, k3 => simp at k3
  have hlt : m + 1 < i := by omega
  obtain ⟨f, hf⟩ := fence_there hroot hlt (f := .tcAfter) (by rcases h3 with h3 | h3 <;> rw [h4, h3] <;> rfl)
  refine ⟨m + 1, by simp [Exec.obj, Exec.acc?, h6, Access.signal, Op.obj, Upd.obj], by rw [h4]; omega, hld, f, 0, _, hf, .inr ⟨i0, by simp [Exec.issueOf, h6], fun h7 h8 h9 => ?_⟩⟩
  have c1 : W.H.CausalPo _ f := ⟨po h7 hf (.inl h8), by simp [Exec.allocator, h9], .inr (.inr (.inl (by simp [Exec.tcAfterFence, hf])))⟩
  have c2 : W.H.CausalPo f i0 := ⟨po hf hroot (.inl hlt), by simp [Exec.allocator, Exec.acc?, hf], .inl (by simp [Exec.tcgen05, hf, hroot, AsyncOp.tcgen05, AsyncOp.committed])⟩
  exact c1.base.trans c2.base

/-- **Whoever reads a stage's word as a barrier's comes after the opening.** -/
theorem stage_reader (TN : Sums W) {b : W.E} {w : SW} {o : Nat} (hs : w.s < 6) (hl : W.H.In b (sm k w.c o)) (ho : w.off ≤ o ∧ o < w.off + 8) (hi : ¬W.H.IsInit b) (hr : W.H.Reads b) (hob : W.H.obj b ∨ W.H.blocks b) : ∃ t i, ReadBy W b w.c t i := by
  have hoff : 229472 ≤ w.off ∧ w.off + 8 ≤ 229568 := by unfold SW.off; split <;> omega
  by_cases hw : W.H.Writes b
  swap
  · exact read_only hl (by omega) hi hr hob hw
  rcases stage_hit TN hs hl ho hi hw with ⟨p, n0, n1, u, iz, n, -, -, -, -, -, h⟩ | ⟨m, p, h⟩
  · simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    obtain ⟨-, t, i, j, i0, hp, hil, hx, hg, ⟨hc, -⟩, hh⟩ := arr_full.1 h
    have hld : ld t.1 = ld c := by split at hc <;> [(obtain ⟨-, rfl⟩ := hc; unfold ld; omega); rw [hc]]
    have h242 : 279 ≤ W.pc t i ∧ W.pc t i < 6503 := (by decide : ∀ y ∈ fullL, 279 ≤ y.1 ∧ y.1 < 6503) _ hx
    obtain ⟨x, z, hu⟩ : ∃ x z, updOf W c (6 * m + s) j = .mb x z := by unfold updOf; split <;> exact ⟨_, _, rfl⟩
    rw [hu] at hh
    have hr' := List.getElem?_eq_getElem hil
    refine ⟨t, i, hit_read hh h242 hld fun e0 he => ?_⟩
    obtain ⟨rfl, h1, -, n, y, h2, h3⟩ := hit_issue hh he hr'
    rcases full_rec TN hx hil hp rfl hg hr' (hit_valid hh hr') with ⟨sem, u, -, hrc⟩ | ⟨-, a1, a2, rest, u, hrc, -⟩
    · rw [hrc] at h1; exact absurd rfl h1
    · rw [hrc] at h3
      match n, h3 with
      | 0, h3 => cases h3; simp [Exec.tcgen05, h2, AsyncOp.tcgen05, AsyncOp.committed]
      | n + 1, h3 => simp at h3
  | false =>
    obtain ⟨-, t, i, j, i0, hp, hil, hx, hg, ⟨hc, -⟩, hh⟩ := arr_empty.1 h
    have hld : ld t.1 = ld c := by split at hc <;> [exact hc.2; rw [hc.2]]
    have h242 : 279 ≤ W.pc t i ∧ W.pc t i < 6503 := (by decide : ∀ y ∈ emptyL, 279 ≤ y.1 ∧ y.1 < 6503) _ hx
    have hr' := List.getElem?_eq_getElem hil
    obtain ⟨h24, hpl, hw6, hrk, hkind⟩ := empty_role hx hil hp rfl
    rcases hkind with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · obtain ⟨-, a0, h3, h4⟩ := place_at hpl hil hp rfl
      simp only [Bool.false_eq_true, ite_false] at h4
      obtain ⟨u0, u1, hrc⟩ := signals (p := W.pc t i) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) hil hp rfl hr' (hit_valid hh hr') h3 h4 (by unfold smBytes; omega) (by omega)
      rcases hh.upd with ⟨rfl, sm, w', v, h6, -⟩ | ⟨v, h6⟩
      · exfalso
        obtain ⟨i', n, rc, k1, k2, k3⟩ := own_pos h6
        cases k1
        obtain rfl := Option.some.inj (hr'.symm.trans k2)
        rw [hrc] at k3
        match n, k3 with
        | 0, k3 => cases k3
        | 1, k3 => cases k3
        | n + 2, k3 => simp at k3
      · obtain ⟨-, -, -, n, y, h7, h8⟩ := hit_issue hh (e0 := i0) (by simp [Exec.issueOf, h6]) hr'
        rw [hrc] at h8
        have hy : y = .issue .commit := by
          match n, h8 with
          | 0, h8 => cases h8; rfl
          | 1, h8 => cases h8; rfl
          | n + 2, h8 => simp at h8
        subst hy
        obtain ⟨i1, h9⟩ := commit_read ⟨hw6, hrk⟩ hg hh ⟨v, h6⟩ ⟨0, h7⟩ hld
        exact ⟨t, i1, h9⟩
    · refine ⟨t, i, hit_read hh h242 hld fun e0 he => ?_⟩
      obtain ⟨rfl, h1, -⟩ := hit_issue hh he hr'
      obtain ⟨sem, sp, y', a', tx, vt, u, h5, h6, h7, h8⟩ := stage_arr (List.mem_cons_of_mem _ hk) hil hp rfl hr' (hit_valid hh hr')
      rw [h8] at h1; exact absurd rfl h1

/-- What sets a word up: a line of `inits`. -/
def Sets (W : World k C) (c off : Nat) (a : W.E) : Prop := ∃ (p n0 n1 : Nat) (u : Thread k) (iz : Nat) (n : MbCount), (p, off, n0, n1) ∈ inits ∧ u.1.val = c ∧ W.pc u iz = p ∧ iz < (W.runs u).length ∧ W.Past u iz ∧ W.H.ev a = .own u (u, iz) 0 (.acc ⟨mb k c off, .fresh n⟩)

/-- **A word's start**, where anybody is at it: given who writes it, and that whoever reads it comes after the opening. -/
theorem plan_word {P : Plan SW W.E} {w : SW} {p off n0 n1 : Nat} (hx : (p, off, n0, n1) ∈ inits) {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (h : 279 ≤ W.pc t i ∧ W.pc t i < 6503) (hc : ld w.c = ld t.1)
    (hit : ∀ {a : W.E} {o : Nat}, W.H.In a (sm k w.c o) → off ≤ o ∧ o < off + 8 → ¬W.H.IsInit a → W.H.Writes a → Sets W w.c off a ∨ ∃ m p, P.arr w m p a)
    (read : ∀ {b : W.E} {o : Nat}, W.H.In b (sm k w.c o) → off ≤ o ∧ o < off + 8 → ¬W.H.IsInit b → W.H.Reads b → (W.H.obj b ∨ W.H.blocks b) → ∃ t i, ReadBy W b w.c t i)
    (first : Val.mbar (MbState.fresh (if w.c % 2 = 0 then n0 else n1)) = (P.mode w 0).state 0 ∅) (S : ∀ {a : W.E}, P.Arr w a → W.H.obj a = true ∧ W.H.fp a = mb k w.c off) (Q : ∀ {q : W.E}, P.Wait w q → W.H.fp q = mb k w.c off) :
    ∃ z, P.Word W.H w z := by
  obtain ⟨u, iz, z, n, hu, -, hpz, hiz, hpaz, hz, hn, -⟩ := inited he h hc hx
  have in_z : ∀ {l}, W.H.In z l ↔ l ∈ mb k w.c off := fun {l} => by unfold Exec.In; rw [fp_own_lone hz mb_lone]; exact Iff.rfl
  have wz : W.H.Writes z := by simp [Exec.Writes, Exec.acc?, hz, Op.writes]
  have rz0 : ¬W.H.Reads z := by simp [Exec.Reads, Exec.acc?, hz, Op.reads]
  have h0 : sm k w.c off ∈ mb k w.c off := mem_mb.2 ⟨rfl, le_rfl, by omega⟩
  have one : ∀ {u' : Thread k} {iz' : Nat} {z' : W.E} {n' : MbCount}, u'.1.val = w.c → W.pc u' iz' = p → iz' < (W.runs u').length → W.Past u' iz' → W.H.ev z' = .own u' (u', iz') 0 (.acc ⟨mb k w.c off, .fresh n'⟩) → z' = z := fun {u' iz' z' n'} h1 h2 h3 h4 h5 => by
    obtain ⟨rfl, rfl⟩ := init_once hx (Fin.ext (hu.trans h1.symm)) hiz hpaz hpz h3 h4 h2
    obtain ⟨-, n1, -, h6⟩ := init_at hx hiz hpaz hpz
    exact own_one (List.getElem?_eq_getElem hiz) (by rw [h6]; rfl) h5 hz
  have fp_of {a : W.E} (h : W.H.fp a = mb k w.c off) : W.H.SameFp a z := fun l => by rw [in_z, Exec.In, h]
  have hread : ∀ b, W.H.Reads b → (W.H.obj b ∨ W.H.blocks b) → W.H.SameFp b z → ¬W.H.IsInit b → ∃ t i, ReadBy W b w.c t i := fun b hr ho hf hi =>
    read ((hf _).2 (in_z.2 h0)) ⟨le_rfl, by omega⟩ hi hr ho
  refine ⟨z, ⟨⟨_, in_z.2 h0⟩, wz, rz0, ?_, ?_, ?_, fun a h => fp_of (S h).2, fun q h => fp_of (Q h), ?_⟩⟩
  · have h1 : W.H.wv z = Val.mbar (MbState.fresh n.1) := by simp [Exec.wv, hz, Exec.acc?]
    rw [h1, hn]; exact first
  · intro a ha ⟨l, h1, h2⟩ _
    by_cases hi : W.H.IsInit a
    · exact .inl ⟨hi, by rintro ⟨_, _, h⟩; rw [hz] at h; cases h⟩
    right
    obtain ⟨j0, h3, rfl⟩ := List.mem_map.1 (in_z.1 h2)
    rw [List.mem_range] at h3
    rcases hit (o := off + j0) h1 ⟨by omega, by omega⟩ hi ha with ⟨p', n0, n1, u', iz', n', g1, g2, g3, g4, g5, g6⟩ | ⟨m, q, h⟩
    · left
      have : p' = p := by
        have key : ∀ x ∈ inits, ∀ x' ∈ inits, x.2.1 = x'.2.1 → x.1 = x'.1 := by decide +kernel
        exact key _ g1 _ hx rfl
      subst this
      exact one g2 g3 g4 g5 g6
    · exact .inr ⟨m, q, h⟩
  · intro b hr ho hf hi
    right
    obtain ⟨t', i', R⟩ := hread b hr ho hf hi
    obtain ⟨e1, j', y', he1, hb⟩ := R.at_
    obtain ⟨u', iz', z', n', h1, -, h2, h3, h4, h5, -, b', ib, v', h6, -, h7, h8⟩ := inited he1 R.late (c := w.c) R.pair.symm hx
    obtain rfl := one h1 h2 h3 h4 h5
    have tcb : W.H.tcgen05 b' = false := by simp [Exec.tcgen05, h7]
    rcases hb with ⟨rfl, had, fp, hy⟩ | ⟨e0, hiss, hpath⟩
    · have tce : W.H.tcgen05 b = false := by
        rcases hy with ⟨s, u, v, rfl⟩ | ⟨s, a, x, u, v, rfl⟩ <;> simp [Exec.tcgen05, he1]
      refine W.ha.base_cause (h8.trans (path h7 he1 (.inl h6) tcb tce)) (proxy_own h5 nofun) (proxy_own he1 fun _ v h => ?_) (by rw [had]; exact address_word h5)
      rcases hy with ⟨s, u, v, rfl⟩ | ⟨s, a, x, u, v, rfl⟩ <;> cases h
    · exact .inr (.inr (.inr ⟨⟨_, _, _, _, _, h5⟩, R.obj, e0, hiss, BasePath.reach (h8.trans (hpath h7 h6 tcb))⟩))
  · rintro a h b hr ho hf hi
    obtain ⟨t', i', R⟩ := hread b hr ho hf hi
    exact .inr ⟨(S h).1, R.obj, fun l => ((fp_of (S h).2) l).trans (hf l).symm⟩
/-- **A stage's word's start**, where anybody is at it. -/
theorem start_word {w : SW} (hs : w.s < 6) {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (h : 279 ≤ W.pc t i ∧ W.pc t i < 6503) (hc : ld w.c = ld t.1) (TN : Sums W) (S : ∀ {a : W.E}, (stageP W).Arr w a → W.H.obj a = true ∧ W.H.fp a = mb k w.c w.off) (Q : ∀ {q : W.E}, (stageP W).Wait w q → W.H.fp q = mb k w.c w.off) :
    ∃ z, (stageP W).Word W.H w z := by
  obtain ⟨p, hx⟩ : ∃ p, (p, w.off, (if w.fill then 3 else 1), 2) ∈ inits := by
    obtain ⟨f, c, s⟩ := w
    simp only at hs
    have key : ∀ f, ∀ s < 6, ∃ y ∈ inits, y.2 = (SW.off ⟨f, 0, s⟩, (if f then 3 else 1), 2) := by decide
    obtain ⟨⟨p, r⟩, h1, h2⟩ := key f s hs
    exact ⟨p, by simp only at h2; subst h2; exact h1⟩
  refine plan_word hx he h hc (fun h1 h2 h3 h4 => stage_hit TN hs h1 h2 h3 h4) (fun h1 h2 h3 h4 h5 => stage_reader TN hs h1 h2 h3 h4 h5) ?_ S Q
  simp only [stageP]
  split <;> split <;> simp [Mode.state, Mode.came, Mode.debt, Mode.brought, Mode.told, MbState.fresh]
end World
end Lachesis.MegaMoeEightGpus

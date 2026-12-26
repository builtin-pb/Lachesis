import Kernels.MegaMoe.CellsE
import Proofs.Kit.Warp.Protect

/-! # The allocators' values, and that they are safe -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i i' j j' c c' : Nat} {e e' f g : W.E}

namespace World
/-- What the grant leaves in each of a pair's allocators, and what a block's free makes of its own. -/
def full16 : TmemState := ⟨TmemState.init.sizes.set 0 16, 16⟩
def void16 : TmemState := ⟨TmemState.init.sizes, 16⟩

theorem alloc_init {w : W.E} (hl : W.H.In w (.alloc c 2)) (hi : W.H.IsInit w) : W.H.wv w = .tmem [.init, .init] := by
  obtain ⟨l', z, hz⟩ := hi
  simp only [Exec.In, Exec.fp, hz, List.mem_singleton] at hl; subst hl
  simp only [Exec.wv, hz, Exec.acc?, W.he.initial_value hz]; rfl

/-- One event grants a pair's units. -/
theorem grant_one {x x' : Access Loc Empty .thread} (hj : 2 ≤ j ∧ j ≤ 3) (h : W.H.ev e = .own t (t, i) j (.acc x)) (h1 : W.pc t i = 146) (h2 : ln t = 0) (h3 : rk t = 0) (h' : W.H.ev e' = .own u (u, i') j (.acc x')) (h1' : W.pc u i' = 146) (h2' : ln u = 0) (h3' : rk u = 0) (hc : ld t.1 = ld u.1) : e = e' := by
  have a1 := warp146 (in_runs h) (past_of h) h1
  have a2 := warp146 (in_runs h') (past_of h') h1'
  obtain rfl := lead_is a1 a2 h2 h2' hc (h3.trans h3'.symm)
  obtain rfl := once146 (in_runs h) (in_runs h') (past_of h) (past_of h') h1 h1'
  obtain ⟨_, n, rc, hh, hr, hn⟩ := own_pos h
  cases hh
  obtain ⟨hl, hn'⟩ := at146 hr h1
  obtain ⟨_, told, pick, rest, ok, h4, h5⟩ := alloc_rest W.set (W.nx hr) (valid_of_ev h (by simp) hr) hl hn'
  obtain ⟨st, h6, h7⟩ := Option.bind_eq_some_iff.1 hn
  have h8 : ∃ y, st = [y] := by
    rcases meet_two (by fullmask) h4 with ⟨l2, h9⟩ | h9
    · rw [h9] at h6
      have h10 : ∀ {L R : List (List (Ev Loc))}, L.length = 2 → (L ++ R)[j]? = R[j - 2]? := fun {L R} h => by rw [List.getElem?_append_right (by omega), h]
      rw [h10 rfl] at h6
      by_cases h11 : j - 2 < rest.length
      · rw [List.getElem?_append_left h11] at h6; exact h5.one h6
      · exfalso
        cases h5 with
        | lane v hn => exact hn h2
        | odd v0 v1 v2 fp h0 hr hfp => omega
        | even => simp at h11; omega
    · rw [h9] at h6
      match j, hj, h6 with
      | 2, _, h6 | 3, _, h6 => simp at h6
  obtain ⟨y, rfl⟩ := h8
  exact own_one hr h6 h h'

/-- A free is at line 5399. -/
theorem freed_line {n : Nat} {v : Val} (h : W.H.ev f = .own u (u, i) j (.acc (freeA c n v))) : W.pc u i = 5399 := by
  obtain ⟨-, u', i'', j'', b'', k1, -, ⟨-, -, -, -, _, rfl⟩ | ⟨k3, -⟩⟩ := alloc_use (c := c) (n := 2) (by simp [Exec.In, Exec.fp, h, Ev.fp]) (not_init_own h)
  · rw [h] at k1; simp at k1
  · rw [h] at k1; cases k1; exact k3

/-- **The grant finds both allocators empty.** -/
theorem grant_val {a : W.E} {v : Val} (h : W.H.ev a = .own t (t, i) 2 (.acc (grantA c 0 v))) (h1 : W.pc t i = 146) (h2 : ln t = 0) (h3 : rk t = 0) (hc : ld t.1 = c) : v = .tmem [.init, .init] := by
  have hv : W.H.rv a = .tmem [.init, .init] := W.ha.read_initial (r := a) (by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR]) (not_init_own h) ⟨.alloc c 2, by simp [Exec.In, Exec.fp, h, Ev.fp]⟩ rfl
    (fun {y l} hy hl hl' => by
      obtain rfl : l = .alloc c 2 := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hl'
      exact alloc_init hl hy)
    (fun {y l} hw hy hl hl' hne => by
      obtain rfl : l = .alloc c 2 := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hl'
      obtain ⟨-, u, i', j', b, g1, g2, ⟨g3, g4, g5, rfl, v', rfl⟩ | ⟨g3, ⟨g5, rfl, v', rfl⟩ | ⟨v', rfl⟩⟩⟩ := alloc_use hl hy
      · exact absurd (grant_one (by omega) g1 g3 g5 g4 h h1 h2 h3 (g2.trans hc.symm)) hne
      · exact (grant_free h h1 g1 g3 (by simp [Exec.allocator, Exec.tcgen05, g1, Exec.acc?, Op.mapR]) (hc.trans g2.symm)).cause hne.symm (proxy_own h (by simp)) (proxy_own g1 (by simp))
      · simp [Exec.Writes, Exec.acc?, g1, Op.writes, Op.mapR] at hw)
  simpa [Exec.rv, Exec.acc?, h, Op.mapR, Op.rv?] using hv

/-- A free takes the word from the pair's grant, or from the other block's free. -/
theorem free_src {v : Val} {y : W.E} (h : W.H.ev e = .own t (t, i) 2 (.acc (freeA c (rk t) v))) (h2 : ln t = 0) (hc : ld t.1 = c) (hrf : W.H.rf y (.alloc c 2) e) :
    W.H.wv y = v ∧ ((∃ (u : Thread k) (i' : Nat) (z : Val), W.H.ev y = .own u (u, i') 2 (.acc (grantA c 0 z)) ∧ W.pc u i' = 146 ∧ v = .tmem [full16, full16]) ∨
      ∃ (u : Thread k) (i' : Nat) (z : Val), W.H.ev y = .own u (u, i') 2 (.acc (freeA c (rk u) z)) ∧ ln u = 0 ∧ ld u.1 = c ∧ rk u ≠ rk t) := by
  have h1 := freed_line h
  obtain ⟨hy, hr, hl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨ts, h3, -, -⟩ := free_leaves h hrf
  have hv : W.H.wv y = v := by
    have := word_read hr (by simp [Exec.fp, h, Ev.fp]) hrf h3
    rw [h3]; simpa [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR] using this.symm
  refine ⟨hv, ?_⟩
  by_cases hi : W.H.IsInit y
  · exfalso
    obtain ⟨u, i0, v0, -, -, g0, -, a1, a2, a3, a4, -⟩ := granted h (by rw [h1]; decide)
    rw [hc] at a4
    have wg : W.H.Writes g0 := by simp [Exec.Writes, Exec.acc?, a4, Op.writes]
    have lg : W.H.In g0 (.alloc c 2) := by simp [Exec.In, Exec.fp, a4, Ev.fp]
    exact (W.ha.rmw_source hrf (by simp [Exec.Writes, Exec.acc?, h, Op.writes])).2 g0 (.of_obj a4 h rfl rfl) ⟨W.ha.wf.co_init y g0 hi wg ⟨_, hl, lg⟩ fun e => not_init_own a4 (e ▸ hi), grant_first a4 a3 h h1⟩
  obtain ⟨-, u, i', j', b, g1, g2, ⟨g3, g4, g5, rfl, z, rfl⟩ | ⟨g3, ⟨g5, rfl, z, rfl⟩ | ⟨z, rfl⟩⟩⟩ := alloc_use hl hi
  · refine .inl ⟨u, i', z, g1, g3, ?_⟩
    obtain rfl := grant_val g1 g3 g5 g4 g2
    rw [← hv]; simp only [Exec.wv, Exec.acc?, g1]; rfl
  · refine .inr ⟨u, i', z, g1, g5, g2, fun hr => ?_⟩
    exact W.ha.rf_self (free_same g1 h g3 h1 g5 h2 (Fin.ext (by unfold ld rk at *; omega)) ▸ hrf) (not_init_own h)
  · simp [Exec.Writes, Exec.acc?, g1, Op.writes, Op.mapR] at hy

/-- **A free finds its own block's columns granted**, and leaves the other's as it finds them: granted or given back. -/
theorem free_val {v : Val} (h : W.H.ev e = .own t (t, i) 2 (.acc (freeA c (rk t) v))) (h2 : ln t = 0) (hc : ld t.1 = c) :
    (∃ y u i' z, W.H.rf y (.alloc c 2) e ∧ W.H.ev y = .own u (u, i') 2 (.acc (grantA c 0 z)) ∧ W.pc u i' = 146 ∧ v = .tmem [full16, full16]) ∨ (v = .tmem (if rk t = 0 then [full16, void16] else [void16, full16])) ∧ W.H.wv e = .tmem [void16, void16] := by
  have rd : ∀ {x : W.E} {t' : Thread k} {i' n : Nat} {v : Val}, W.H.ev x = .own t' (t', i') 2 (.acc (freeA c n v)) → ∃ y, W.H.rf y (.alloc c 2) x := fun hx =>
    W.ha.wf.rf_total _ _ (by simp [Exec.Reads, Exec.acc?, hx, Op.reads]) (by simp [Exec.In, Exec.fp, hx, Ev.fp])
  obtain ⟨y, hy⟩ := rd h
  obtain ⟨hv, ⟨u, i', z, g1, g2, g3⟩ | ⟨u, i', z, g1, g2, g3, g4⟩⟩ := free_src h h2 hc hy
  · exact .inl ⟨y, u, i', z, hy, g1, g2, g3⟩
  right
  -- the other's free took it from the grant
  obtain ⟨x, hx⟩ := rd g1
  obtain ⟨hz, ⟨_, _, _, -, -, rfl⟩ | ⟨u', i'', z', k1, k2, k3, k4⟩⟩ := free_src g1 g2 g3 hx
  · have hw : W.H.wv y = ((Upd.dealloc (rk u) 0 16).eval (.tmem [full16, full16])).getD (.tmem [full16, full16]) := by simp only [Exec.wv, Exec.acc?, g1, Op.rmw_mapR]
    have ht := rk_lt t; have hu := rk_lt u
    have hv2 : v = .tmem (if rk t = 0 then [full16, void16] else [void16, full16]) := by
      rw [← hv, hw]
      rcases Nat.lt_or_ge 0 (rk t) with h0 | h0
      · rw [show rk u = 0 by omega, ite_eq_right (by omega)]; rfl
      · rw [show rk u = 1 by omega, ite_eq_left (by omega)]; rfl
    refine ⟨hv2, ?_⟩
    have : W.H.wv e = ((Upd.dealloc (rk t) 0 16).eval v).getD v := by simp only [Exec.wv, Exec.acc?, h, Op.rmw_mapR]
    rw [this, hv2]
    rcases Nat.lt_or_ge 0 (rk t) with h0 | h0
    · rw [show rk t = 1 by omega]; rfl
    · rw [show rk t = 0 by omega]; rfl
  · exfalso
    have hx' : x = e := free_same k1 h (freed_line k1) (freed_line h) k2 h2 (Fin.ext (by have := rk_lt t; have := rk_lt u; have := rk_lt u'; unfold ld rk at *; omega))
    subst hx'
    exact W.ha.co_cycle (W.ha.rmw_source hy (by simp [Exec.Writes, Exec.acc?, h, Op.writes])).1 (W.ha.rmw_source hx (by simp [Exec.Writes, Exec.acc?, g1, Op.writes])).1

/-- In a run that ended a block's columns are given back: in the pair's word, and cell by cell. -/
def Freed (W : World k d C) (c : Nat) : Prop := ∃ (u : Thread k) (i : Nat) (f f' : W.E) (v v' : Val) (cs : List Loc), u.1.val = c ∧ ln u = 0 ∧ W.H.ev f = .own u (u, i) 2 (.acc (freeA (ld c) (c % 2) v)) ∧ W.H.ev f' = .own u (u, i) 2 (.acc ⟨cs, .rmw .weak (.dealloc (c % 2) 0 16) none v'⟩) ∧ ∀ l, l ∈ cs ↔ CellOf c l
theorem frees (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hx : (k.prog d).Executes W.runs W.H) (hd : (k.prog d).Complete W.runs) (hc : c < 148) : W.Freed c := by
  refine in_ended hx hd (fun V => V.Freed c) (fun V hx' hl => ?_) fun _ h => h
  obtain ⟨u, h1, h2, h3⟩ := thread V c 8 0 hc (by decide) (by decide)
  have hp : ∀ i, V.Past u i := fun i j _ => V.done_of hx' u j
  have h4 := left_by R (hp _) (hl u)
  obtain ⟨m, h5, h6, -⟩ := (V.way u).last_visit (K := 5923) (i := (V.runs u).length) (n := cnt (V.st u) 5923 (V.runs u).length - 1) (by omega)
  have hT : tabX 196608 [(5396, 5400)] e5399 [(5399, 1)] = true := by have := a5399; rw [Bool.and_eq_true] at this; exact this.1
  have h7 := cnt_at (a := 1) hT (by rw [h2]; exact (by decide : ∀ r < 2, (196608 : Nat).testBit (2 * 8 + r) = true) _ (rk_lt u)) (shun5396 h2) h5 (hp _) (by rw [show V.pc u m = 5923 from h6]; rfl)
  obtain ⟨i, h8, h9, -⟩ := (V.way u).last_visit (K := 5399) (i := m) (n := 0) (by omega)
  have hi : i < (V.runs u).length := by omega
  have hr := List.getElem?_eq_getElem hi
  have hf := V.fine_all (R V) hr (V.done_of hx' u i)
  obtain ⟨a1, a2, a3⟩ := at5399 hr h9
  have hv : Valid (env k d u) (V.st u i) (V.runs u)[i] (V.st u (i + 1)) := by
    rcases (V.nx hr).next with h | h
    · exact h
    · rw [h.fail] at hf; cases hf
  obtain ⟨v0, v1, cs, b1, b2⟩ := dealloc_cells V.set (V.nx hr) hv a1 a2 a3 h3 (.inl hf)
  obtain ⟨f, hf1⟩ := V.done_of hx' u i ((own_of hr).2 (by rw [b1]; rfl) : ownAt V.runs u i 2 0 = some _)
  obtain ⟨f', hf2⟩ := V.done_of hx' u i ((own_of hr).2 (by rw [b1]; rfl) : ownAt V.runs u i 2 1 = some _)
  unfold rk at hf1 hf2
  rw [h1] at hf1 hf2 b2
  exact ⟨u, i, f, f', v0, v1, cs, h1, h3, hf1, hf2, b2⟩

/-- **The pair's allocators are safe**: one grant and two frees, the grant first, and all columns are given back. -/
theorem allocator_safe (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hx : (k.prog d).Executes W.runs W.H) (hc : c < 148) (h2 : c % 2 = 0) : Safe W (.alloc c 2) := by
  have use : ∀ {e : W.E}, W.H.In e (.alloc c 2) → ¬W.H.IsInit e → ∃ (t : Thread k) (i j : Nat) (y : Op Empty .thread), W.H.ev e = .own t (t, i) j (.acc ⟨[.alloc c 2], y⟩) ∧ y.obj = true ∧ y.reads = true ∧ ∀ op ∈ W.H.acc? e, op.2.defined := fun {e} hl hi => by
    obtain ⟨-, u, i', j', b, g1, g2, ⟨g3, g4, g5, rfl, v', rfl⟩ | ⟨g3, ⟨g5, rfl, v', rfl⟩ | ⟨v', rfl⟩⟩⟩ := alloc_use hl hi
    · obtain rfl := grant_val g1 g3 g5 g4 g2
      exact ⟨u, i', _, _, g1, rfl, rfl, fun op hop => by simp [Exec.acc?, g1, Op.mapR] at hop; subst hop; rfl⟩
    · refine ⟨u, i', _, _, g1, rfl, rfl, fun op hop => ?_⟩
      simp only [Exec.acc?, g1, Op.rmw_mapR, Option.mem_def, Option.some.injEq] at hop; subst hop
      have hr : rk u = 0 ∨ rk u = 1 := by have := rk_lt u; omega
      rcases free_val g1 g5 g2 with ⟨-, -, -, -, -, -, -, rfl⟩ | ⟨rfl, -⟩ <;> rcases hr with hr | hr <;> rw [hr] <;> rfl
    · refine ⟨u, i', _, _, g1, rfl, rfl, fun op hop => ?_⟩
      have hr : W.H.Reads e := by simp [Exec.Reads, Exec.acc?, g1, Op.reads, Op.mapR]
      obtain ⟨w, hrf⟩ := W.ha.wf.rf_total e (.alloc c 2) hr hl
      obtain ⟨hw, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
      obtain ⟨ts, h3, h4⟩ := word_two W hw hwl
      obtain rfl : v' = .tmem ts := by simpa [Exec.rv, Exec.acc?, g1, Op.mapR, Op.rv?] using word_read hr (by simp [Exec.fp, g1, Ev.fp]) hrf h3
      simp [Exec.acc?, g1, Op.mapR] at hop; subst hop
      simp only [Op.defined, Cond.eval, List.getElem?_eq_getElem (show 1 - rk u < ts.length by omega), Option.map_some]; rfl
  refine .resource (by obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he; rw [hsp]; rfl) (fun _ hi hl => ?_) (fun _ _ hi hj hl hm => ?_) (fun {e} hi hl op hop => ?_) (fun hd a hw hi hl hlast => ?_)
  · obtain ⟨t, i, j, y, h1, h2, h3, -⟩ := use hl hi
    exact ⟨by simp [Exec.Reads, Exec.acc?, h1, h3], by simp [Exec.obj, Exec.acc?, h1, h2]⟩
  · obtain ⟨t, i, j, y, h1, h2, h3, -⟩ := use hl hi
    obtain ⟨t', i', j', y', h1', h2', h3', -⟩ := use hm hj
    exact .of_obj h1 h1' h2 h2'
  · obtain ⟨t, i, j, y, h1, h2, h3, h4⟩ := use hl hi
    exact h4 op hop
  · -- the last write is a free, and the other block's stands before it
    have freed : ∀ c' < 148, ld c' = c → ∃ (z : Thread k) (m : Nat) (f : W.E) (v : Val), z.1.val = c' ∧ ln z = 0 ∧ W.H.ev f = .own z (z, m) 2 (.acc (freeA c (c' % 2) v)) ∧ W.H.In f (.alloc c 2) ∧ W.H.Writes f := fun c' h3 h4 => by
      obtain ⟨z, m, f, -, v, -, -, z1, z2, z3, -, -⟩ := frees R hx hd h3
      rw [h4] at z3
      exact ⟨z, m, f, v, z1, z2, z3, by simp [Exec.In, Exec.fp, z3, Ev.fp], by simp [Exec.Writes, Exec.acc?, z3, Op.writes]⟩
    obtain ⟨-, u, i', j', b, g1, g2, ⟨g3, g4, g5, rfl, v', rfl⟩ | ⟨g3, ⟨g5, rfl, v', rfl⟩ | ⟨v', rfl⟩⟩⟩ := alloc_use hl hi
    · obtain ⟨z, m, f, v, -, -, z3, -, -⟩ := freed c hc (by unfold ld; omega)
      exact (hlast f (grant_first g1 g3 z3 (freed_line z3))).elim
    · rcases free_val g1 g5 g2 with ⟨y, u', i'', z, k1, k2, k3, -⟩ | ⟨-, h3⟩
      · exfalso
        have hr := rk_lt u
        obtain ⟨z', m, f, v, z1, z2, z3, z4, z5⟩ := freed (c + (1 - rk u)) (by omega) (by unfold ld; omega)
        have hne : f ≠ a := by
          rintro rfl
          have := g1.symm.trans z3
          simp only [Event.own.injEq] at this
          obtain rfl := this.1
          unfold rk ld at *; omega
        exact (W.ha.rmw_source k1 hw).2 f (.of_obj z3 g1 rfl rfl) ⟨grant_first k2 k3 z3 (freed_line z3), (W.ha.wf.co_total f a z5 hw ⟨_, z4, hl⟩ hne).resolve_right (hlast f)⟩
      · rw [h3]; rfl
    · simp [Exec.Writes, Exec.acc?, g1, Op.writes, Op.mapR] at hw
end World
end Lachesis.MegaMoe

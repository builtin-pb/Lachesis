import Kernels.MegaMoeEightGpus.CellsE
import Kernels.MegaMoeEightGpus.Col0

import Kernels.MegaMoeEightGpus.Rooms
import Proofs.Kit.Warp.Protect
import Proofs.Kit.Launches

/-! # The allocator's values, and that it is safe

A pair has one allocator word. The first block's grant finds both blocks' columns free and takes them; each block's free ends its own. The two frees have no order: the later one in coherence reads what the first has left. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i i' j j' c : Nat} {e e' f g w : W.E}

/-- Both blocks' columns: taken where the bit is false, freed where it is true. -/
def heldV (a b : Bool) : Val := .tmem [⟨TmemState.init.sizes.set 0 (if a then 0 else 16), 16⟩, ⟨TmemState.init.sizes.set 0 (if b then 0 else 16), 16⟩]
theorem grant_eval : (Upd.alloc 0 16).eval (.tmem [TmemState.init, TmemState.init]) = some (heldV false false) := by decide
theorem free_eval : (Upd.dealloc 0 0 16).eval (heldV false false) = some (heldV true false) ∧ (Upd.dealloc 0 0 16).eval (heldV false true) = some (heldV true true) ∧ (Upd.dealloc 1 0 16).eval (heldV false false) = some (heldV false true) ∧ (Upd.dealloc 1 0 16).eval (heldV true false) = some (heldV true true) := by decide
theorem held_owed : (heldV true true).owed = false := by decide

namespace World
/-- All name a place of the launch's own, but for a tensor's byte, by one address. -/
theorem adr_mine {l : Front.Loc} {ls : List Loc} {op : Op Empty .thread} (h : W.H.ev e = .own t (t, i) j (.acc ⟨k.own l :: ls, op⟩)) (hl : ∀ i b, l ≠ .heap i b := by intro _ _ h; cases h) : W.H.address e = some 0 := by
  unfold Exec.address; rw [h]; exact Launches.address_own hl _
theorem alloc_init (hl : W.H.In w (k.own (.alloc c 2))) (hi : W.H.IsInit w) : W.H.wv w = .tmem [TmemState.init, TmemState.init] := by
  obtain ⟨l', z, hz⟩ := hi
  simp only [Exec.In, Exec.fp, hz, List.mem_singleton] at hl; subst hl
  simp only [Exec.wv, hz, Exec.acc?, W.he.initial_value hz]; exact init_alloc k

/-- Whoever is at the word is there alone. -/
theorem alloc_fp (hl : W.H.In e (k.own (.alloc c 2))) : W.H.fp e = [k.own (.alloc c 2)] := by
  by_cases hi : W.H.IsInit e
  · obtain ⟨l', z, hz⟩ := hi
    simp only [Exec.In, Exec.fp, hz, List.mem_singleton] at hl; subst hl; simp [Exec.fp, hz]
  · have hL : ∀ l ∈ [k.own (.alloc c 2)], (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).Lone l := fun l hl => by rw [List.mem_singleton.1 hl]; exact lone_own k.S nofun
    obtain ⟨t, i, j, -, ⟨-, -, -, -, _, _, h, -⟩ | ⟨-, ⟨-, -, _, h⟩ | ⟨_, h⟩⟩⟩ := alloc_use hl hi <;> exact fp_own_lone h hL

/-- **A pair's allocator from its grant on**: what the events at the word are. -/
inductive AU (W : World k C) (c : Nat) (e : W.E) : Prop
  | grant {t : Thread k} {i b : Nat} {v : Val} (h : W.H.ev e = .own t (t, i) 2 (.acc (grantA k c b v))) (hc : ld t.1 = c) (hpc : W.pc t i = 146) (h0 : ln t = 0) (hr : rk t = 0) (hg : (Cond.room 16).eval v = some true → v.fits b 16)
  | free {t : Thread k} {i : Nat} {v : Val} (h : W.H.ev e = .own t (t, i) 2 (.acc (freeA k c (rk t) v))) (hc : ld t.1 = c) (hpc : W.pc t i = 5771) (h0 : ln t = 0)
  | wait {t : Thread k} {i j : Nat} {v : Val} (h : W.H.ev e = .own t (t, i) j (.acc (waitA k c (1 - rk t) v))) (hc : ld t.1 = c) (hpc : W.pc t i = 5771)
theorem au (hl : W.H.In e (k.own (.alloc c 2))) (hi : ¬W.H.IsInit e) : AU W c e := by
  obtain ⟨t, i, j, hc, ⟨h1, h2, h3, rfl, _, _, h, hg⟩ | ⟨h1, ⟨h2, rfl, _, h⟩ | ⟨_, h⟩⟩⟩ := alloc_use hl hi
  · exact .grant h hc h1 h2 h3 hg
  · exact .free h hc h1 h2
  · exact .wait h hc h1

/-- **The grant is of unit 0 and finds all columns free.** -/
theorem grant_val {b : Nat} {v : Val} (h : W.H.ev g = .own t (t, i) 2 (.acc (grantA k c b v))) (h1 : W.pc t i = 146) (h2 : ln t = 0) (h3 : rk t = 0) (hc : ld t.1 = c) (hg : (Cond.room 16).eval v = some true → v.fits b 16) : b = 0 ∧ v = .tmem [TmemState.init, TmemState.init] := by
  have hin : W.H.In g (k.own (.alloc c 2)) := (haveI := lone_own k.S (Th := k.Th) (o := some k.κ.val) (l := .alloc c 2) nofun; in_own h).2 (by simp [Ev.fp])
  have hR : W.H.Reads g := by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR]
  obtain ⟨w, hrf⟩ := W.ha.wf.rf_total g _ hR hin
  obtain ⟨hw, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have hwi : W.H.IsInit w := by
    by_contra hwi
    cases au hwl hwi with
    | grant h' hc' h1' h2' h3' =>
      obtain rfl := grant_one h h1 h2 h3 hc h' h1' h2' h3' hc'
      exact W.ha.rf_self hrf hwi
    | free h' hc' h1' =>
      have hne : g ≠ w := by rintro rfl; have := h.symm.trans h'; simp at this
      exact W.ha.not_cause_rf hrf ((grant_free h h1 h' h1' (free_alloc h') (hc.trans hc'.symm)).cause hne (proxy_own h (by simp)) (proxy_own h' (by simp)) ((adr_mine h).trans (adr_mine h').symm))
    | wait h' => simp [Exec.Writes, Exec.acc?, h', Op.writes, Op.mapR] at hw
  have hv : W.H.rv g = .tmem [TmemState.init, TmemState.init] := by
    rw [← alloc_init hwl hwi]
    exact W.ha.rv_one (l := k.own (.alloc c 2)) (fun a l' h1 h2 => by have h2 : l' ∈ W.H.fp a := h2; rw [alloc_fp h1] at h2; exact List.mem_singleton.1 h2) hrf (by rw [alloc_init hwl hwi]; rfl)
  have hv' : v = .tmem [TmemState.init, TmemState.init] := by simpa [Exec.rv, Exec.acc?, h, Op.mapR, Op.rv?] using hv
  have hans := W.ha.blocks_answers h rfl
  have hr : (Cond.room 16).eval v = some true := by simpa [Op.answers] using hans
  rw [hv'] at hr hg
  have h4 : ([TmemState.init, TmemState.init].all (·.fits b 16)) = true := hg hr
  simp only [List.all_cons, Bool.and_eq_true] at h4
  exact ⟨fits_zero h4.1, hv'⟩

/-- What a write leaves in the word. -/
theorem wv_rmw {o : Upd} {q : Option (Use .thread)} {v z : Val} {l : Loc} (h : W.H.ev e = .own t (t, i) j (.acc ⟨[l], .rmw .weak o q v⟩)) (hv : o.eval v = some z) : W.H.wv e = z := by
  simp only [Exec.wv, Exec.acc?, h, Op.mapR, hv]; rfl
theorem read_at {w r : W.E} (hrf : W.H.rf w (k.own (.alloc c 2)) r) (ho : (W.H.wv w).obj = true) : W.H.rv r = W.H.wv w :=
  W.ha.rv_one (l := k.own (.alloc c 2)) (fun a l' h1 h2 => by have h2 : l' ∈ W.H.fp a := h2; rw [alloc_fp h1] at h2; exact List.mem_singleton.1 h2) hrf ho

theorem in_alloc {x : Access Loc Empty .thread} (h : W.H.ev e = .own t (t, i) j (.acc x)) (hx : x.fp = [k.own (.alloc c 2)]) : W.H.In e (k.own (.alloc c 2)) :=
  (haveI := lone_own k.S (Th := k.Th) (o := some k.κ.val) (l := .alloc c 2) nofun; in_own h).2 (by rw [show (Ev.acc x : Ev Loc).fp = x.fp from rfl, hx]; exact List.mem_singleton_self _)

/-- How often warp 3 has been at the allocation, by the line where it stands. -/
theorem at146_once : ∀ r ∈ [6, 7], ∀ q < tlen, potR (tab [(0, 27, 0), (117, 122, 0), (138, 143, 0), (143, 147, 0), (147, 148, 1), (277, 279, 1)]) [(146, 1)] r q = true := tabR_ok (by decide +kernel)

/-- **Each first lane of warp 3 has done all of the allocation** once anybody of its pair is past the opening. -/
theorem alloc_done {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (h2 : 279 ≤ W.pc t i ∧ W.pc t i < 6503) (hw : wp u = 3) (h0 : ln u = 0) (hc : ld u.1 = ld t.1) :
    ∃ (i0 : Nat) (rest : List (List (Ev Loc))), W.pc u i0 = 146 ∧ AllocRest u (k.own (.meet u.1 (wp u) full (W.st u i0).meets)) rest ∧ ∀ {q : Nat} {x : Ev Loc}, rest[q]? = some [x] → ∃ e, W.H.ev e = .own u (u, i0) (q + 2) x := by
  obtain ⟨a, q, iu, it, v, v', h4, h5, h6, h7, h8, -, h9⟩ := dawned he h2 (u := u) hc
  have hpa := past_of h7
  have hiu := in_runs h7
  have h10 := potR_at (t := u) (at146_once _ (by have := rk_lt u; rw [hw]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) hiu.le hpa (a := 1) (by rw [h5]; decide) (by rw [h5]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h10
  obtain ⟨i0, hi0, m2, -⟩ := (W.way u).last_visit (K := 146) (i := iu) (n := cnt (W.st u) 146 iu - 1) (by omega)
  have m3 : i0 < (W.runs u).length := by omega
  have hr := List.getElem?_eq_getElem m3
  have Nx := W.nx hr
  obtain ⟨hl, ha, hn⟩ := at146 hr m2
  have hf := W.all_good hr (by rw [show line (W.pc u i0) = _ from hl]; rfl) (hpa i0 hi0) (hpa.mono hi0.le)
  have hv : Valid (env k u) (W.st u i0) (W.runs u)[i0] (W.st u (i0 + 1)) := by
    rcases Nx.next with h | h
    · exact h
    · rw [h.fail] at hf; cases hf
  obtain ⟨x, told, pick, rest, ok, k1, k2⟩ := alloc_rest W.set Nx hv hl ha hn
  obtain ⟨l2, -, k3⟩ := (meet_two k1).resolve_right fun h => by rw [fails_iff, h] at hf; exact hf [.fail] (by simp) (by simp)
  rw [env_meet] at k2
  refine ⟨i0, rest, m2, k2, fun {q x} hq => ?_⟩
  exact hpa i0 hi0 ((own_of hr).2 (by
    rw [k3]
    change (((rest ++ l2)[q]?).bind (·[0]?)) = _
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hq).1, hq]; rfl) : ownAt W.runs u i0 (q + 2) 0 = some _)

/-- **The grant is there** once anybody of the pair is past the opening: of the word and of all cells of both blocks. -/
theorem granted {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (h2 : 279 ≤ W.pc t i ∧ W.pc t i < 6503) :
    ∃ (u : Thread k) (i0 : Nat) (v v2 : Val) (cs : List Loc) (g0 g1 : W.E), ld u.1 = ld t.1 ∧ rk u = 0 ∧ ln u = 0 ∧ W.pc u i0 = 146 ∧ W.H.ev g0 = .own u (u, i0) 2 (.acc (grantA k (ld t.1) 0 v)) ∧ v = .tmem [TmemState.init, TmemState.init] ∧
      W.H.ev g1 = .own u (u, i0) 3 (.acc ⟨cs, .rmw .weak (.alloc 0 16) none v2⟩) ∧ ∀ l, l ∈ cs ↔ CellOf k (ld t.1) l ∨ CellOf k (ld t.1 + 1) l := by
  have h148 : ld t.1 < 148 := by have := W.set.cta t; unfold ld; omega
  obtain ⟨u, h1, h2w, h3⟩ := thread W (ld t.1) 3 0 h148 (by decide) (by decide)
  have hld : ld u.1 = ld t.1 := by rw [h1]; unfold ld; omega
  have hr0 : rk u = 0 := by change u.1.val % 2 = 0; rw [h1]; unfold ld; omega
  obtain ⟨i0, rest, m2, k2, k3⟩ := alloc_done he h2 h2w h3 hld
  cases k2 with
  | lane _ h => exact absurd h3 h
  | odd _ _ _ _ h => omega
  | even b v0 v2 v3 v4 v5 cs m _ _ hg hcs hall hm =>
    rw [hld] at k3 hall
    obtain ⟨g0, hg0⟩ := k3 (q := 0) rfl
    obtain ⟨g1, hg1⟩ := k3 (q := 1) rfl
    obtain ⟨rfl, hv0⟩ := grant_val hg0 m2 h3 hr0 hld hg
    exact ⟨u, i0, v0, v2, cs, g0, g1, hld, hr0, h3, m2, hg0, hv0, hg1, hall rfl⟩

/-- **A block's column is told** once anybody of its pair is past the opening. -/
theorem col_told {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (h2 : 279 ≤ W.pc t i ∧ W.pc t i < 6503) :
    ∃ (u : Thread k) (i0 j0 : Nat) (z : W.E), u.1.val = t.1.val ∧ ln u = 0 ∧ W.pc u i0 = 146 ∧ W.H.ev z = .own u (u, i0) j0 (.acc (colA k t.1 0)) := by
  obtain ⟨u, h1, h2w, h3⟩ := thread W t.1 3 0 (W.set.cta t) (by decide) (by decide)
  obtain ⟨i0, rest, m2, k2, k3⟩ := alloc_done he h2 h2w h3 (by rw [h1])
  have fin : ∀ {q b : Nat}, rest[q]? = some [.acc (colA k u.1 b)] → ∃ (u : Thread k) (i0 j0 : Nat) (z : W.E), u.1.val = t.1.val ∧ ln u = 0 ∧ W.pc u i0 = 146 ∧ W.H.ev z = .own u (u, i0) j0 (.acc (colA k t.1 0)) := fun hq => by
    obtain ⟨z, hz⟩ := k3 hq
    have h4 := col_zero hz m2 (c := u.1) (o := 229760 + 0) (List.mem_map.2 ⟨0, by decide, rfl⟩)
    rw [h4, h1] at hz
    exact ⟨u, i0, _, z, h1, h3, m2, hz⟩
  cases k2 with
  | lane _ h => exact absurd h3 h
  | odd => exact fin (q := 1) rfl
  | even b v0 v2 v3 v4 v5 cs m => exact fin (q := 4) rfl

/-- The other write that a free may read is the other block's free; then that one has read the grant. -/
theorem free_from {v : Val} (h : W.H.ev e = .own t (t, i) 2 (.acc (freeA k c (rk t) v))) (hc : ld t.1 = c) (h1 : W.pc t i = 5771) (h0 : ln t = 0) :
    v = heldV false false ∨ ∃ (u : Thread k) (i' : Nat) (e' : W.E) (v' : Val), W.H.ev e' = .own u (u, i') 2 (.acc (freeA k c (rk u) v')) ∧ ld u.1 = c ∧ W.pc u i' = 5771 ∧ ln u = 0 ∧ rk u ≠ rk t ∧ W.H.rf e' (k.own (.alloc c 2)) e := by
  obtain ⟨u, i0, v0, -, -, g0, -, a1, a2, a3, a4, a5, rfl, -, -⟩ := granted h (by omega)
  rw [hc] at a1 a5
  have hin := in_alloc h rfl
  have hR : W.H.Reads e := by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR]
  obtain ⟨w, hrf⟩ := W.ha.wf.rf_total e _ hR hin
  obtain ⟨hw, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have hgw := wv_rmw a5 grant_eval
  have hne : g0 ≠ e := by rintro rfl; have := a5.symm.trans h; simp at this
  have hcau := (grant_free a5 a4 h h1 (free_alloc h) (a1.trans hc.symm)).cause hne (proxy_own a5 (by simp)) (proxy_own h (by simp)) ((adr_mine a5).trans (adr_mine h).symm)
  have hW : W.H.Writes g0 := by simp [Exec.Writes, Exec.acc?, a5, Op.writes, Op.mapR]
  by_cases hwi : W.H.IsInit w
  · exact (W.ha.no_read_init hrf hwi hW (in_alloc a5 rfl) (not_init_own a5) hne hcau).elim
  cases au hwl hwi with
  | grant h' hc' h1' h2' h3' =>
    obtain rfl := grant_one a5 a4 a3 a2 a1 h' h1' h2' h3' hc'
    have := read_at hrf (by rw [hgw]; rfl)
    rw [hgw] at this
    exact .inl (by simpa [Exec.rv, Exec.acc?, h, Op.mapR, Op.rv?] using this)
  | @free u' i' v' h' hc' h1' h2' =>
    refine .inr ⟨u', i', w, v', h', hc', h1', h2', fun hr => ?_, hrf⟩
    obtain rfl := free_one h h1 h0 h' h1' h2' (by have : t.1.val % 2 = rk t := rfl; have : u'.1.val % 2 = rk u' := rfl; unfold ld at hc hc'; omega) (.inl ⟨⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩⟩)
    exact W.ha.rf_self hrf hwi
  | wait h' => simp [Exec.Writes, Exec.acc?, h', Op.writes, Op.mapR] at hw

/-- **What a free finds and leaves**: its own block's columns taken, and then freed. -/
theorem free_val {v : Val} (h : W.H.ev e = .own t (t, i) 2 (.acc (freeA k c (rk t) v))) (hc : ld t.1 = c) (h1 : W.pc t i = 5771) (h0 : ln t = 0) :
    (v = heldV false false ∧ W.H.wv e = heldV (rk t == 0) (rk t == 1)) ∨ v = heldV (rk t == 1) (rk t == 0) ∧ W.H.wv e = heldV true true ∧ ∃ (u : Thread k) (e' : W.E) (i' : Nat) (v' : Val), W.H.ev e' = .own u (u, i') 2 (.acc (freeA k c (rk u) v')) ∧ rk u ≠ rk t ∧ W.H.co e' e := by
  have hr := rk_lt t
  have two : ∀ {n}, n < 2 → n = 0 ∨ n = 1 := fun h => by omega
  rcases free_from h hc h1 h0 with rfl | ⟨u, i', e', v', g1, g2, g3, g4, g5, g6⟩
  · refine .inl ⟨rfl, ?_⟩
    rcases two hr with h2 | h2 <;> rw [h2] at h ⊢
    · exact wv_rmw h free_eval.1
    · exact wv_rmw h free_eval.2.2.1
  · have hv' : v' = heldV false false := by
      refine (free_from g1 g2 g3 g4).resolve_right ?_
      rintro ⟨u2, i2, e2, v2, k1, k2, k3, k4, k5, k6⟩
      obtain rfl := free_one h h1 h0 k1 k3 k4 (by have := rk_lt u; have := rk_lt u2; have : t.1.val % 2 = rk t := rfl; have : u2.1.val % 2 = rk u2 := rfl; unfold ld at hc k2; omega) (.inl ⟨⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩⟩)
      have c1 := (W.ha.rmw_source g6 (by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR])).1
      have c2 := (W.ha.rmw_source k6 (by simp [Exec.Writes, Exec.acc?, g1, Op.writes, Op.mapR])).1
      exact W.ha.co_cycle c1 c2
    subst hv'
    have hco := (W.ha.rmw_source g6 (by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR])).1
    have hu := rk_lt u
    have key : ∀ {z}, W.H.wv e' = z → z.obj = true → v = z := fun h2 h3 => by
      have := read_at g6 (by rw [h2]; exact h3)
      rw [h2] at this; simpa [Exec.rv, Exec.acc?, h, Op.mapR, Op.rv?] using this
    refine .inr ?_
    rcases two hr with h2 | h2
    · have h3 : rk u = 1 := by omega
      rw [h3] at g1
      have h4 := key (wv_rmw g1 free_eval.2.2.1) rfl
      subst h4
      refine ⟨by rw [h2]; rfl, ?_, u, e', i', _, by rw [h3]; exact g1, g5, hco⟩
      rw [h2] at h; exact wv_rmw h free_eval.2.1
    · have h3 : rk u = 0 := by omega
      rw [h3] at g1
      have h4 := key (wv_rmw g1 free_eval.1) rfl
      subst h4
      refine ⟨by rw [h2]; rfl, ?_, u, e', i', _, by rw [h3]; exact g1, g5, hco⟩
      rw [h2] at h; exact wv_rmw h free_eval.2.2.2

/-- A place of the launch's own is of the space that its kernel gives it. -/
theorem res_space (W : World k C) {l : Front.Loc} {q : Space} (h : k.g.d.V.spaceOf l = q) : W.H.space (k.own l) = q := by
  rw [W.he.space]
  change ((some k.κ.val).bind (k.S.launches[·]?)).elim Space.global (fun g => g.d.V.spaceOf l) = _
  rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]; exact h

/-- What is written to the word are the states of two allocators. -/
theorem alloc_two (hw : W.H.Writes e) (hl : W.H.In e (k.own (.alloc c 2))) : ∃ a b, W.H.wv e = .tmem [a, b] := by
  by_cases hi : W.H.IsInit e
  · exact ⟨_, _, alloc_init hl hi⟩
  cases au hl hi with
  | grant h hc h1 h2 h3 hg => obtain ⟨rfl, rfl⟩ := grant_val h h1 h2 h3 hc hg; exact ⟨_, _, wv_rmw h grant_eval⟩
  | free h hc h1 h2 => rcases free_val h hc h1 h2 with ⟨-, h⟩ | ⟨-, h, -⟩ <;> exact ⟨_, _, h⟩
  | wait h => simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR] at hw

/-- Each block's columns are given back: its free of the word, and of its cells. -/
def Freed (W : World k C) (c : Nat) : Prop := ∃ (u : Thread k) (i : Nat) (f f' : W.E) (v v' : Val) (cs : List Loc), u.1.val = c ∧ ln u = 0 ∧ W.pc u i = 5771 ∧ W.H.ev f = .own u (u, i) 2 (.acc (freeA k (ld c) (rk u) v)) ∧ W.H.ev f' = .own u (u, i) 2 (.acc ⟨cs, .rmw .weak (.dealloc (rk u) 0 16) none v'⟩) ∧ ∀ l, l ∈ cs ↔ CellOf k c l

/-- **The allocator is safe**: one grant, then each block's free, and in a run that ended all columns are given back. -/
theorem allocator_safe (W : World k C) (c : Nat) (hF : k.prog.Complete W.X.all → ∀ c < 148, W.Freed c) : Safe W (k.own (.alloc c 2)) := by
  have use : ∀ {e : W.E}, W.H.In e (k.own (.alloc c 2)) → ¬W.H.IsInit e → ∃ (t : Thread k) (i j : Nat) (y : Op Empty .thread), W.H.ev e = .own t (t, i) j (.acc ⟨[k.own (.alloc c 2)], y⟩) ∧ y.obj = true ∧ y.reads = true ∧ ∀ op ∈ W.H.acc? e, op.2.defined := fun {e} hl hi => by
    cases au hl hi with
    | grant h hc h1 h2 h3 hg =>
      obtain ⟨rfl, rfl⟩ := grant_val h h1 h2 h3 hc hg
      exact ⟨_, _, _, _, h, rfl, rfl, fun op hop => by simp [Exec.acc?, h, Op.mapR] at hop; subst hop; rfl⟩
    | @free t _ _ h hc h1 h2 =>
      refine ⟨_, _, _, _, h, rfl, rfl, fun op hop => ?_⟩
      have hr : rk t = 0 ∨ rk t = 1 := by have := rk_lt t; omega
      have := free_val h hc h1 h2
      simp [Exec.acc?, h, Op.mapR] at hop; subst hop
      rcases hr with hr | hr <;> rw [hr] at this ⊢ <;> rcases this with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    | @wait t _ _ v h hc h1 =>
      refine ⟨_, _, _, _, h, rfl, rfl, fun op hop => ?_⟩
      obtain ⟨w, hrf⟩ := W.ha.wf.rf_total e _ (by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR]) hl
      obtain ⟨hw, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
      obtain ⟨a, b, hs⟩ := alloc_two hw hwl
      have hv := read_at hrf (by rw [hs]; rfl)
      rw [hs] at hv
      obtain rfl : v = .tmem [a, b] := by simpa [Exec.rv, Exec.acc?, h, Op.mapR, Op.rv?] using hv
      have hr : 1 - rk t = 0 ∨ 1 - rk t = 1 := by omega
      simp [Exec.acc?, h, Op.mapR] at hop; subst hop
      rcases hr with hr | hr <;> rw [hr] <;> simp [Op.defined, Cond.eval]
  refine .resource (res_space W rfl) (fun hm hi hl => ?_) (fun _ _ hi hj hl hm => ?_) (fun {e} hi hl op hop => ?_) (fun hd a hw hi hl hlast => ?_)
  · obtain ⟨t, i, j, y, h1, h2, h3, -⟩ := use hl hi
    exact ⟨by simp [Exec.Reads, Exec.acc?, h1, h3], by simp [Exec.obj, Exec.acc?, h1, h2]⟩
  · obtain ⟨t, i, j, y, h1, h2, h3, -⟩ := use hl hi
    obtain ⟨t', i', j', y', h1', h2', h3', -⟩ := use hm hj
    exact .of_obj h1 h1' h2 h2'
  · obtain ⟨t, i, j, y, h1, h2, h3, h4⟩ := use hl hi
    exact h4 op hop
  · have hd := hF hd
    have back : ∀ {c'}, c' < 148 → ld c' = c → ∃ (u : Thread k) (i : Nat) (f : W.E) (v : Val), u.1.val = c' ∧ ln u = 0 ∧ W.pc u i = 5771 ∧ W.H.ev f = .own u (u, i) 2 (.acc (freeA k c (rk u) v)) ∧ (a ≠ f → W.H.co f a) := fun hc' he => by
      obtain ⟨u, i, f, -, v, -, -, z1, z2, z3, z4, -⟩ := hd _ hc'
      rw [he] at z4
      have hfl := in_alloc z4 rfl
      have hfw : W.H.Writes f := by simp [Exec.Writes, Exec.acc?, z4, Op.writes, Op.mapR]
      exact ⟨u, i, f, v, z1, z2, z3, z4, fun hne => (W.ha.wf.co_total a f hw hfw ⟨_, hl, hfl⟩ hne).resolve_left (hlast f)⟩
    cases au hl hi with
    | @grant t i b v h hc h1 h2 h3 =>
      exfalso
      obtain ⟨u, i', f, v', z1, z2, z3, z4, z5⟩ := back (W.set.cta t) hc
      have hne : a ≠ f := by rintro rfl; have := h.symm.trans z4; simp at this
      have hcs := (grant_free h h1 z4 z3 (free_alloc z4) (by rw [z1])).cause hne (proxy_own h (by simp)) (proxy_own z4 (by simp)) ((adr_mine h).trans (adr_mine z4).symm)
      exact W.ha.co_cycle (z5 hne) (W.ha.co_of_cause hw (by simp [Exec.Writes, Exec.acc?, z4, Op.writes, Op.mapR]) ⟨_, hl, in_alloc z4 rfl⟩ hne hcs)
    | @free t i v h hc h1 h2 =>
      rcases free_val h hc h1 h2 with ⟨rfl, -⟩ | ⟨-, h3, -⟩
      swap
      · rw [h3]; exact held_owed
      exfalso
      -- the other block's free lies between the grant and this one, which reads the grant
      have h148 := W.set.cta t
      have hrt := rk_lt t
      obtain ⟨u, i', f, v', z1, z2, z3, z4, z5⟩ := back (c' := c + (1 - rk t)) (by unfold ld at hc; have : t.1.val % 2 = rk t := rfl; omega) (by unfold ld at hc ⊢; omega)
      have hne : a ≠ f := by
        rintro rfl
        have h5 := h.symm.trans z4
        injection h5 with a1
        cases a1
        have : t.1.val % 2 = rk t := rfl
        unfold ld at hc; omega
      have hfw : W.H.Writes f := by simp [Exec.Writes, Exec.acc?, z4, Op.writes, Op.mapR]
      obtain ⟨w, hrf⟩ := W.ha.wf.rf_total a _ (by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR]) hl
      obtain ⟨hw1, -, hwl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
      obtain ⟨p, q, hpq⟩ := alloc_two hw1 hwl
      have hv := read_at hrf (by rw [hpq]; rfl)
      have hv : W.H.wv w = heldV false false := by rw [← hv]; simp [Exec.rv, Exec.acc?, h, Op.mapR, Op.rv?]
      refine (W.ha.rmw_source hrf hw).2 f (.of_obj z4 h rfl rfl) ⟨?_, z5 hne⟩
      by_cases hwi : W.H.IsInit w
      · rw [alloc_init hwl hwi] at hv; exact absurd hv (by decide)
      cases au hwl hwi with
      | grant h' hc' h1' =>
        have hne' : w ≠ f := by rintro rfl; have := h'.symm.trans z4; simp at this
        exact W.ha.co_of_cause hw1 hfw ⟨_, hwl, in_alloc z4 rfl⟩ hne' ((grant_free h' h1' z4 z3 (free_alloc z4) (by rw [hc', z1]; unfold ld at hc ⊢; omega)).cause hne' (proxy_own h' (by simp)) (proxy_own z4 (by simp)) ((adr_mine h').trans (adr_mine z4).symm))
      | @free t2 _ _ h' hc' h1' h2' =>
        exfalso
        have hr : rk t2 = 0 ∨ rk t2 = 1 := by have := rk_lt t2; omega
        rcases free_val h' hc' h1' h2' with ⟨-, h4⟩ | ⟨-, h4, -⟩ <;> rw [h4] at hv <;> rcases hr with hr | hr <;> (try rw [hr] at hv) <;> exact absurd hv (by decide)
      | wait h' => simp [Exec.Writes, Exec.acc?, h', Op.writes, Op.mapR] at hw1
    | wait h => simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR] at hw
end World
end Lachesis.MegaMoeEightGpus

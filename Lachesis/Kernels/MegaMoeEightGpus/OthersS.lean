import Kernels.MegaMoeEightGpus.OthersP
import Kernels.MegaMoeEightGpus.CellsF

/-! # Nobody halts at the free of the columns

A lane of the free may wait until the pair's other block has freed. If that has, the pair's word says so in the end: only the frees write there past the opening, and the later one reads the earlier. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j n : Nat} {a : Access Loc Empty .thread}

theorem freed_held : ∀ r < 2, (Cond.freed r 0 16).eval (heldV (r == 0) (r == 1)) = some true ∧ (Cond.freed r 0 16).eval (heldV true true) = some true := by decide

namespace World
theorem mask8 : ∀ r < 2, (196608 : Nat).testBit (2 * 8 + r) = true := by decide
theorem shun5396 (h : wp t = 8) : W.Shuns t [(5768, 5772)] := fun x hx => by
  rw [List.mem_singleton.1 hx]
  exact shun_br (r := 5129) (c := .binary (.setp .ne 32 false) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 0)) (by decide +kernel) (by decide +kernel) (fun i h1 h2 h3 => by
    have h4 : W.ρ t i 284 = wp t := (wp_num h1.le h2 (by omega)).1
    simp only [Term.eval, op_add, op_ne, h4, h]; decide) (by decide)

/-- What the free's record is, for a thread that is done with it or rests in it. -/
theorem free_here (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5771) (h : W.Done t i ∨ W.Rests t i) :
    ∃ rc rest, (W.runs t)[i]? = some rc ∧ FreeRest t rest ∧ ∀ q < rest.length, rc.own[q + 2]? = rest[q]? := by
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  obtain ⟨hl, ha, hn⟩ := at5771 hr hpc
  have hm : (line (W.pc t i)).2.mask.isSome := by rw [show line (W.pc t i) = _ from hl]; rfl
  rcases h with hd | ⟨j, a, hh, hno⟩
  · have hf := W.all_good hr hm hd hp
    have hv : Valid (env k t) (W.st t i) (W.runs t)[i] (W.st t (i + 1)) := by
      rcases N.next with h1 | h1
      · exact h1
      · rw [h1.fail] at hf; cases hf
    obtain ⟨x, told, pick, rest, ok, h1, h2⟩ := dealloc_rest W.set N hv hl ha hn
    refine ⟨_, rest, hr, h2, fun q hq => ?_⟩
    rcases meet_two h1 with ⟨l2, -, h3⟩ | h3
    · rw [h3]; exact List.getElem?_append_left hq
    · exfalso; rw [fails_iff, h3] at hf; exact hf [.fail] (by simp) (by simp)
  · obtain ⟨-, -, rc, hr', hv, -⟩ := hh.wait hno
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    obtain ⟨x, told, pick, rest, ok, h1, h2⟩ := dealloc_rest W.set N hv hl ha hn
    obtain ⟨_, -, -, h3⟩ := hh.own_stage hno hr h1 (N.whole hl rfl)
    exact ⟨_, rest, hr, h2, h3⟩

/-- Where a lane may rest in the free, it waits for the pair's other block. -/
theorem Halts.free (h : W.Halts t i j a) (hno : ¬W.AtMeet t i a) (hpc : W.pc t i = 5771) : ∃ v, a = waitA k (ld t.1) (1 - rk t) v := by
  obtain ⟨-, -, rc, hr, hv, -⟩ := h.wait hno
  have N := W.nx hr
  obtain ⟨hl, ha, hn⟩ := at5771 hr hpc
  obtain ⟨x, told, pick, rest, ok, h1, h2⟩ := dealloc_rest W.set N hv hl ha hn
  obtain ⟨j', rfl, ⟨m', h4⟩, -⟩ := h.own_stage hno hr h1 (N.whole hl rfl)
  obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
  have hb := h.blocks
  have wait : ∀ {m : List (List (Ev Loc))}, (m = [] ∨ ∃ v, m = [[.acc (waitA k (ld t.1) (1 - rk t) v)]]) → st ∈ m → ∃ v, a = waitA k (ld t.1) (1 - rk t) v := fun {m} hm h7 => by
    rcases hm with rfl | ⟨v, rfl⟩
    · cases h7
    · rw [List.mem_singleton.1 h7] at h6
      exact ⟨v, by simpa using List.mem_of_getElem? h6⟩
  cases h2 with
  | lane _ _ hm => exact wait hm (List.mem_of_getElem? h5)
  | lead v0 v1 cs m _ _ hm =>
    rcases j' with _ | j'
    · exfalso
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h5; subst h5
      have := List.mem_of_getElem? h6
      simp only [List.mem_cons, Ev.acc.injEq, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl <;> cases hb
    · exact wait hm (List.mem_of_getElem? (by simpa using h5))

/-- The first lane of a block that has come to the free has freed. -/
theorem freed_at (h : W.Comes u 5771 0) (h0 : ln u = 0) : ∃ (i : Nat) (e : W.E) (v : Val), W.pc u i = 5771 ∧ W.H.ev e = .own u (u, i) 2 (.acc (freeA k (ld u.1) (rk u) v)) := by
  obtain ⟨i, hi, hp, hpc, -, h⟩ := h
  obtain ⟨rc, rest, hr, h1, h2⟩ := free_here hi hp hpc h
  cases h1 with
  | lane _ hn => exact absurd h0 hn
  | lead v0 v1 cs m =>
    have hm : ownAt W.X.all u i 2 0 = some (.acc (freeA k (ld u.1) (rk u) v0)) := (own_of hr).2 (by rw [h2 0 (by simp)]; rfl)
    rcases h with hd | ⟨j, a, hh, hno⟩
    · obtain ⟨e, he⟩ := hd hm; exact ⟨i, e, v0, hpc, he⟩
    · obtain ⟨v, rfl⟩ := hh.free hno hpc
      have hj : 2 < j := by
        obtain ⟨m', h3⟩ := hh.at_
        have h3 := (own_of hr).1 h3
        obtain ⟨-, -, rc', hr', hv, -⟩ := hh.wait hno
        obtain rfl := Option.some.inj (hr.symm.trans hr')
        obtain ⟨hl, ha, hn⟩ := at5771 hr hpc
        obtain ⟨x, told, pick, rest, ok, h4, h5⟩ := dealloc_rest W.set (W.nx hr) hv hl ha hn
        obtain ⟨j', rfl, -, -⟩ := hh.own_stage hno hr h4 ((W.nx hr).whole hl rfl)
        rcases j' with _ | j'
        · exfalso
          rw [h2 0 (by simp)] at h3
          rcases m' with _ | _ | m' <;> simp at h3
        · omega
      obtain ⟨e, he⟩ := hh.before hj hm
      exact ⟨i, e, v0, hpc, he⟩

/-- **Nobody halts at the free**, if the pair's other block has come to it. -/
theorem no_5399 (S : W.Stopped) (H : ∀ u : Thread k, wp u = 8 → W.Comes u 5771 0) (hpc : W.pc t i = 5771) : ¬W.Rests t i := by
  rintro ⟨j, a, h, hno⟩
  obtain ⟨v2, rfl⟩ := h.free hno hpc
  have hct := W.set.cta t
  have hrk := rk_lt t
  -- the other block's free
  obtain ⟨u, u1, u2, u3⟩ := W.thread (ld t.1 + (1 - rk t)) 8 0 (by unfold ld; omega) (by decide) (by decide)
  have hru : rk u = 1 - rk t ∧ ld u.1 = ld t.1 := by unfold rk ld at *; rw [u1]; omega
  obtain ⟨iu, f, vf, hpcu, hf⟩ := freed_at (H u u2) u3
  rw [hru.2] at hf
  have wf : W.H.Writes f := by simp [Exec.Writes, Exec.acc?, hf, Op.writes]
  have lf : W.H.In f (k.own (.alloc (ld t.1) 2)) := in_alloc hf rfl
  have fv := free_val hf hru.2 hpcu u3
  have hf1 := freed_held (rk u) (by omega)
  -- the word's last write says so
  have key : ∀ w, W.LastW w (k.own (.alloc (ld t.1) 2)) → (Cond.freed (rk u) 0 16).eval (W.H.wv w) = some true := fun w hw => by
    have hi := not_init_last hw wf lf (not_init_own hf)
    have hne : w ≠ f → W.H.co f w := fun hne => (W.ha.wf.co_total f w wf hw.1 ⟨_, lf, hw.2.1⟩ (Ne.symm hne)).resolve_right (hw.2.2 f wf lf)
    by_cases hwf : w = f
    · subst hwf
      rcases fv with ⟨-, h1⟩ | ⟨-, h1, -⟩ <;> rw [h1]
      exacts [hf1.1, hf1.2]
    have hco := hne hwf
    cases au hw.2.1 hi with
    | grant h' hc' h1' h2' h3' =>
      exfalso
      have hcau := (grant_free h' h1' hf hpcu (free_alloc hf) (hc'.trans hru.2.symm)).cause hwf (proxy_own h' (by simp)) (proxy_own hf (by simp)) ((adr_mine h').trans (adr_mine hf).symm)
      exact W.ha.co_cycle hco (W.ha.co_of_cause hw.1 wf ⟨_, hw.2.1, lf⟩ hwf hcau)
    | @free u' i' v' h' hc' h1' h2' =>
      rcases free_val h' hc' h1' h2' with ⟨rfl, -⟩ | ⟨-, h1, -⟩
      · -- it has read the grant, though the other's free lies between
        exfalso
        obtain ⟨s, hs⟩ := W.ha.wf.rf_total w _ (by simp [Exec.Reads, Exec.acc?, h', Op.reads]) hw.2.1
        obtain ⟨s1, -, s2, -⟩ := W.ha.wf.rf_wf _ _ _ hs
        obtain ⟨c1, c2⟩ := W.ha.rmw_source hs hw.1
        have between : W.H.co s f → False := fun h1 => c2 f (.of_obj hf h' rfl rfl) ⟨h1, hco⟩
        by_cases hsi : W.H.IsInit s
        · exact between (W.ha.wf.co_init s f hsi wf ⟨_, s2, lf⟩ fun e => not_init_own hf (e ▸ hsi))
        cases au s2 hsi with
        | grant q q1 q2 q3 q4 =>
          have hne : s ≠ f := by rintro rfl; rw [hf] at q; simp at q
          exact between (W.ha.co_of_cause s1 wf ⟨_, s2, lf⟩ hne ((grant_free q q2 hf hpcu (free_alloc hf) (q1.trans hru.2.symm)).cause hne (proxy_own q (by simp)) (proxy_own hf (by simp)) ((adr_mine q).trans (adr_mine hf).symm)))
        | @free u2 i2 v3 q q1 q2 q3 =>
          have cta : ∀ {x y : Thread k}, ld x.1 = ld y.1 → rk x = rk y → x.1.val = y.1.val := fun h1 h2 => by unfold ld rk at *; omega
          by_cases hr2 : rk u2 = rk u
          · obtain rfl := free_one q q2 q3 hf hpcu u3 (cta (q1.trans hru.2.symm) hr2) (.inl ⟨⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩⟩)
            have hv := read_at hs (by rcases fv with ⟨-, h1⟩ | ⟨-, h1, -⟩ <;> rw [h1] <;> rfl)
            have hr : W.H.rv w = heldV false false := by simp [Exec.rv, Exec.acc?, h', Op.mapR, Op.rv?]
            rw [hr] at hv
            rcases fv with ⟨-, h1⟩ | ⟨-, h1, -⟩ <;> rw [h1] at hv <;> revert hv
            · exact (by decide : ∀ r < 2, heldV false false ≠ heldV (r == 0) (r == 1)) _ (by omega)
            · decide
          · -- it is its own source
            have hr3 : rk u2 = rk u' := by
              have hr4 : rk u' ≠ rk u := fun hr => hwf (free_one h' h1' h2' hf hpcu u3 (cta (hc'.trans hru.2.symm) hr) (.inl ⟨⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩⟩))
              have := rk_lt u2; have := rk_lt u'; have := rk_lt u; omega
            obtain rfl := free_one q q2 q3 h' h1' h2' (cta (q1.trans hc'.symm) hr3) (.inl ⟨⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩⟩)
            exact W.ha.rf_self hs hi
        | wait q => simp [Exec.Writes, Exec.acc?, q, Op.writes, Op.mapR] at s1
      · rw [h1]; exact hf1.2
    | wait h' => have := hw.1; simp [Exec.Writes, Exec.acc?, h', Op.writes, Op.mapR] at this
  obtain ⟨v, h1, h2⟩ := h.fails
  have hfp : ∀ l, l ∈ (waitA k (ld t.1) (1 - rk t) v2).fp.map k.byte ↔ l = k.own (.alloc (ld t.1) 2) := fun l => by
    rw [map_lone (by intro l hl; rw [List.mem_singleton.1 hl]; infer_instance)]; exact List.mem_singleton
  obtain ⟨w, hw⟩ := S.last_ (k.own (.alloc (ld t.1) 2))
  have ho : (W.H.wv w).obj = true := by have := key w hw; cases hx : W.H.wv w <;> rw [hx] at this <;> first | rfl | cases this
  obtain ⟨w', l', ⟨h3, h4⟩, h5⟩ := h1.object_source (h1.obj_of (w := w) (l := k.own (.alloc (ld t.1) 2)) ⟨(hfp _).2 rfl, hw⟩ ho)
  rw [(hfp l').1 h3] at h4
  have h6 := key w' h4
  rw [h5, hru.1] at h6
  simp [Op.withVal, Op.answers, h6] at h2
end World
end Lachesis.MegaMoeEightGpus

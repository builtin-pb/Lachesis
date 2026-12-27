import Kernels.GatedDelta.TruthCopy
import Proofs.Kit.Input

/-! # Global writes stay off the inputs

Along what precedes what, every copy of the output warp has read a whole map of at most the output's rows. -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

theorem before_induction {I : Ids} [I.One] {E : Type} {G : Exec I E} (ha : G.Admitted) (finite : Set.Finite {e | ¬G.IsInit e})
    {P : E → Prop} (step : ∀ x, (∀ y, G.Before y x → ¬G.IsInit y → P y) → P x) (e : E) : P e := by
  classical
  let A := finite.toFinset
  let prior := fun e => A.filter (G.Before · e)
  refine (measure fun x => (prior x).card).wf.induction e ?_
  intro x ih
  apply step
  intro y hy hni
  apply ih
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun sub => ?_⟩
  · obtain ⟨hm, hb⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hm, hb.trans hy⟩
  · have hm : y ∈ A := finite.mem_toFinset.mpr hni
    exact ha.time.1 y (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hm, hy⟩))).2

namespace History
variable {H : History k d} {t L : Thread k} {n i j : Nat} {r : Rec}

/-- The lane that the warp of a thread elects. -/
theorem exists_leader (H : History k d) (t : Thread k) : ∃ L : Thread k, L.1 = t.1 ∧ wp L = wp t ∧ leads k L := by
  have h1 := H.wp_lt t
  have h2 := H.setup.nthreads
  have hl : k.leader t.1 (wp t) full % 32 < 32 := Nat.mod_lt _ (by decide)
  have e1 : (32 * wp t + k.leader t.1 (wp t) full % 32) / 32 = wp t := by omega
  have e2 : (32 * wp t + k.leader t.1 (wp t) full % 32) % 32 = k.leader t.1 (wp t) full % 32 := by omega
  have hb : 32 * wp t + k.leader t.1 (wp t) full % 32 < k.nthreads := by omega
  refine ⟨(t.1, ⟨_, hb⟩), rfl, e1, ?_⟩
  change k.leader t.1 ((32 * wp t + k.leader t.1 (wp t) full % 32) / 32) full % 32 = (32 * wp t + k.leader t.1 (wp t) full % 32) % 32
  rw [e1, e2]

theorem leads_eq {u : Thread k} (hc : u.1 = L.1) (hw : wp u = wp L) (h1 : leads k u) (h2 : leads k L) : u = L := by
  refine Prod.ext hc (Fin.ext ?_)
  unfold leads at h1 h2
  rw [hc, hw, h2] at h1
  have := Nat.div_add_mod u.2.val 32
  have := Nat.div_add_mod L.2.val 32
  change u.2.val / 32 = L.2.val / 32 at hw
  change L.2.val % 32 = u.2.val % 32 at h1
  omega

theorem seed_pcs : seedLines.all (fun p => lineMap p != 3 || (Nat.ble 6434 p && Nat.blt p 6450)) = true := by decide +kernel

theorem out_all (hL : leads k t) (hi : i ≤ (H.runs t).length) (past : H.Past t i) (hlt : (H.st t i).pc < Site.length) (hp : inS [(6458, 7515)] (H.st t i).pc = true) :
    ∀ e < 16, ∃ j < i, H.Seeds t 3 j ∧ seedOff (H.st t j).pc ≤ e ∧ e < seedOff (H.st t j).pc + 4 := by
  intro e he
  have w := at_out hi past le_rfl (by rw [inS_iff] at hp ⊢; simp at hp ⊢; omega)
  obtain ⟨-, s, h1, h2⟩ := out_seeded hL hi past (H.out_well w past) hlt hp
  have h3 := List.all_eq_true.1 (List.all_eq_true.1 seeds_all 3 (List.mem_finRange _)) e (List.mem_range.2 he)
  obtain ⟨p, h4, h5⟩ := List.any_eq_true.1 h3
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq] at h5
  have h6 := List.all_eq_true.1 seed_pcs p h4
  simp only [h5.1.1, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h6
  have h7 := h2 (p - 6434) (by omega)
  rw [show 6434 + (p - 6434) = p by omega] at h7
  exact ⟨s + 1 + (p - 6434), by omega, ⟨by rw [h7]; exact h4, by rw [h7]; exact h5.1.1, by omega⟩, by rw [h7]; omega, by rw [h7]; omega⟩

/-- Copies stay in the output; edits of its map read it whole. -/
theorem copies_edits (H : History k d) (x : H.E) :
    (∀ t i l, H.Copy t i x l → ∃ y < Arr.out.size k, k.allocLoc 1 (Arr.out.addr k + y) = some l) ∧
    ∀ L i p z, H.Edits L 3 i → H.X.ev x = .own L (L, i) p z → ∃ v, H.X.rv x = .num v ∧ k.mapOf v = some (view k 3 (H.dimAt L 3 i)) := by
  have s := H.setup
  have wf := H.ok.wf
  refine before_induction H.ok H.graph.finite_noninitial (P := fun x => (∀ t i l, H.Copy t i x l → ∃ y < Arr.out.size k, k.allocLoc 1 (Arr.out.addr k + y) = some l) ∧
    ∀ L i p z, H.Edits L 3 i → H.X.ev x = .own L (L, i) p z → ∃ v, H.X.rv x = .num v ∧ k.mapOf v = some (view k 3 (H.dimAt L 3 i))) ?_ x
  intro x ih
  have lead : ∀ {u : Thread k} {i p z} {e : H.E}, (H.Seeds u 3 i ∨ H.Edits u 3 i) → H.X.ev e = .own u (u, i) p z → wp u = 11 ∧ leads k u := by
    intro u i p z e hs he
    have past := H.past_of he
    have hlen : i < (H.runs u).length := by rcases hs with h | h <;> exact h.2.2
    have h1 : 6426 ≤ (H.st u i).pc ∧ (H.st u i).pc ≤ 7595 := by
      rcases hs with h | h
      · have := (lines3 h.2.1).1 h.1; omega
      · have := (lines3 h.2.1).2 h.1; omega
    have w := at_out hlen.le past le_rfl (by rw [inS_iff]; simp; omega)
    exact ⟨w, leader (List.getElem?_eq_getElem hlen) (H.out_well w past) (List.mem_append.2 (hs.imp (·.1) (·.1)))⟩
  have src : ∀ {y : H.E}, (∀ w l, H.X.rf w l y → H.X.Before w x) → ∀ {c : Fin k.nctas} {L : Thread k}, L.1 = c → wp L = 11 → leads k L → H.X.fp y = gl k (work k c 3) 128 → ∀ w l, H.X.rf w l y →
      H.X.IsInit w ∨ ∃ j, (H.Seeds L 3 j ∨ H.Edits L 3 j) ∧ ∃ p z, H.X.ev w = .own L (L, j) p z := by
    intro y hy c L hc hw hL hfp w l rf
    have h1 := wf.rf_wf _ _ _ rf
    have hl : l ∈ gl k (work k c 3) 128 := by have := h1.2.2.2; unfold Exec.In at this; rwa [hfp] at this
    rcases map_writer (q := 3) h1.1 h1.2.2.1 hl with h | ⟨u, hu, i, hs, p, z, he⟩ | ⟨u, i, hcp⟩
    · exact .inl h
    · obtain ⟨h2, h3⟩ := lead hs he
      obtain rfl := leads_eq (hu.trans hc.symm) (h2.trans hw.symm) h3 hL
      exact .inr ⟨i, hs, p, z, he⟩
    · by_cases hi : H.X.IsInit w
      · exact .inl hi
      exfalso
      obtain ⟨y', hy', e⟩ := (ih w (hy w l rf) hi).1 u i l hcp
      obtain ⟨j, hj, e'⟩ := mem_gl hl
      have := KLaunch.allocLoc_inj e e'
      have b := s.work_bounds c.isLt (j := 3) (by decide)
      rcases s.host.apart .out (by decide) .work (by decide) with hh | hh <;> omega
  have prev : ∀ {y : H.E}, (∀ w l, H.X.rf w l y → H.X.Before w x) → ∀ {L : Thread k} {b}, ∀ i < b, H.Edits L 3 i → ∀ e p z, H.X.ev e = .own L (L, i) p z → (∃ l, H.X.rf e l y) → ∃ v, H.X.rv e = .num v ∧ k.mapOf v = some (view k 3 (H.dimAt L 3 i)) := by
    intro y hy L b i _ hed e p z he ⟨l, rf⟩
    exact (ih e (hy e l rf) (by simp [Exec.IsInit, he])).2 L i p z hed he
  have self : ∀ w l, H.X.rf w l x → H.X.Before w x := fun w l rf => .single (.inr (.inr ⟨l, rf⟩))
  constructor
  · intro t i l hcp
    obtain ⟨line, past, s1, f, v, m, xs, sh, ps, g, hs, -, hf, dep, hv, hby, hg, hloc, hlen⟩ := hcp
    have w := at_out hlen.le past le_rfl (by rcases copy_lines line with h | h <;> rw [h] <;> rfl)
    obtain ⟨L, hc, hw, hL⟩ := H.exists_leader t
    obtain ⟨b, hb, pb, hpc, -, before, after⟩ := copy_round line past hlen hs hf hc hw
    have before_f : ∀ w l, H.X.rf w l f → H.X.Before w x := fun w l rf => .tail (.single (.inr (.inr ⟨l, rf⟩))) (.inr dep)
    have wL : wp L = 11 := hw.trans w
    have hfp : H.X.fp f = gl k (work k t.1 3) 128 := by simp [Exec.fp, hf, Ev.fp]
    have S : Sees (H := H) (L := L) (q := 3) b f := by
      refine ⟨by simp [Exec.Reads, Exec.acc?, hf, Op.reads], by rw [hfp, hc]; rfl, before, fun w l rf => ?_⟩
      rcases src before_f hc wL hL hfp w l rf with h | ⟨j, hs', p, z, he⟩
      · exact .inl h
      · refine .inr ⟨j, ?_, hs', p, z, he⟩
        by_contra h
        exact H.ok.cohCause _ _ (.inl ⟨l, rf⟩) (after j (by omega) hs' w p z he)
    have dims := out_dims hb.le pb
    obtain ⟨v', h1, h2⟩ := map_value S pb (out_all hL hb.le pb ((H.st_tape L).lt H.setup (List.getElem?_eq_getElem hb)) (by rw [hpc]; rfl)) (fun i j a b _ _ => out_order i j a b) dims (prev before_f)
    have h3 : H.X.rv f = .num v := by simp [Exec.rv, Exec.acc?, hf, Op.rv?]
    rw [h1] at h3; cases h3
    rw [h2] at hv; cases hv
    obtain ⟨d1, d2⟩ := dimAt_ok dims
    obtain ⟨y, hy, rfl⟩ := store_out d1 d2 hby hg
    exact ⟨y, hy, hloc⟩
  · intro L i p z hed he
    obtain ⟨h2, h3⟩ := lead (.inr hed) he
    have past := H.past_of he
    obtain ⟨_, _, rfl, rfl⟩ := edit_own hed he
    have S := edit_sees hed he (src self rfl h2 h3 (by simp [Exec.fp, he, Ev.fp]))
    have h1 := (lines3 hed.2.1).2 hed.1
    exact map_value S past (out_all h3 hed.2.2.le past ((H.st_tape L).lt H.setup (List.getElem?_eq_getElem hed.2.2)) (by rw [inS_iff]; simp; omega))
      (fun i j a b _ _ => out_order i j a b) (out_dims hed.2.2.le past) (prev self)

/-- **Global writes stay off the host's inputs**, whatever anybody is told, also past failed lines. -/
theorem inputs (H : History k d) {w : H.E} {l : Loc} (hw : H.X.Writes w) (hi : ¬H.X.IsInit w) (hl : H.X.In w l)
    (hg : H.X.space l = .global) : ∀ x : Arr, x ∉ [Arr.out, .pool, .work] → ∀ j < x.size k, k.allocLoc 1 (x.addr k + j) ≠ some l := by
  intro x hx j hj e
  have s := H.setup
  have key : ∃ y ∈ [Arr.out, .pool, .work], ∃ m < y.size k, k.allocLoc 1 (y.addr k + m) = some l := by
    obtain ⟨t, i, r, hr, past, hp, gd, h⟩ := H.writer hw hi hl hg
    have hp' := hp
    simp only [List.mem_append] at hp
    rcases h with ⟨m, j', b, he, hb, hlb, -⟩ | ⟨s1, c, u, j', b, he, hb, hlb, hbw, z, hs⟩
    · have inwork : ∀ q < 4, ∀ {a n : Nat}, a + n ≤ 128 → l ∈ gl k (work k t.1 q + a) n → ∃ y ∈ [Arr.out, .pool, .work], ∃ m < y.size k, k.allocLoc 1 (y.addr k + m) = some l := by
        intro q hq a n han hl
        obtain ⟨m, hm, e⟩ := mem_gl hl
        have b := s.work_bounds t.1.isLt hq
        exact ⟨.work, by decide, work k t.1 q + a + m - Arr.work.addr k, by omega, by rw [← e]; congr 1; omega⟩
      rcases hp with ((hp | hp) | hp) | hp
      · obtain ⟨y, hy, e⟩ := store_in hr past hp hb l hlb
        exact ⟨.pool, by decide, y, hy, e⟩
      · obtain ⟨q, hq, -, e, he, hfp⟩ := seed_in hr past hp hb
        exact inwork q hq (a := 8 * e) (by omega) (hfp ▸ hlb)
      · obtain ⟨q, hq, -, hfp⟩ := edit_at hr past hp hb
        exact inwork q hq (a := 0) (by omega) (hfp ▸ hlb)
      · exfalso
        have hf := List.all_eq_true.1 copies_form _ hp
        split at hf
        · rename_i a src cs hln
          obtain ⟨_, _, st⟩ := own_step hr hb gd
          rw [hln] at st
          obtain ⟨⟨rest, how, hrest⟩, -⟩ := cpBulk_own st
          obtain ⟨st', h1, h2⟩ := bind_getElem_mem hb
          have h1 := List.mem_of_getElem? h1
          have h2 := List.mem_of_getElem? h2
          rw [how] at h1
          rcases List.mem_cons.1 h1 with rfl | h1
          · obtain ⟨_, -, h⟩ := List.mem_map.1 h2; cases h
          · rw [hrest _ h1, List.mem_singleton] at h2; cases h2
        · cases hf
    · exact ⟨.out, by decide, (copies_edits H w).1 t i l (copy_of hr past (unit_line hr hp' gd hb) he hw hb hlb hbw hs)⟩
  obtain ⟨y, hy, m, hm, e'⟩ := key
  have := KLaunch.allocLoc_inj e e'
  have hne : y ≠ x := by rintro rfl; exact hx hy
  rcases s.host.apart y hy x hne with hh | hh <;> omega

theorem bytes4_lt (f : Nat → Nat) (this : ∀ j, f j < 256) : ((List.range 4).map fun j => f j * 256 ^ j).sum < 4294967296 := by
  have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  omega
theorem word_lt (k : KLaunch) (a : Nat) : k.word a < 4294967296 := by
  unfold KLaunch.word
  generalize k.allocs.find? _ = o
  cases o with
  | none => rw [Option.map_none, Option.getD_none]; norm_num
  | some A => rw [Option.map_some, Option.getD_some]; exact bytes4_lt (fun j => ((A.init (a - A.base + j)).map Fin.val).getD 0) fun j => by cases A.init (a - A.base + j) <;> simp

/-- **A load of the host's word** returns it. -/
theorem given (H : History k d) {e : H.E} {t : Thread k} {i p a : Nat} {v : Val} (he : H.X.ev e = .own t (t, i) p (.acc ⟨gl k a 4, .read .weak .ret v⟩))
    {x : Arr} (hx : x ∉ [Arr.out, .pool, .work]) (h1 : x.addr k ≤ a) (h2 : a + 4 ≤ x.addr k + x.size k) (n : Nat) : v.loaded 4 n = k.word a := by
  have s := H.setup
  have hh := s.wordHolds (s.host.written x hx) h1 h2
  obtain ⟨-, hlen, hget⟩ := s.gl_get (s.buffer x) h1 h2
  have honly : ∀ w l, H.X.rf w l e → H.X.IsInit w := by
    intro w l hrf
    by_contra hi
    have hwf := H.ok.wf.rf_wf w l e hrf
    have hin := hwf.2.2.2
    simp only [Exec.In, Exec.fp, he, Ev.fp] at hin
    obtain ⟨j, hj, hl⟩ := mem_gl hin
    have hg : H.X.space l = .global := by
      obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte hl
      rw [H.graph.space]; rfl
    exact H.inputs hwf.1 hi hwf.2.2.1 hg x hx (a + j - x.addr k) (by omega) (by rw [show x.addr k + (a + j - x.addr k) = a + j by omega]; exact hl)
  obtain ⟨y, rfl, hy⟩ := load_of_inits H.graph H.ok he (a := k.word a)
    (fun b l hb => by
      obtain ⟨hb, hl⟩ := (hget b l).1 hb
      exact KLaunch.Holds.init s.admits hh hb hl) honly
  rw [hlen] at hy
  have hw := word_lt k a
  simp only [Val.loaded]
  rw [show (2 : Nat) ^ (8 * 4) = 256 ^ 4 by norm_num, hy, Nat.mod_eq_of_lt (by norm_num; exact hw)]

end History
end Lachesis.GatedDelta

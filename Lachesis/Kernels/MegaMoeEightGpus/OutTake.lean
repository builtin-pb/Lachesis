import Kernels.MegaMoeEightGpus.OutAddr
import Kernels.MegaMoeEightGpus.UseE

/-!
# The results that the last part reads (`Rooms.taken_`)

A copy brings 7,168 bytes of one of its row's seven copies. The shared expert's are the rank's own; for the others the warp's lanes have waited, before its barrier, until the expert's rank has said that it has stored: line 5857. The fence behind that barrier, 5859, puts the copies behind these waits. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem d5859 : domOk 5859 [(5860, 6483)] = true := by decide +kernel
theorem fence5859 : line 5859 = (none, .fence (.proxy (.sp .global))) := by decide +kernel

private theorem run_bytes {ev : Env Nat Loc} {s : State} {dw sw : Win} {vd vs : Nat} {M : Option Tmap} {n : Src Nat} {ps : List (Option Nat × Nat)} (h : ev.copies s dw sw vd vs M (.bytes n) = some ps) {x : Nat} (hn : s.val ev n = some x) : ∀ p ∈ ps, ∃ j < x % 2 ^ 32, p = (some (vs + j), vd + j) := by
  simp only [Env.copies] at h
  obtain ⟨y, hy, h⟩ := bind_iff.1 h
  rw [hn] at hy; cases hy
  obtain ⟨_, -, h⟩ := bind_iff.1 h
  obtain rfl := (Option.some.inj h)
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
  exact ⟨j, List.mem_range.1 hj, rfl⟩

/-- Whatever comes to the results by an operand is a store. -/
theorem high_stores : (allL.all fun x => Nat.ble x.2.2.2 1965103872 || match line x.1 with | (none, .st ..) => true | _ => false) = true := by decide +kernel

namespace World
/-- What the uses of the output's addresses and of 5857's ask of the last part. -/
theorem cp_tails (W : World k C) : Tails W := fun hi hp _ _ _ _ hpc hl => tail_src hi hp hpc hl
theorem fetches (K : Experts W) : Fetches W := fun hi hp hpc => fetch_at K hi hp hpc
/-- A store's accesses are writes. -/
theorem store_writes {ρ : Valuation} {s s' : State} {r : Rec} {t : Thread k} (N : Nx (env k t) ρ s r s') (hv : Valid (env k t) s r s') {sm : Strength Wr} {sp : Win} {w : Nat} {a : Src Nat} {xs : List (Src Nat)} (hl : line s.pc = (none, .st sm sp w a xs)) {st : List (Ev Loc)} (hst : st ∈ r.own) {b : Access Loc Empty .thread} (hb : Ev.acc b ∈ st) : ∃ s v, b.op = .write s v := by
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, -, _, -, _, -, h, -⟩ := h
  rw [← h, List.mem_singleton] at hst
  subst hst
  obtain ⟨_, -, h1⟩ := List.mem_map.1 hb
  injection h1 with h1; rw [← h1]; exact ⟨_, _, rfl⟩
/-- **What reads a result is a copy at 5892 or 6047.** -/
theorem only_tail (T : ∀ (t : Thread k) i, i < (W.runs t).length → W.Past t i → Told' W t i) {e : W.E} (hM : W.Mine e) (hmo : W.H.IsMemOp e) (hw : ¬W.H.Writes e) {q o : Nat} (hq : q < 8) (ho : 1965103872 ≤ o) (hl : W.H.In e (bufOf q o)) :
    ∃ (t : Thread k) (i : Nat) (i0 : W.E) (b : Access Loc W.E .unit) (c : AsyncOp), W.H.ev e = .unit i0 b ∧ W.H.ev i0 = .own t (t, i) 0 (.issue c) ∧ (W.pc t i = 5892 ∨ W.pc t i = 6047) := by
  have own8 : ∀ x : Arr, q ≠ tensorMem k x := fun x => by unfold tensorMem MegaMoeEightGpus.own; omega
  rcases W.touches W.cp_tails T hM hmo hl with ⟨t, i, j, a, L, h8, -, x, hx, h1, h2, h3, h4⟩ | ⟨_, _, _, _, _, hm, _⟩ | ⟨t, i, i0, b, c, ev, ev0, lt, hp, ln, hr, site⟩ | ⟨i0, b, ev, hw', hm, site⟩
  · exfalso
    have h5 := List.all_eq_true.1 high_stores x hx
    rw [Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h5
    have h5 := h5.resolve_left (by omega)
    rw [h1] at h5
    obtain ⟨rc, hr, hv, st, h6, h7⟩ := L.has
    split at h5
    · rename_i heq
      obtain ⟨m, v, hop⟩ := store_writes (W.nx hr) hv (heq : line (W.st t i).pc = _) h6 h7
      exact hw (by simp [Exec.Writes, Exec.acc?, L.ev, hop, Op.writes, Op.mapR])
    · cases h5
  · exact absurd hm (own8 _)
  · refine ⟨t, i, i0, b, c, ev, ev0, ?_⟩
    rcases site with ⟨-, -, h, h'⟩ | ⟨h, -⟩ | ⟨-, h | h⟩ | ⟨x, -, h⟩
    · omega
    · exact h
    · unfold At.token At.sharedInner at h; omega
    · omega
    · exact absurd h (own8 _)
  · exact absurd hw' hw

/-- **Event `e` is what a copy of the last part reads**: issued by `i0`, record `i` of thread `t`. -/
structure Brings (W : World k C) (e : W.E) (t : Thread k) (i : Nat) (i0 : W.E) (c : AsyncOp) (fp : List Loc) (v : Val) : Prop where
  lt : i < (W.runs t).length
  past : W.Past t i
  line : W.pc t i = 5892 ∨ W.pc t i = 6047
  ev : W.H.ev e = .unit i0 ⟨fp, .read .weak (.feed .src) v⟩
  root : W.H.ev i0 = .own t (t, i) 0 (.issue c)
  plain : c.tcgen05 = false ∧ c.asyncProxy = true
  /-- Its places, as the launch names them. -/
  places : ∀ l ∈ fp, ∃ δ < 7168, l = k.own (.heap k.r (resultAt (copyAt W t i) (W.ρ t i 164000 / 2) (7168 * (W.ρ t i 164000 % 2) + δ)))

/-- **Whoever reads a result is such a copy.** -/
theorem brings (K : Experts W) (T : ∀ (t : Thread k) i, i < (W.runs t).length → W.Past t i → Told' W t i) {e : W.E} (hM : W.Mine e) (hmo : W.H.IsMemOp e) (hw : ¬W.H.Writes e) {q o : Nat} (hq : q < 8) (ho : 1965103872 ≤ o) (hl : W.H.In e (bufOf q o)) : ∃ t i i0 c fp v, Brings W e t i i0 c fp v := by
  obtain ⟨t, i, i0, b, c, ev, ev0, hpc⟩ := only_tail T hM hmo hw hq ho hl
  rcases W.reaches hM hmo hl with ⟨_, _, _, _, _, _, ev', _⟩ | ⟨t', i', i0', b', c', dst, src, sz, mb, ev', ev0', hc, lt, hp, ln, shape, src_, all, fp⟩ | ⟨t', i', i0', b', c', q, un, rc, dst, src, sz, ev', ev0', -, -, -, -, -, ln, -, -, -⟩
  · rw [ev] at ev'; cases ev'
  swap
  · rw [ev] at ev'; cases ev'
    rw [ev0] at ev0'
    obtain ⟨n, -, -, h1, -⟩ := own_pos ev0
    injection ev0' with h1 h2
    injection h2 with h2 h3
    cases h2; subst h3
    rcases hpc with h | h <;> rw [h] at ln <;> cases ln
  rw [ev] at ev'; cases ev'
  rw [ev0] at ev0'
  injection ev0' with h1 h2 h3 h4
  injection h2 with h2 h5
  cases h2; subst h5
  injection h4 with h4; subst h4
  obtain ⟨v, hb⟩ := shape
  obtain ⟨⟨x, rfl, hx⟩, hsrc⟩ := tail_from lt hp hpc ln
  obtain ⟨vd, vs, ps, hvd, hvs, hps, hf⟩ := src_
  rw [hsrc] at hvs; cases hvs
  refine ⟨t, i, i0, c, b.fp, v, lt, hp, hpc, by rw [ev, ← hb], ev0, ⟨hc, ?_⟩, fun l hl => ?_⟩
  · obtain ⟨t2, i2, u, j', rc, b0, x0, hr, h3, h0, -⟩ := unit_pos ev (.inr ⟨_, _, _, _, ev0⟩)
    rw [ev0] at h0
    injection h0 with a1 a2 a3 a4
    injection a2 with a2 a5
    cases a2; subst a5
    obtain ⟨hv, -⟩ := unit_valid hr h3
    obtain ⟨_, _, vm, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, hrec⟩ := bulk_rec W.set (W.nx hr) hv ln
    obtain ⟨i3, n, rc', e1, e2, e3⟩ := own_pos ev0
    cases e1
    rw [hr] at e2; cases e2
    rw [hrec] at e3
    simp only [List.getElem?_cons_zero, Option.bind_some] at e3
    cases n with
    | succ n => simp at e3
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq, Ev.issue.injEq] at e3; rw [← e3]; split <;> rfl
  · obtain ⟨p, hpp, g, hg, hloc⟩ := hf l hl
    obtain ⟨δ, hδ, rfl⟩ := run_bytes hps hx p hpp
    cases hg
    refine ⟨δ, hδ, ?_⟩
    obtain ⟨-, -, hh, -⟩ := half_is lt.le hp (by omega)
    have h6 : copyAt W t i ≤ 6 := by rcases copyAt_is lt.le hp hpc with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
    obtain ⟨-, -, -, -, hR⟩ := out_room W
    have hloc' : (k.ℓ.allocLoc 1 (C.buffer k.r k.r + resultAt (copyAt W t i) (W.ρ t i 164000 / 2) (7168 * (W.ρ t i 164000 % 2) + δ))).map k.own = some l := by
      rw [← W.set.global t, ← hloc]; unfold resultAt; congr 1; omega
    obtain ⟨A, a1, a2, a3⟩ := W.set.alloc_buf W.set.gpu
    obtain ⟨-, -, -, -, -, -, -, -, hdis, -⟩ := W.set.admits
    have ho : resultAt (copyAt W t i) (W.ρ t i 164000 / 2) (7168 * (W.ρ t i 164000 % 2) + δ) + 1 ≤ A.size := by
      have : δ < 7168 := hδ
      rw [a3]; unfold resultAt At.size; omega
    rw [← a2, allocLoc_eq k.ℓ a1 (by omega) (by omega) (Nat.mod_one _) Nat.one_pos fun b B hB hne => hdis b k.r B A hB a1 hne, Nat.add_sub_cancel_left] at hloc'
    exact (Option.some.inj hloc').symm

theorem Brings.in_ {e i0 : W.E} {t : Thread k} {i : Nat} {c : AsyncOp} {fp : List Loc} {v : Val} (B : Brings W e t i i0 c fp v) {l : Loc} (hl : W.H.In e l) : ∃ δ < 7168, l = bufOf k.r (resultAt (copyAt W t i) (W.ρ t i 164000 / 2) (7168 * (W.ρ t i 164000 % 2) + δ)) := by
  unfold Exec.In at hl
  rw [fp_unit B.ev] at hl
  obtain ⟨l0, h1, rfl⟩ := List.mem_map.1 hl
  obtain ⟨δ, h2, rfl⟩ := B.places l0 h1
  refine ⟨δ, h2, ?_⟩
  change k.byte (k.own _) = _
  rw [k.byte_heap, W.set.host.memories k.r (by have := W.set.gpu; omega), ite_eq_left W.set.gpu]; rfl

/-- **Its results are there**: it comes behind the word of the rank that stored them, by a fence. -/
theorem Brings.behind (K : Experts W) {e i0 : W.E} {t : Thread k} {i : Nat} {c : AsyncOp} {fp : List Loc} {v : Val} (B : Brings W e t i i0 c fp v) (hp : copyAt W t i < 6) :
    C.expert k.j k.r (W.ρ t i 164000 / 2) (copyAt W t i) < 384 ∧ ∃ (d s : Fin 8) (r : W.E), d.val = k.r ∧ s.val = C.expert k.j k.r (W.ρ t i 164000 / 2) (copyAt W t i) / 48 ∧ W.X.ranks.fetch k.j d s r ∧ Behind_ W r e := by
  have hi := B.lt
  have hpi := B.past
  have hpc := B.line
  have T := W.way t
  obtain ⟨m, hm, h1, h2⟩ := ballot_row K hi.le hpi (by omega)
  have h3 : (W.ρ t i 46868 - 64).testBit (copyAt W t i) = true := by
    rcases copyAt_is hi.le hpi hpc with ⟨-, h⟩ | ⟨-, -, h⟩
    · omega
    · exact h
  rw [h1, Nat.add_sub_cancel_left] at h3
  have hx := (h2 _ hp).1 h3
  refine ⟨hx, ?_⟩
  -- the fence, in the same half row
  obtain ⟨j0, j1, j2, j3⟩ := T.since_dom d5859 hi.le (by change within _ (W.pc t i) = true; simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by change W.pc t i < tlen; unfold tlen; omega)
  have j2 : W.pc t j0 = 5859 := j2
  obtain ⟨g, hg⟩ := fence_there B.root j1 ((congrArg MegaMoeEightGpus.line j2).trans fence5859)
  have hrow : W.ρ t i 164000 = W.ρ t j0 164000 := T.hold (H := 5835) (v := 164000) (fun q hq ho => by
      have := List.all_eq_true.1 own5835 q (List.mem_range.2 hq)
      rw [ho] at this; simpa using this) (by decide) j1.le hi.le fun m a b h => by have := j3 m a b; rw [h] at this; cases this
  have hgt : W.H.tcgen05 g = false := by simp [Exec.tcgen05, hg]
  obtain ⟨d, s, r, f1, f2, f3, f4⟩ := fetched K hg hgt (by omega) hp (by rw [← hrow]; exact hx)
  have hit : W.H.tcgen05 i0 = false := by simp [Exec.tcgen05, B.root, B.plain.1]
  have hiss : W.H.issueOf e = some i0 := by simp [Exec.issueOf, B.ev]
  have sp : ∀ l, W.H.In e l → W.H.space l = .global := fun l hl => by obtain ⟨δ, -, rfl⟩ := B.in_ hl; exact space_global (X := W.X) _
  have hg : W.H.ev g = .own t (t, j0) 0 (.fence (.proxy (.sp .global))) := hg
  refine ⟨d, s, r, f1, by rw [hrow]; exact f2, f3, .inr ⟨g, f4, ⟨?_, ?_⟩, Later.path (.inr ⟨i0, hiss, po hg B.root (.inl j1)⟩) hgt ⟨by simp [Exec.tcgen05, B.ev], fun i' h => by rw [hiss] at h; cases h; exact ⟨hit, by simp [Exec.obj, Exec.acc?, B.ev, Op.obj]⟩⟩⟩⟩
  · refine List.mem_cons_of_mem _ (List.mem_singleton.2 ?_)
    simp only [Exec.originCta, B.ev, Exec.ctaOf, hg, B.root, Exec.thOf]
  · rw [hg]
    refine ⟨rfl, ?_, fun l hl => ⟨sp l hl, fun h => by cases h⟩⟩
    have hall : (⟨fp, .read .weak (.feed .src) v⟩ : Access Loc W.E .unit).fp.all (W.H.space · != .tmem) = true := by
      rw [List.all_eq_true]
      intro l hl
      obtain ⟨δ, -, rfl⟩ := B.places l hl
      rw [own_space]; rfl
    simp only [Exec.proxy, B.ev, Op.operand?, Op.obj, Exec.asyncOp, B.root]
    simp only [hall, B.plain.2]
    simp
    exact B.plain.2

/-- **`Rooms.taken_`.** -/
theorem taken_all (K : Experts W) (T : ∀ (t : Thread k) i, i < (W.runs t).length → W.Past t i → Told' W t i) {e : W.E} {q o : Nat} (hM : W.Mine e) (hw : ¬W.H.Writes e) (hmo : W.H.IsMemOp e) (hq : q < 8) (ho : 1965103872 ≤ o) (hl : W.H.In e (bufOf q o)) : q = k.r ∧ ∃ p i b, b < 14336 ∧ o = resultAt p i b ∧ i < k.rows ∧
    (p < 6 ∧ C.expert k.j k.r i p < 384 ∧ (∃ (d s : Fin 8) (r : W.E), d.val = k.r ∧ s.val = C.expert k.j k.r i p / 48 ∧ W.X.ranks.fetch k.j d s r ∧ Behind_ W r e) ∨ p = 6) := by
  obtain ⟨t, i, i0, c, fp, v, B⟩ := brings K T hM hmo hw hq ho hl
  obtain ⟨δ, h1, h2⟩ := B.in_ hl
  obtain ⟨-, -, hh, -⟩ := half_is B.lt.le B.past (by have := B.line; omega)
  obtain ⟨rfl, rfl⟩ : q = k.r ∧ o = _ := by unfold bufOf at h2; injection h2 with _ h2; injection h2 with a b; exact ⟨a, b⟩
  refine ⟨rfl, _, _, _, by omega, rfl, by omega, ?_⟩
  rcases copyAt_is B.lt.le B.past B.line with ⟨-, h⟩ | ⟨-, h, -⟩
  · exact .inr h
  · exact .inl ⟨h, B.behind K h⟩
end World
end Lachesis.MegaMoeEightGpus

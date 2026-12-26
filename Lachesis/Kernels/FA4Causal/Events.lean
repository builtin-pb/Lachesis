import Kernels.FA4Causal.Truth
import Kernels.FA4Causal.Story
import Proofs.Kit.Realizable.Front.LayoutLookup

/-! # The events of an execution, and the records they are of -/

namespace Lachesis.FA4Causal
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

theorem vlocate_home {V : Vars} {c' u al n : Nat} {s : Space} {l : Loc} (h : V.locate c' u s al n = some l) : ∀ nm c o v, l = .byte nm (some (c, v)) o → c = c' := by
  rintro nm c o v rfl
  unfold Vars.locate at h
  obtain ⟨v, -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · split at h <;> simp at h <;> exact h.2.1.1.symm
  · cases h

/-- A thread's own block's bytes and barriers are all of these that its lines touch. -/
theorem Setup.home (h : Setup k d q) (t : Thread k) {ins : Instr Reg} {wr : Bool} {l : Loc} (hp : Warp.Placed (env k d t) ins wr l) : (∀ nm c o v, l = .byte nm (some (c, v)) o → c = t.1.val) ∧ ∀ c b, l = .bar c b → c = t.1.val := by
  rcases hp with ⟨w, al, n, h1, -⟩ | ⟨b, rfl⟩ | ⟨m, rfl⟩ | h1 | h1
  · refine ⟨?_, fun c b e => ?_⟩
    · change k.locate d t.1 t.2 w al n = some l at h1
      have hin : (d.vars k.dyn).locateIn (k.clusters) t.1 t.2 w al n = some l → ∀ nm c o v, l = .byte nm (some (c, v)) o → c = t.1.val := by
        intro h1
        by_cases hg : w = .generic
        · subst hg
          rw [Vars.locateIn_generic] at h1
          split_ifs at h1 with h2
          · intro nm c o v e
            have := vlocate_home h1 nm c o v e
            have h3 := h2.2
            rw [show k.clusters.shape = k.cluster from rfl, h.vol, Nat.one_mul] at h3
            rwa [Nat.div_eq_of_lt h3, h.ctaOf] at this
          all_goals exact vlocate_home h1
        unfold Vars.locateIn at h1
        split at h1 <;> (try split_ifs at h1 with h2) <;> first
          | exact absurd rfl hg
          | (intro nm c o v e
             have := vlocate_home h1 nm c o v e
             rw [show k.clusters.shape = k.cluster from rfl, h.vol] at h2
             rwa [Nat.lt_one_iff.1 h2, h.ctaOf] at this)
          | exact vlocate_home h1
          | (cases h1; intro nm c o v e; cases e)
      have halloc : k.allocLoc al n = some l → ∀ nm c o v, l = .byte nm (some (c, v)) o → c = t.1.val := by
        intro h1
        obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h1
        intro nm c o v e; cases e
      simp only [KLaunch.locate] at h1
      split at h1
      all_goals first
        | exact hin h1
        | (split at h1
           · cases h1; exact hin ‹_›
           · exact halloc h1)
    · subst e; exact ((Realizable.Layout.locate h1).not_bar).elim
  · refine ⟨fun _ _ _ _ e => by simp [Warp.env_bar] at e, fun c b' e => ?_⟩
    rw [Warp.env_bar] at e; cases e; rfl
  · simp [Warp.env_round]
  · obtain rfl : l = .alloc t.1 1 := Option.some.inj (h1.symm.trans (alloc_eq h)); simp
  · obtain rfl : l = .wg t.1 (t.2 / 128) := (Option.some.inj h1).symm; simp

theorem by_at {c o n i : Nat} {l : Loc} : (by_ c o n)[i]? = some l ↔ i < n ∧ l = sm c (o + i) := by
  unfold by_
  rw [List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hj
    simp at h1 h2; subst h2; exact ⟨h1, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨i, List.getElem?_range h, rfl⟩

/-- **A load whose every byte comes from a write of the number `y`'s byte there** gives `y`, as far as it is wide. -/
theorem load_num {G : Exec (ids (Thread k) Nat Nat Loc) E} (h : G.Admitted) {e : E} (hr : G.Reads e) {fp : Fp} (hfp : G.fp e = fp) (y : Nat)
    (hsrc : ∀ (w : E) (l : Loc) (i : Nat), G.rf w l e → fp[i]? = some l → ∃ j n, G.wv w = .num n ∧ (G.fp w)[j]? = some l ∧ n / 256 ^ j % 256 = y / 256 ^ i % 256) (hsp : ∀ l ∈ fp, (G.space l).bits = 8) :
    ∃ x, G.rv e = .num x ∧ x % 256 ^ fp.length = y % 256 ^ fp.length := by
  have hin {w : E} {l : Loc} (hrf : G.rf w l e) : ∃ i : Nat, fp[i]? = some l := by
    have := (h.wf.rf_wf _ _ _ hrf).2.2.2
    rw [Exec.In, hfp] at this; exact List.mem_iff_getElem?.1 this
  rcases h.wf.rv_wf e hr with ⟨ho, w, l, hrf, hv⟩ | ⟨⟨x, hx, _⟩, hbytes⟩
  · obtain ⟨i, hi⟩ := hin hrf
    obtain ⟨j, n, hn, -⟩ := hsrc w l i hrf hi
    rw [hv, hn] at ho; cases ho
  refine ⟨x, hx, mod_of_bytes x y _ fun i hi' => ?_⟩
  have hl : fp[i]? = some fp[i] := List.getElem?_eq_getElem hi'
  have hsp' : (G.space fp[i]).bits = 8 := hsp fp[i] (List.getElem_mem hi')
  obtain ⟨w, hrf⟩ := h.wf.rf_total e fp[i] hr (by rw [Exec.In, hfp]; exact List.getElem_mem hi')
  obtain ⟨j, n, hn, hj, hb⟩ := hsrc w _ i hrf hl
  have := (hbytes w fp[i] hrf).2 i j (n / 256 ^ j % 256) (by rw [hfp]; exact hl) hj (by rw [hsp', hn, part_eight])
  rw [hsp', hx, part_eight, hb] at this
  exact Option.some.inj this

/-- An access of block `c`'s shared memory alone. -/
structure Lc {k : KLaunch} {E : Type} (G : Exec (ids (Thread k) Nat Nat Loc) E) (c : Nat) (e : E) : Prop where
  ne : G.fp e ≠ []
  home : ∀ l, G.In e l → G.space l = .shared ∧ G.home l = c
  prox : G.proxy e = .generic ∨ G.proxy e = .async

theorem Lc.cta {k : KLaunch} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {c : Nat} {e : E} (h : Lc G c e) (ha : G.proxy e = .async) : G.ctaOf e = c := ctaOf_shared ha h.home h.ne

/-- A fence of the block's shared memory orders what comes before it and what comes after. -/
theorem Lc.cross {k : KLaunch} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {c : Nat} {x y f : E} (hx : Lc G c x) (hy : Lc G c y) (ne : x ≠ y) {t r j} (hf : G.ev f = .own t r j (.fence (.proxy (.sp .shared)))) (hc : G.ctaOf f = c) (h1 : G.BaseCause x f) (h2 : G.BasePath f y) : G.Cause x y := by
  have fence {z : E} (hz : Lc G c z) (ha : G.proxy z = .async) : G.ProxyFence f f z :=
    .shared hf ha ((hz.cta ha).trans hc.symm) fun l hl => by rw [hc]; exact hz.home l hl
  exact .inl (.cross ne h1 (hx.prox.elim .inl fun h => .inr (.inl (fence hx h))) (hy.prox.imp_right (fence hy)) h2)

theorem Lc.same {k : KLaunch} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {c : Nat} {x y : E} (hx : Lc G c x) (hy : Lc G c y) (ne : x ≠ y) (hp : G.proxy x = G.proxy y) (h : G.BaseCause x y) : G.Cause x y :=
  .inl (h.one_proxy ne hp (hx.prox.imp_right fun h => (hx.cta h).trans (hy.cta (hp ▸ h)).symm))

/-- What a signal or an update of a barrier does is heard by the block's waits. -/
theorem heard_by {c : Nat} {a q : E} {t : Thread k} {i : Thread k × Nat} {j : Nat} {fp : Fp} {b : Cond} {v : Val} (hq : H.ev q = .own t i j (.acc ⟨fp, .read (.strong .acquire .cta) (.wait b) v⟩)) (hc : H.ctaOf q = c) (ha : H.ctaOf a = c) (hs : H.scope? a = some .cta ∨ H.scope? a = some .cluster) (hp : H.proxy a = .generic) (hf : H.fp a = fp)
    (had : H.address a = H.address q) : H.MorallyStrong a q := by
  refine ⟨.inr ⟨?_, ?_⟩, ?_, fun _ _ => ⟨fun l => by rw [Exec.In, Exec.In, hf, show H.fp q = fp by simp [Exec.fp, hq, Ev.fp]], .inl had⟩⟩
  · rcases hs with hs | hs <;> simp [ScopeIncludes, hs, cluOf, hc, ha]
  · simp [ScopeIncludes, scope?, acc?, hq, Op.scope?, hc, ha]
  · rw [hp, proxy_own hq (by simp)]

namespace View
variable (V : View k d q pre runs H) {t u : Thread k} {i i' j j' k' m c w p : Nat} {r : Rec} {e e' i0 : E} {y y' : Ev Loc} {l : Loc}
include V

theorem po (h : H.ev e = .own t (t, i) k' y) (h' : H.ev e' = .own t (t, i') j' y') (hlt : i < i' ∨ i = i' ∧ k' < j') : H.po e e' := by
  obtain ⟨-, -, -, -, hro, -⟩ := id V.he
  exact Prog.po_own hro h h' hlt
theorem path (h : H.ev e = .own t (t, i) k' y) (h' : H.ev e' = .own t (t, i') j' y') (hlt : i < i' ∨ i = i' ∧ k' < j') (a : H.tcgen05 e = false) (b : H.tcgen05 e' = false) : H.BasePath e e' :=
  (CausalPo.ordinary (V.po h h' hlt) a b).base
theorem cta_own (he : H.ev e = .own t (t, i) k' y) : H.ctaOf e = t.1.val := V.he.own_cta he

/-- An event of a thread is one of its record's. -/
theorem of_own {rr : Thread k × Nat} (h : H.ev e = .own t rr k' y) : ∃ (i : Nat) (r : Rec), rr = (t, i) ∧ (runs t)[i]? = some r ∧ ∃ j : Nat, (r.own[k']?).bind (·[j]?) = some y := by
  obtain ⟨name, -, -, hn, -⟩ := id V.he
  obtain ⟨i, j, h1, -, h2⟩ := Prog.own_name hn h
  obtain ⟨r, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
  exact ⟨i, r, h1, h3, j, h4⟩

/-- Two events of a stage that holds one are the same. -/
theorem once (h : H.ev e = .own t (t, i) k' y) (h' : H.ev e' = .own t (t, i) k' y') (hr : (runs t)[i]? = some r) (hs : r.own[k']? = some [y]) : e = e' ∧ y' = y := by
  obtain ⟨name, hi, -, hn, -⟩ := id V.he
  obtain ⟨n, j, h1, h2, h3⟩ := Prog.own_name hn h
  obtain ⟨n', j', h1', h2', h3'⟩ := Prog.own_name hn h'
  cases h1; cases h1'
  simp only [ownAt, hr, Option.bind_some, hs] at h3 h3'
  rcases j with _ | j <;> simp at h3
  rcases j' with _ | j' <;> simp at h3'
  exact ⟨hi (h2.trans h2'.symm), h3'.symm⟩

/-- An asynchronous access is one of a unit's that a record of a thread started. -/
theorem of_unit {b : Access Loc E .unit} (h : H.ev e = .unit i0 b) : ∃ (t : Thread k) (i n j : Nat) (r : Rec) (y : Ev Loc) (b0 : Access Loc Nat .unit), H.ev i0 = .own t (t, i) 0 y ∧ (runs t)[i]? = some r ∧ (r.own[0]?).bind (·[n]?) = some y ∧ (r.unit[n]?).bind (·[j]?) = some b0 ∧
    b.fp = b0.fp ∧ (∀ s q v, b0.op = .read s q v → b.op = .read s q v) ∧ (∀ s n, b0.op = .write s n → b.op = .write s n) ∧ (∀ s q w v, b0.op = .rmw s q w v → b.op = .rmw s q w v) ∧ b.op.writes = b0.op.writes ∧
    (∀ {e' b'} , H.ev e' = .unit i0 b' → ∃ j' b1, (r.unit[n]?).bind (·[j']?) = some b1 ∧ b'.fp = b1.fp ∧ (∀ s q w v, b1.op = .rmw s q w v → b'.op = .rmw s q w v) ∧ (∀ s n, b1.op = .write s n → b'.op = .write s n) ∧ (b'.op.writes = b1.op.writes ∧ b'.op.obj = b1.op.obj) ∧ (j' = j → e' = e)) ∧
    ∀ q, b0.op = .copy q → ∃ e' b' b1, b.op = .copy e' ∧ H.ev e' = .unit i0 b' ∧ (r.unit[n]?).bind (·[q]?) = some b1 ∧ b'.fp = b1.fp ∧ ∀ s q v, b1.op = .read s q v → b'.op = .read s q v := by
  obtain ⟨name, inj, -, hn, -⟩ := id V.he
  have conv {op' : Op E .unit} {op : Op Nat .unit} {t : Thread k} {i n : Nat} (hop : op'.mapR name = op.mapR (.unit t i n)) : (∀ s q v, op = .read s q v → op' = .read s q v) ∧ (∀ s n, op = .write s n → op' = .write s n) ∧ (∀ s q w v, op = .rmw s q w v → op' = .rmw s q w v) ∧ op'.writes = op.writes := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro s q v rfl; cases op' <;> simp [Op.mapR] at hop ⊢; exact hop
    · rintro s n rfl; cases op' <;> simp [Op.mapR] at hop ⊢; exact hop
    · rintro s q w v rfl; cases op' <;> simp [Op.mapR] at hop ⊢; exact hop
    · cases op' <;> cases op <;> simp [Op.mapR] at hop <;> rfl
  obtain ⟨t, i, n, j, r, b0, h1, h2, h3, h4, h5⟩ := Prog.unit_name hn h
  obtain ⟨y0, hy0⟩ : ∃ y0, ownAt runs t i 0 n = some y0 := by
    have h := hn i0
    rw [h4] at h
    simp only [Prog.evAt, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, -⟩ := h
    exact ⟨x, hx⟩
  obtain ⟨fp', op'⟩ := b
  obtain ⟨fp, op⟩ := b0
  obtain ⟨hfp, hop⟩ : fp' = fp ∧ op'.mapR name = op.mapR (.unit t i n) := by simpa using h5
  subst hfp
  obtain ⟨c1, c2, c3, c4⟩ := conv hop
  refine ⟨t, i, n, j, r, y0, _, Prog.ev_own hn h4 hy0, h2, by simpa [ownAt, h2] using hy0, h3, rfl, c1, c2, c3, c4, fun {e' b'} he' => ?_, ?_⟩
  swap
  · rintro q rfl
    cases op' <;> simp [Op.mapR] at hop
    rename_i e'
    have h9 := hn e'
    rw [hop] at h9
    simp only [Prog.evAt, h2, Option.bind_some] at h9
    cases hq : (r.unit[n]?).bind (·[q]?) with
    | none => rw [hq] at h9; cases h9
    | some b1 =>
      rw [hq] at h9
      simp only [Option.map_some, Option.some.injEq] at h9
      cases hg : H.ev e' with
      | init => rw [hg] at h9; cases h9
      | own => rw [hg] at h9; cases h9
      | unit i1 b1' =>
        rw [hg] at h9
        simp only [Event.mapE, Event.unit.injEq] at h9
        obtain rfl : i1 = i0 := inj (by rw [h4]; exact h9.1.symm)
        obtain ⟨fp1, op1⟩ := b1
        obtain ⟨fp2, op2⟩ := b1'
        obtain ⟨h10, h11⟩ : fp1 = fp2 ∧ op1.mapR (.unit t i n) = op2.mapR name := by simpa using h9.2
        subst h10
        exact ⟨e', _, _, rfl, hg, rfl, rfl, (conv h11.symm).1⟩
  obtain ⟨t', i', n', j', r', b1, h1', h2', h3', h4', h5'⟩ := Prog.unit_name hn he'
  rw [h4] at h4'; cases h4'
  rw [h2] at h2'; cases h2'
  obtain ⟨fp2, op2⟩ := b'
  obtain ⟨fp1, op1⟩ := b1
  obtain ⟨hfp', hop'⟩ : fp2 = fp1 ∧ op2.mapR name = op1.mapR (.unit t i n) := by simpa using h5'
  obtain ⟨-, d2, d3, d4⟩ := conv hop'
  have d5 : op2.obj = op1.obj := by cases op2 <;> cases op1 <;> simp [Op.mapR] at hop' <;> first | rfl | (obtain ⟨h1, h2, -⟩ := hop'; subst h1 h2; rfl) | (simp only [hop'] ; rfl) | (simp_all [Op.obj])
  exact ⟨j', _, h3', hfp', d3, d2, ⟨d4, d5⟩, fun e => inj (by rw [h1', h1, e])⟩

/-- What a record with an access there is of. -/
theorem home_rec (hr : (runs t)[i]? = some r) : (∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ l ∈ a.fp, (∀ nm c o v, l = .byte nm (some (c, v)) o → c = t.1.val) ∧ ∀ c b, l = .bar c b → c = t.1.val) ∧
    ∀ u ∈ r.unit, ∀ a ∈ u, ∀ l ∈ a.fp, (∀ nm c o v, l = .byte nm (some (c, v)) o → c = t.1.val) ∧ ∀ c b, l = .bar c b → c = t.1.val := by
  rcases V.step hr with ⟨q, s0, g, ins, -, -, hf, hu, hq⟩ | rfl
  swap; · simp [StepOut.fail]
  refine ⟨fun st hst a ha l hl => ?_, fun u hu' a ha l hl => V.set.home t (hf.1 u (hu ▸ hu') a ha l hl)⟩
  obtain ⟨-, pre, sync, post, he, hs, hp, hp'⟩ := hf
  obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 hst
  obtain ⟨j1, hj⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 ((hq (k' := k1) (j := j1) (e := .acc a) (by simp)).1 (by simp [hk, hj]))
  have h1 := List.mem_of_getElem? h1
  have h2 := List.mem_of_getElem? h2
  have hmeet {w μ m : Nat} : (∀ nm c o v, Loc.meet t.1 w μ m = .byte nm (some (c, v)) o → c = t.1.val) ∧ ∀ c b, Loc.meet t.1 w μ m = .bar c b → c = t.1.val := ⟨by rintro _ _ _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩
  have side {sy la : Bool} (h : Warp.Beside (Warp.Placed (env k d t) ins) (env k d t) s0 (ins.maskAt (env k d t) s0) sy la (.acc a)) : (∀ nm c o v, l = .byte nm (some (c, v)) o → c = t.1.val) ∧ ∀ c b, l = .bar c b → c = t.1.val := by
    rcases h with h | ⟨-, -, h, -⟩
    · exact V.set.home t (h l hl)
    · rw [h, List.mem_singleton] at hl; subst hl; exact hmeet
  rw [he] at h1
  rcases List.mem_append.1 h1 with h1 | h1
  · rcases List.mem_append.1 h1 with h1 | h1
    · exact side (hp st h1 _ h2)
    · rcases hs with rfl | ⟨x, ord, told, rfl⟩
      · cases h1
      · simp only [syncEvs, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> simp [meetEv] at h2 <;> subst h2 <;> (rw [List.mem_singleton.1 hl]; exact hmeet)
  · exact side (hp' st h1 _ h2)
theorem cta_unit {b : Access Loc E .unit} (h : H.ev a = .unit i0 b) (hi : H.ev i0 = .own t (t, i) j y) (hf : b.fp = mb c o) : H.ctaOf a = c := by
  obtain ⟨_, _, _, _, _, hct, hcl, hsp, hh, -⟩ := id V.he
  have hs : H.space (sm c o) = .shared := by rw [hsp, sm_eq]; rfl
  have hho : H.home (sm c o) = c := by rw [hh, sm_eq]; rfl
  have hfp : mb c o = sm c o :: ((List.range 7).map fun j => sm c (o + (j + 1))) := by unfold mb by_; simp [List.range_succ_eq_map]
  have ht : H.thOf a = some t := by unfold thOf; rw [h]; simp only [hi]
  unfold ctaOf
  rw [ht, h]
  simp only [hf, hfp]
  rw [List.find?_cons_of_pos (by simpa using hs), Option.map_some, Option.getD_some, hho]

end View
end Lachesis.FA4Causal

import Kernels.MegaMoeEightGpus.OwnWord
import Kernels.MegaMoeEightGpus.OwnInit
import Kernels.MegaMoeEightGpus.Rooms
import Proofs.Kit.Cut
import Proofs.Kit.Launches
import Proofs.Kit.Solo

/-! # A barrier that one warp uses alone -/

namespace Lachesis
/-- A place that one event alone uses, a barrier's setting up, is safe. -/
theorem Exec.Protected.lone {I : Ids} {E : Type} {G : Exec I E} (h : G.Admitted) {l : I.Loc} {done : Prop} {t : I.Th} {r : I.Rec} {j : Nat} {fp : List I.Loc} {c : MbCount} (z : E) (hz : G.ev z = .own t r j (.acc ⟨fp, .fresh c⟩))
    (uses : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → e = z) (init : ∀ {w}, G.IsInit w → G.In w l → (G.wv w).obj = false) (sp : G.space l ≠ .local) (near : ∀ {e}, ¬G.Remote e l) : G.Protected l done := by
  have hr : ¬G.Reads z := by simp [Exec.Reads, Exec.acc?, hz, Op.reads, Op.mapR]
  refine ⟨fun hne hw hm hi hi' ha hb _ => (hne ((uses hi (.inr hw) ha).trans (uses hi' hm hb).symm)).elim, ?_, ?_, ?_, fun _ _ _ _ _ _ => sp, fun _ _ h => (near h).elim, ?_⟩
  · intro r w h1 h2 _ h3 _ _
    rw [uses h2 (.inl h1) h3] at h1; exact (hr h1).elim
  · intro _ e h1 h2 h3 op hop
    rw [uses h1 h2 h3] at hop
    simp only [Exec.acc?, hz, Option.mem_def, Option.some.injEq] at hop
    subst hop; rfl
  · intro a b hco _ ho hb hi ha hbl
    by_cases h1 : G.IsInit a
    · rw [init h1 ha] at ho; cases ho
    · have e1 := uses h1 (.inr (h.wf.co_wf _ _ hco).1) ha
      have e2 := uses hi (.inr hb.1) hbl
      rw [e1, e2] at hco; exact h.wf.co_irrefl _ hco
  · intro _ _ a h1 h2 h3 _
    rw [uses h2 (.inr h1) h3]
    simp only [Exec.wv, hz, Exec.acc?]; rfl
end Lachesis

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- An access of a barrier's word is at its eight places. -/
theorem in_mb {e : W.E} {t : Thread k} {r : k.Th × Nat} {j c o : Nat} {op : Op Empty .thread} (h : W.H.ev e = .own t r j (.acc ⟨mb k c o, op⟩)) {l : Loc} : W.H.In e l ↔ l ∈ mb k c o := by
  unfold Exec.In; rw [fp_own_lone h mb_lone]; exact Iff.rfl

/-- All name such a word by one address. -/
theorem address_mb {c o : Nat} : (ids k.Th (Nat × Nat) (Nat × Nat) Loc k.S.host).host.address (mb k c o) = some 0 := by
  rw [mb_cons, sm_def]; exact Launches.address_own (by intro _ _ h; cases h) _
theorem address_mb_own {e : W.E} {t : Thread k} {r : k.Th × Nat} {j c o : Nat} {op : Op Empty .thread} (h : W.H.ev e = .own t r j (.acc ⟨mb k c o, op⟩)) : W.H.address e = some 0 := by
  unfold Exec.address; rw [h]; exact address_mb
/-- What stands in a block's array before the launch is no barrier's. -/
theorem init_sm {w : W.E} {c o : Nat} (hi : W.H.IsInit w) (hl : W.H.In w (sm k c o)) : (W.H.wv w).obj = false := by
  obtain ⟨l, v, hw⟩ := hi
  obtain rfl : l = sm k c o := by simpa [Exec.In, Exec.fp, hw, eq_comm] using hl
  simp only [Exec.wv, hw, W.he.initial_value hw, Exec.acc?]
  rw [sm_def]
  have e : k.prog.init (k.own (.byte smem (some (c, none)) o)) = k.ℓ.init k.g.d (.byte smem (some (c, none)) o) := by
    show ((some k.κ.val).bind (k.S.launches[·]?)).elim _ _ = _
    rw [show (some k.κ.val).bind (k.S.launches[·]?) = some k.g from List.getElem?_eq_getElem k.κ.isLt]; rfl
  rw [e]
  exact KLaunch.init_byte_obj k.ℓ k.g.d (p := some (c, none)) (by simp [Front.Loc.ByteAt])

/-- Event `a` adds to the barrier at `o` of block `c`: a releasing arrival that record `i` of thread `t` makes itself, or the signal of a copy that it started; `i0` is the record's event. -/
def Adds (W : World k C) (t : Thread k) (i c o a1 : Nat) (x : Int) (a i0 : W.E) : Prop :=
  (a = i0 ∧ ∃ v, W.H.ev a = .own t (t, i) 0 (.acc ⟨mb k c o, .rmw (.strong (.relaxed, .release) .cta) (.mb a1 x) (some .ret) v⟩)) ∨ ∃ v, W.H.ev i0 = .own t (t, i) 0 (.issue .bulkMb) ∧ W.H.ev a = .unit i0 (.signal (mb k c o) (.mb a1 x) v)
theorem Adds.hit {t : Thread k} {i c o a1 : Nat} {x : Int} {a i0 : W.E} (h : Adds W t i c o a1 x a i0) : Hit W t i c o (.mb a1 x) a i0 := by
  rcases h with ⟨rfl, v, h⟩ | ⟨v, h1, h2⟩
  · exact ⟨⟨_, _, h⟩, .inl ⟨rfl, _, _, _, h, ⟨_, _, rfl⟩, .inr rfl⟩⟩
  · exact ⟨⟨_, _, h1⟩, .inr ⟨v, h2⟩⟩
theorem Adds.plain {t : Thread k} {i c o a1 : Nat} {x : Int} {a i0 : W.E} (h : Adds W t i c o a1 x a i0) : W.H.tcgen05 i0 = false := by
  rcases h with ⟨rfl, v, h⟩ | ⟨v, h1, h2⟩
  · unfold Exec.tcgen05; rw [h]
  · unfold Exec.tcgen05; rw [h1]; rfl
theorem Adds.generic {t : Thread k} {i c o a1 : Nat} {x : Int} {a i0 : W.E} (h : Adds W t i c o a1 x a i0) : W.H.proxy a = .generic := by
  rcases h with ⟨rfl, v, h⟩ | ⟨v, h1, h2⟩
  · unfold Exec.proxy; rw [h]
  · unfold Exec.proxy; rw [h2]; rfl
theorem Adds.address {t : Thread k} {i c o a1 : Nat} {x : Int} {a i0 : W.E} (h : Adds W t i c o a1 x a i0) : W.H.address a = some 0 := by
  rcases h with ⟨rfl, v, h⟩ | ⟨v, h1, h2⟩
  · exact address_mb_own h
  · unfold Exec.address; rw [h2]; exact address_mb
/-- **What a wait of the block has read of an addition, it has heard.** -/
theorem Adds.sync {t u : Thread k} {i i' j c o a1 : Nat} {x : Int} {a i0 r : W.E} {v : Val} {b : Bool} (h : Adds W t i c o a1 x a i0) (hc : t.1.val = c) (hr : W.H.ev r = .own u (u, i') j (.acc ⟨mb k c o, .read (.strong .acquire .cta) (.wait (.parity b)) v⟩)) (hu : u.1.val = c)
    (hs : W.H.MorallyStrong a r → W.H.Obs a r ∧ (W.H.rel a → W.H.acq r → W.H.Sync a r)) : W.H.Sync a r ∧ W.H.BasePath a r := by
  have cr : W.H.ctaOf r = (k.κ.val, c) := (cta_own hr).trans (by rw [hu])
  have ca : W.H.ctaOf a = (k.κ.val, c) := by
    rcases h with ⟨rfl, v, h⟩ | ⟨v, h1, h2⟩
    · exact (cta_own h).trans (by rw [hc])
    · exact cta_unit h2 h1 mb_cons
  have ra : W.H.rel a = true := by
    rcases h with ⟨rfl, v, h⟩ | ⟨v, h1, h2⟩
    · unfold Exec.rel Exec.acc?; rw [h]; rfl
    · unfold Exec.rel Exec.acc?; rw [h2]; rfl
  have ar : W.H.acq r = true := by unfold Exec.acq Exec.acc?; rw [hr]; rfl
  have nr : ¬W.H.IsRestrictedFence a := by
    rcases h with ⟨rfl, v, h⟩ | ⟨v, h1, h2⟩
    · exact not_restrictedFence_acc h
    · rintro ⟨_, _, _, _, h3⟩; rw [h2] at h3; cases h3
  have fa : W.H.fp a = W.H.fp r ∧ W.H.address a = W.H.address r := by
    rcases h with ⟨rfl, v, h⟩ | ⟨v, h1, h2⟩
    · unfold Exec.fp Exec.address; rw [h, hr]; exact ⟨rfl, rfl⟩
    · unfold Exec.fp Exec.address; rw [h2, hr]; exact ⟨rfl, rfl⟩
  have S := (hs ⟨.inr ⟨?_, ?_⟩, by rw [h.generic, proxy_own hr nofun], fun _ _ => ⟨fun l => by unfold Exec.In; rw [fa.1], .inl fa.2⟩⟩).2 ra ar
  · exact ⟨S, Relation.TransGen.single (S.edge nr (not_restrictedFence_acc hr))⟩
  · unfold ScopeIncludes Exec.scope? Exec.acc?
    rcases h with ⟨rfl, v, h⟩ | ⟨v, h1, h2⟩
    · rw [h]; change W.H.ctaOf a = W.H.ctaOf r; rw [ca, cr]
    · rw [h2]; change W.H.clu (W.H.ctaOf a) = W.H.clu (W.H.ctaOf r); rw [ca, cr]
  · unfold ScopeIncludes Exec.scope? Exec.acc?
    rw [hr]; change W.H.ctaOf r = W.H.ctaOf a; rw [ca, cr]

/-- A query of the barrier at `o` of block `c`, or a wait there, by a thread past the opening. -/
def Asks (W : World k C) (c o : Nat) (a : W.E) : Prop := ∃ (t : Thread k) (i j : Nat) (sem : Strength Rd) (u : Use .thread) (v : Val) (b : Bool), W.H.ev a = .own t (t, i) j (.acc ⟨mb k c o, .read sem u v⟩) ∧ (u = .test (.parity b) ∨ u = .wait (.parity b) ∧ ∃ o' sc, sem = .strong o' sc) ∧ (279 ≤ W.pc t i ∧ W.pc t i < 6503) ∧ t.1.val = c

/-- **What is asked of a barrier that one warp uses**, for the ring's rules: who sets it up, who writes it, who reads it, and that the rounds go one after another. -/
structure Lone (W : World k C) (c o : Nat) (P : Rota Unit W.E) (z : W.E) : Prop where
  mode : ∀ m, ∃ ps, P.mode () m = .ring 1 ps ∧ (∀ p ∈ ps, 0 < p) ∧ ps.sum < 2 ^ 20
  zev : ∃ (tz : Thread k) (iz : Nat) (n : MbCount), W.H.ev z = .own tz (tz, iz) 0 (.acc ⟨mb k c o, .fresh n⟩) ∧ n.1 = 1 ∧ tz.1.val = c
  zfirst : ∀ {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc}, W.H.ev e = .own t (t, i) j y → (279 ≤ W.pc t i ∧ W.pc t i < 6503) → t.1.val = c →
    ∃ (b : W.E) (ib : Nat) (v' : Val), ib < i ∧ W.H.ev b = .own t (t, ib) 2 (.acc ⟨[k.own (.cround (ld t.1) 1)], .read (.strong .acquire .cluster) (.wait (.reached 1024)) v'⟩) ∧ W.H.BasePath z b
  writes : ∀ {a : W.E} {o' : Nat}, ¬W.H.IsInit a → W.H.Writes a → o ≤ o' → o' < o + 8 → W.H.In a (sm k c o') → a = z ∨ P.Arr () a
  reads : ∀ {a : W.E} {o' : Nat}, ¬W.H.IsInit a → W.H.Reads a → ¬W.H.Writes a → o ≤ o' → o' < o + 8 → W.H.In a (sm k c o') → Asks W c o a
  arr : ∀ {m p : Nat} {a : W.E}, P.arr () m p a → p < (P.mode () m).slots ∧ ∃ (t : Thread k) (i a1 : Nat) (x : Int) (i0 : W.E), Adds W t i c o a1 x a i0 ∧ (P.mode () m).upd p = .mb a1 x ∧ (279 ≤ W.pc t i ∧ W.pc t i < 6503) ∧ t.1.val = c
  wait : ∀ {m : Nat} {q : W.E}, P.wait () m q → ∃ (t : Thread k) (i : Nat) (v : Val), W.H.ev q = .own t (t, i) 1 (.acc ⟨mb k c o, .read (.strong .acquire .cta) (.wait (.parity (m % 2 == 0))) v⟩) ∧ (279 ≤ W.pc t i ∧ W.pc t i < 6503) ∧ t.1.val = c
  unique : ∀ {m p : Nat} {a b : W.E}, P.arr () m p a → P.arr () m p b → a = b
  seat : ∀ {m p j r : Nat} {a : W.E}, P.arr () m p a → P.arr () j r a → m = j ∧ p = r
  reuse : ∀ {m p : Nat} {a : W.E}, P.arr () (m + 1) p a → ∃ q, P.wait () (m + 1) q ∧ W.H.Before q a
  floor : ∀ {j : Nat} {q : W.E}, P.wait () (j + 2) q → ∃ r, P.wait () (j + 1) r ∧ W.H.Before r q ∧ W.H.BasePath r q

variable {c o : Nat} {P : Rota Unit W.E} {z : W.E}

theorem fresh_nc {fp : List Loc} {n : MbCount} : ∀ fp' v', (Ev.acc ⟨fp, .fresh n⟩ : Ev Loc) ≠ .acc ⟨fp', .nc v'⟩ := nofun
theorem tc_read {e : W.E} {t : Thread k} {r : k.Th × Nat} {j : Nat} {fp : List Loc} {s : Strength Rd} {u : Use .thread} {v : Val} (h : W.H.ev e = .own t r j (.acc ⟨fp, .read s u v⟩)) : W.H.tcgen05 e = false := by unfold Exec.tcgen05; rw [h]
theorem tc_mb {e : W.E} {t : Thread k} {r : k.Th × Nat} {j a : Nat} {x : Int} {fp : List Loc} {s : Strength (Rd × Wr)} {u : Option (Use .thread)} {v : Val} (h : W.H.ev e = .own t r j (.acc ⟨fp, .rmw s (.mb a x) u v⟩)) : W.H.tcgen05 e = false := by unfold Exec.tcgen05; rw [h]
theorem read_nc {fp : List Loc} {s : Strength Rd} {u : Use .thread} {v : Val} : ∀ fp' v', (Ev.acc ⟨fp, .read s u v⟩ : Ev Loc) ≠ .acc ⟨fp', .nc v'⟩ := nofun
theorem rmw_nc {fp : List Loc} {s : Strength (Rd × Wr)} {q : Upd} {u : Option (Use .thread)} {v : Val} : ∀ fp' v', (Ev.acc ⟨fp, .rmw s q u v⟩ : Ev Loc) ≠ .acc ⟨fp', .nc v'⟩ := nofun

theorem Lone.word (L : Lone W c o P z) : P.Word W.H () z := by
  obtain ⟨tz, iz, n, hz, hn, hcz⟩ := L.zev
  have in_z : ∀ {l}, W.H.In z l ↔ l ∈ mb k c o := fun {l} => in_mb hz
  have wz : W.H.Writes z := by simp [Exec.Writes, Exec.acc?, hz, Op.writes, Op.mapR]
  have rz0 : ¬W.H.Reads z := by simp [Exec.Reads, Exec.acc?, hz, Op.reads, Op.mapR]
  have h0 : sm k c o ∈ mb k c o := mem_mb.2 ⟨rfl, le_rfl, by omega⟩
  have hit_fp : ∀ {t : Thread k} {i : Nat} {u : Upd} {a i0 : W.E}, Hit W t i c o u a i0 → W.H.SameFp a z := fun hh l => by rw [hh.reads.2.2.2 l, in_z]
  have ask_fp : ∀ {a}, Asks W c o a → W.H.SameFp a z := fun ⟨_, _, _, _, _, _, _, h, _⟩ l => by rw [in_z]; exact in_mb h
  have ask_obj : ∀ {a}, Asks W c o a → W.H.obj a = true := fun ⟨_, _, _, _, _, _, _, h, hu, _⟩ => by rcases hu with rfl | ⟨rfl, _⟩ <;> simp [Exec.obj, Exec.acc?, h, Op.obj, Cond.obj, Op.mapR]
  have hit_obj : ∀ {t : Thread k} {i a1 : Nat} {x : Int} {a i0 : W.E}, Hit W t i c o (.mb a1 x) a i0 → W.H.obj a = true := fun hh => by
    rcases hh.upd with ⟨-, _, _, _, h, -⟩ | ⟨_, h⟩ <;> simp [Exec.obj, Exec.acc?, h, Op.obj, Upd.obj, Access.signal, Op.mapR]
  have all : ∀ b, W.H.Reads b → W.H.SameFp b z → ¬W.H.IsInit b → P.Arr () b ∨ Asks W c o b := fun b hr hf hi => by
    have hl : W.H.In b (sm k c o) := (hf _).2 (in_z.2 h0)
    by_cases hw : W.H.Writes b
    · rcases L.writes hi hw le_rfl (by omega) hl with rfl | h
      · exact (rz0 hr).elim
      · exact .inl h
    · exact .inr (L.reads hi hr hw le_rfl (by omega) hl)
  refine ⟨⟨_, in_z.2 h0⟩, wz, rz0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ps, hm, -⟩ := L.mode 0
    rw [hm]
    simp [Exec.wv, hz, Exec.acc?, Mode.state, Mode.came, Mode.debt, Mode.brought, MbState.fresh, hn, Op.mapR]
  · intro a ha ⟨l, h1, h2⟩ _
    by_cases hi : W.H.IsInit a
    · exact .inl ⟨hi, by rintro ⟨_, _, h⟩; rw [hz] at h; cases h⟩
    · obtain ⟨j0, h3, rfl⟩ := List.mem_map.1 (in_z.1 h2)
      rw [List.mem_range] at h3
      exact .inr (L.writes hi ha (by omega) (by omega) h1)
  · intro b hr _ hf hi
    right
    rcases all b hr hf hi with ⟨m, p, ha⟩ | ⟨t, i, j, sem, u, v, s, h, -, h242, hc⟩
    · obtain ⟨-, t, i, a1, x, i0, hh0, -, h242, hc⟩ := L.arr ha
      have hh := hh0.hit; have hi0 := hh0.plain
      obtain ⟨j, y, hroot⟩ := hh.root
      obtain ⟨b', ib, v', h6, h7, h8⟩ := L.zfirst hroot h242 hc
      rcases hh.upd with ⟨rfl, _, _, _, h9, -⟩ | ⟨v, h9⟩
      · refine W.ha.base_cause (h8.trans (path h7 h9 (.inl h6) (tc_read h7) (tc_mb h9))) (proxy_own hz fresh_nc) (proxy_own h9 rmw_nc) ((address_mb_own hz).trans (address_mb_own h9).symm)
      · have h10 : W.H.issueOf b = some i0 := by simp [Exec.issueOf, h9]
        exact .inr (.inr (.inr ⟨⟨_, _, _, _, _, hz⟩, hit_obj hh, i0, h10, BasePath.reach (h8.trans (path h7 hroot (.inl h6) (tc_read h7) hi0))⟩))
    · obtain ⟨b', ib, v', h6, h7, h8⟩ := L.zfirst h h242 hc
      exact W.ha.base_cause (h8.trans (path h7 h (.inl h6) (tc_read h7) (tc_read h))) (proxy_own hz fresh_nc) (proxy_own h read_nc) ((address_mb_own hz).trans (address_mb_own h).symm)
  · rintro a ⟨m, p, h⟩
    obtain ⟨-, _, _, _, _, _, hh, -⟩ := L.arr h
    exact hit_fp hh.hit
  · rintro q ⟨m, h⟩ l
    obtain ⟨t, i, v, h, -⟩ := L.wait h
    rw [in_z]; exact in_mb h
  · rintro a ⟨m, p, h⟩ b hr _ hf hi
    obtain ⟨-, _, _, _, _, _, hh, -⟩ := L.arr h
    refine .inr ⟨hit_obj hh.hit, ?_, fun l => (hit_fp hh.hit l).trans (hf l).symm⟩
    rcases all b hr hf hi with ⟨m, p, ha⟩ | ha
    · obtain ⟨-, _, _, _, _, _, hh', -⟩ := L.arr ha; exact hit_obj hh'.hit
    · exact ask_obj ha

/-- **The rules of a barrier that one warp uses.** -/
theorem Lone.rules (L : Lone W c o P z) : P.Rules W.H where
  finite := W.he.finite_noninitial
  valid := fun _ m => by obtain ⟨ps, h, h1, h2⟩ := L.mode m; rw [h]; exact ⟨by decide, h1, h2⟩
  kind := fun _ m => by obtain ⟨ps, h, -⟩ := L.mode m; obtain ⟨ps', h', -⟩ := L.mode 0; rw [h, h']; rfl
  turn := fun _ m => by obtain ⟨ps, h, -⟩ := L.mode m; obtain ⟨ps', h', -⟩ := L.mode (m + 1); rw [h, h']; simp [Mode.state, Mode.came, Mode.debt, Mode.brought]
  word := fun _ _ => ⟨z, L.word⟩
  bounds := fun h => (L.arr h).1
  unique := fun h h' => L.unique h h'
  seat := fun h h' => L.seat h h'
  update := fun {w m p a} h => by
    obtain ⟨-, t, i, a1, x, i0, hh, hu, -⟩ := L.arr h
    change Update W.H a ((P.mode () m).upd p)
    rw [hu]
    rcases hh.hit.upd with ⟨-, sm, w', v, h6, ⟨o', sc, rfl⟩, hw⟩ | ⟨v, h6⟩
    · exact ⟨.thread, o', sc, w', v, by simp [Exec.acc?, h6], by rcases hw with rfl | rfl <;> trivial⟩
    · exact ⟨.unit, .release, .cluster, none, v, by simp [Exec.acc?, h6, Access.signal], trivial⟩
  test := fun {w m q} h => by
    obtain ⟨t, i, v, h1, -⟩ := L.wait h
    obtain ⟨ps, hm, -⟩ := L.mode 0
    exact .inl ⟨by change (P.mode () 0).named = false; rw [hm]; rfl, _, _, _, _, _, _, _, h1⟩
  reuse := fun h _ => L.reuse h
  floor := fun {w j q} h _ => by
    obtain ⟨r, h1, h2, h3⟩ := L.floor h
    refine ⟨r, h1, .inr ⟨h2, fun a ha _ hsy => ?_⟩⟩
    obtain ⟨m, p, ha⟩ := ha
    obtain ⟨-, t, i, a1, x, i0, hh, -, -, hc⟩ := L.arr ha
    obtain ⟨u, iu, v, hr, -, hcu⟩ := L.wait h1
    obtain ⟨u', iu', v', hq, -⟩ := L.wait h
    exact W.ha.base_cause ((hh.sync hc hr hcu hsy).2.trans h3) hh.generic (proxy_own hq read_nc) (hh.address.trans (address_mb_own hq).symm)

/-- The place of a barrier that one warp uses is safe. -/
theorem Lone.safe (L : Lone W c o P z) {o' : Nat} (h1 : o ≤ o') (h2 : o' < o + 8) : Safe W (sm k c o') := by
  obtain ⟨ps, hm, -⟩ := L.mode 0
  obtain ⟨tz, iz, n, hz, hn, hcz⟩ := L.zev
  have hd := L.word
  have in_z : ∀ {l}, W.H.In z l ↔ l ∈ mb k c o := fun {l} => in_mb hz
  obtain ⟨hs1, hs2⟩ := home_sm W c o'
  have use : ∀ {e}, ¬W.H.IsInit e → W.H.IsMemOp e → W.H.In e (sm k c o') → e = z ∨ P.Arr () e ∨ ¬W.H.Writes e ∧ Asks W c o e := fun {e} hi hmo hl => by
    by_cases hw : W.H.Writes e
    · exact (L.writes hi hw h1 h2 hl).imp id .inl
    · exact .inr (.inr ⟨hw, L.reads hi (hmo.resolve_right hw) hw h1 h2 hl⟩)
  refine hd.safe L.rules W.ha ⟨_, _, _, _, _, hz⟩ (in_z.2 (mem_mb.2 ⟨rfl, h1, h2⟩)) (by rw [hm]; rfl) (fun {e} hi hmo hl => ?_) (fun {w} hw hwl => ?_) (by rw [hs2]; decide) fun {e} hr => ?_
  · rcases use hi hmo hl with h | ⟨m, p, h⟩ | ⟨-, h⟩
    · exact .inl h
    · obtain ⟨-, _, _, _, _, _, hh, -⟩ := L.arr h
      exact .inr ⟨hh.hit.reads.1, by rcases hh.hit.upd with ⟨-, _, _, _, h, -⟩ | ⟨_, h⟩ <;> simp [Exec.obj, Exec.acc?, h, Op.obj, Upd.obj, Access.signal, Op.mapR], fun l => by rw [hh.hit.reads.2.2.2 l, in_z], .inl (by
        rcases hh.hit.upd with ⟨-, _, _, _, h, -⟩ | ⟨_, h⟩ <;> simp [Exec.Writes, Exec.acc?, h, Op.writes, Access.signal, Op.mapR])⟩
    · obtain ⟨t, i, j, sem, u, v, s, h, hu, -⟩ := h
      have fp : W.H.SameFp e z := fun l => by rw [in_z]; exact in_mb h
      rcases hu with rfl | ⟨rfl, o1, sc, rfl⟩
      · exact .inr ⟨by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR], by simp [Exec.obj, Exec.acc?, h, Op.obj, Cond.obj, Op.mapR], fp, .inr (.inr ⟨_, _, _, _, _, _, _, h⟩)⟩
      · exact .inr ⟨by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR], by simp [Exec.obj, Exec.acc?, h, Op.obj, Cond.obj, Op.mapR], fp, .inr (.inl ⟨_, _, _, _, _, _, _, _, h⟩)⟩
  · exact init_sm hw hwl
  · have hi := hr.not_init
    obtain ⟨hmo, hl, -, hne⟩ := hr
    rw [hs1] at hne
    rcases use hi hmo hl with rfl | ⟨m, p, h⟩ | ⟨-, h⟩
    · exact hne (by unfold Exec.originCta; rw [hz]; exact (cta_own hz).trans (by rw [hcz]))
    · obtain ⟨-, t, i, a1, x, i0, hh, -, -, hc⟩ := L.arr h
      refine hne ?_
      rcases hh with ⟨rfl, v, h⟩ | ⟨v, h1, h2⟩
      · unfold Exec.originCta; rw [h]; exact (cta_own h).trans (by rw [hc])
      · unfold Exec.originCta; rw [h2]; exact (cta_own h1).trans (by rw [hc])
    · obtain ⟨t, i, j, sem, u, v, s, h, -, -, hc⟩ := h
      exact hne (by unfold Exec.originCta; rw [h]; exact (cta_own h).trans (by rw [hc]))

/-- Its updates wait for the phase before. -/
theorem Lone.waited (L : Lone W c o P z) {a : W.E} (hmb : W.H.mbUpdate a) {o' : Nat} (h1 : o ≤ o') (h2 : o' < o + 8) (hl : W.H.In a (sm k c o')) : Waited W a := fun hpos => by
  obtain ⟨tz, iz, n, hz, hn, hcz⟩ := L.zev
  have hu : (W.H.upd? a).isSome := by rcases hmb with ⟨_, _, h⟩ | h <;> rw [h] <;> rfl
  have hw : W.H.Writes a ∧ ¬W.H.IsInit a := by
    unfold Exec.upd? at hu
    cases h : W.H.ev a with
    | init => simp [Exec.acc?, h] at hu
    | own t r j x => cases x with
      | acc b => rcases b with ⟨f, op⟩; cases op <;> simp [Exec.acc?, h, Op.mapR] at hu; exact ⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes, Op.mapR], not_init_own h⟩
      | _ => simp [Exec.acc?, h] at hu
    | unit i0 b => rcases b with ⟨f, op⟩; cases op <;> simp [Exec.acc?, h] at hu; exact ⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes], by rintro ⟨_, _, h'⟩; rw [h] at h'; cases h'⟩
  rcases L.writes hw.2 hw.1 h1 h2 hl with rfl | h
  · simp [Exec.upd?, Exec.acc?, hz, Op.mapR] at hu
  · obtain ⟨ps, hm, -⟩ := L.mode 0
    exact L.rules.waited W.ha (by rw [hm]; rfl) h hpos
end Lachesis.MegaMoeEightGpus

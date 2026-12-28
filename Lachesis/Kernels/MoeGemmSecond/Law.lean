import Kernels.MoeGemmSecond.Bars
import Proofs.Kit.Matrix.Handoff

/-! # The barriers' plan keeps the ring's rules -/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

theorem Wd.set_up {w : Wd} (h : w.Ok) : ∃ j : Nat, (inits w.blk)[j]? = some (w.off, w.count) := by
  refine List.mem_iff_getElem?.1 ?_
  have h8 (c : Nat) : ∀ s < 8, (fullAt s, (Wd.full c s).count) ∈ inits c ∧ (sfAt s, 1) ∈ inits c ∧ (emptyAt s, 1) ∈ inits c := by
    intro s hs
    refine ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨s, List.mem_range.2 hs, .tail _ (.tail _ (.head _))⟩),
      List.mem_append_left _ (List.mem_flatMap.2 ⟨s, List.mem_range.2 hs, .head _⟩),
      List.mem_append_left _ (List.mem_flatMap.2 ⟨s, List.mem_range.2 hs, .tail _ (.head _)⟩)⟩
  have h2 (c : Nat) : ∀ a < 2, (tfullAt a, 1) ∈ inits c ∧ (temptyAt a, 256) ∈ inits c := by
    by_cases hc : c % 2 = 0 <;> simp only [inits, hc, ↓reduceIte] <;> decide
  cases w with
  | full c s => exact (h8 c s h).1
  | sf c s => exact (h8 c s h).2.1
  | empty c s => exact (h8 c s h).2.2
  | tfull c a => exact (h2 c a h).1
  | tempty c a => exact (h2 c a h.1).2

theorem Wd.fresh (w : Wd) : w.mode.state 0 ∅ = .mbar (MbState.fresh w.count) := by
  cases w <;> simp only [mode, count] <;> (try split) <;> simp [Mode.state, Mode.came, Mode.debt, Mode.brought, MbState.fresh]

theorem inits_once {c : Nat} : ∀ i < 30, ∀ j < 30, ∀ p ∈ (inits c)[i]?, ∀ q ∈ (inits c)[j]?, p.1 = q.1 → i = j := by
  by_cases hc : c % 2 = 0 <;> simp only [inits, hc, ↓reduceIte] <;> decide

theorem Wd.At.ld {k : KLaunch} {t : Thread k} {m p : Nat} {x : Entry} {w : Wd} (hw : w.Ok) (h : w.At m p t x) : MoeGemmSecond.ld t.1 = MoeGemmSecond.ld w.blk := by
  obtain ⟨-, h⟩ := h
  cases w <;> simp only [Wd.Ok, Wd.blk] at hw h ⊢
  · unfold MoeGemmSecond.ld; omega
  · rw [h.1]
  · exact h.1
  · exact h.1
  · rw [← h.1, ld_idem]

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j k' c' o m m' p p' : Nat} {x x' : Entry} {r r' : Rec} {e e' a b i0 i1 : E} {up up' : Upd} {w w' : Wd} {y0 : Ev Loc}
include W

/-- The plan's arrival at a barrier is every update of it. -/
theorem arr_of (hw : w.Ok) (h : Hit k d runs P ts H t x w.blk w.off up e i0) : ∃ m p, (bars k d runs P ts H).arr w m p e ∧ up = w.mode.upd p ∧ p < w.mode.slots ∧ w.At m p t x ∧ (wp t ≤ 1 → ln t = Elected k t.1 (wp t)) := by
  obtain ⟨w', m, p, hw', hat, hb, ho, hu, hp, hl⟩ := W.seat h
  obtain rfl := Wd.ext hw hw' hb ho
  exact ⟨m, p, ⟨hw, t, x, up, i0, hat, h⟩, hu, hp, hat, hl⟩

theorem arr_upd (h : (bars k d runs P ts H).arr w m p e) : ∃ t x i0, w.Ok ∧ w.At m p t x ∧ Hit k d runs P ts H t x w.blk w.off (w.mode.upd p) e i0 ∧ p < w.mode.slots ∧ (wp t ≤ 1 → ln t = Elected k t.1 (wp t)) := by
  obtain ⟨hw, t, x, u, i0, hat, h⟩ := h
  obtain ⟨m', p', -, hu, hp, hat', hl⟩ := W.arr_of hw h
  obtain ⟨-, rfl⟩ := Wd.At.inj hw hat hat'
  exact ⟨t, x, i0, hw, hat, hu ▸ h, hp, hl⟩

theorem ph_key (h : x.ph = 1) : 51 < x.key (past k t.1) := by
  have : 6400 ≤ past k t.1 := by unfold past; omega
  unfold Entry.key; rw [h]; omega

/-- A path from an ordinary event of a thread that multiplies, before a step's after-fence, to a commit in the step. -/
theorem to_commit {i1 k1 g : Nat} {y1 : Ev Loc} (hb : H.ev b = .own t (t, i1) k1 y1) (htc : H.tcgen05 b = false) (hs : Seen k d runs P ts t i x r) (hx : x.ph = 1 ∧ 64 * g + 7 < x.n) (hw : wp t = 1) (h2 : t.1.val % 2 = 0) (hg : g < 16 * its k t.1) (hi : H.ev i0 = .own t (t, i) k' y0) (hti : H.tcgen05 i0 = true)
    (hlt : ∀ (i' : Nat) (y : Entry) (r' : Rec), Seen k d runs P ts t i' y r' → y.ph = 1 → 64 * g + 7 = y.n → i1 < i') : H.BasePath b i0 := by
  have hy : (⟨1, 64 * g + 7, 6 + 8 * g + g / 16 + 2, .fence .tcAfter⟩ : Entry) ∈ plan t := by
    refine in1 k t.1 (wp t) _ hw h2 hg ?_
    unfold step1 step1b
    refine List.mem_append_right _ ?_
    simp only [List.append_assoc]
    exact List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  obtain ⟨jf, rf, hlt', hsf⟩ := W.past_ hs hy (by unfold Entry.key; rw [hx.1]; simp only; omega)
  obtain ⟨f, hf⟩ := W.there hsf hi (.inl hlt') (k1 := 0) (j1 := 0) (y1 := .fence .tcAfter) (by have := hsf.is; unfold Is at this; cases this; rfl)
  exact path_after hf (W.po hb hf (.inl (hlt _ _ _ hsf rfl rfl))) (W.po hf hi (.inl hlt')) hti (not_allocator htc)

/-- A barrier is set up once. -/
theorem init_once {u' : Thread k} {i2 : Nat} {x1 x2 : Entry} {r1 r2 : Rec} {n1 n2 : MbCount} {o c1 : Nat} (h1 : Seen k d runs P ts u i x1 r1) (h2 : Seen k d runs P ts u' i2 x2 r2) (a1 : x1.act = .init o n1.1) (a2 : x2.act = .init o n2.1) (c1 : u.1 = u'.1)
    (e1 : H.ev a = .own u (u, i) 0 (.acc ⟨mb u.1 o, .fresh n1⟩)) (e2 : H.ev b = .own u' (u', i2) 0 (.acc ⟨mb u.1 o, .fresh n2⟩)) : a = b := by
  have key {t : Thread k} {i : Nat} {x : Entry} {r : Rec} {n : MbCount} (hs : Seen k d runs P ts t i x r) (ha : x.act = .init o n.1) : x.ph = 0 ∧ wp t = 1 ∧ ln t = Elected k t.1 (wp t) ∧ ∃ j < 30, x.n = 4 + j ∧ (inits t.1)[j]? = some (o, n.1) := by
    cases stands _ _ _ _ hs.mem with
    | start h => unfold BS at h; rw [ha] at h; exact h
    | s0 _ _ _ _ h => unfold B0 at h; rw [ha] at h; exact h.2.elim
    | s1 _ _ _ _ h => unfold B1 at h; rw [ha] at h; exact h.2.elim
    | s2 _ _ _ h => unfold B2 at h; rw [ha] at h; exact h.2.elim
    | s3 _ _ _ h => unfold B3 at h; rw [ha] at h; exact h.2.elim
    | fin h => unfold BF at h; rw [ha] at h; exact h.2.elim
    | sR _ _ _ _ _ h => unfold BR at h; rw [ha] at h; exact h.2.elim
    | elect _ h | eR _ _ h | d0 _ _ _ _ h | d1 _ _ _ _ h | d3 _ h | ptr _ h => rw [h] at ha; cases ha
  obtain ⟨p1, w1, l1, j1, hj1, m1, q1⟩ := key h1 a1
  obtain ⟨p2, w2, l2, j2, hj2, m2, q2⟩ := key h2 a2
  obtain rfl : u = u' := by
    refine Prod.ext c1 (Fin.ext ?_)
    have h3 : wp u = u.2.val / 32 := rfl; have h4 : ln u = u.2.val % 32 := rfl
    have h3' : wp u' = u'.2.val / 32 := rfl; have h4' : ln u' = u'.2.val % 32 := rfl
    rw [w1] at l1; rw [w2, ← c1] at l2; omega
  obtain rfl := inits_once j1 hj1 j2 hj2 _ q1 _ q2 rfl
  obtain ⟨rfl, rfl, rfl⟩ := W.once h1 h2 (by unfold Entry.key; rw [p1, p2, m1, m2])
  have h5 := h1.is
  unfold Is at h5; rw [a1] at h5
  cases h5
  exact W.only h1 rfl e1 e2

theorem bar_eq {o1 o2 p : Nat} (h1 : Bar o1) (h2 : Bar o2) (h : o1 ≤ p ∧ p < o1 + 8) (h' : o2 ≤ p ∧ p < o2 + 8) : o1 = o2 := by unfold Bar at h1 h2; omega

/-- What sets a barrier up is one event, and causes what else is done there. -/
theorem word_ (hw : w.Ok) (hs : Seen k d runs P ts t i x r) (hev : H.ev e = .own t (t, i) k' y0) (hx : x.ph = 1) (hc : ld t.1 = ld w.blk) : ∃ z, (bars k d runs P ts H).Word H w z ∧ ∃ (u : Thread k) (i : Nat) (n : MbCount), H.ev z = .own u (u, i) 0 (.acc ⟨mb w.blk w.off, .fresh n⟩) := by
  obtain ⟨j, hj⟩ := Wd.set_up hw
  obtain ⟨z0, u, iz, yz, rz, n, hu, hsz, haz, hn, hz, -⟩ := W.setup hs hev (W.ph_key hx) hc.symm hj
  simp only at haz hn hz
  have hb0 := Wd.bar hw
  have in_z {l : Loc} : H.In z0 l ↔ l ∈ mb w.blk w.off := by simp [Exec.In, Exec.fp, hz, Ev.fp]
  have hz' : H.ev z0 = .own u (u, iz) 0 (.acc ⟨mb u.1 w.off, .fresh n⟩) := by rw [hu]; exact hz
  have rng {p : Nat} (h : w.off ≤ p ∧ p < w.off + 8) : 212992 ≤ p ∧ p < 213232 := by unfold Bar at hb0; omega
  have offs {t : Thread k} {i : Nat} {x : Entry} {r : Rec} (hs : Seen k d runs P ts t i x r) := W.off hs
  -- what an event at the barrier's bytes is
  have at_ {a : E} {p : Nat} (hi : ¬H.IsInit a) (hp : w.off ≤ p ∧ p < w.off + 8) (hl : H.In a (sm w.blk p)) : a = z0 ∨ (∃ t x i r q rd s v, Seen k d runs P ts t i x r ∧ x.act = .wait w.off q rd s ∧ t.1.val = w.blk ∧ H.ev a = .own t (t, i) 0 (.acc ⟨mb w.blk w.off, .read (.strong .relaxed s) (.test (.parity q)) v⟩)) ∨
      (∃ t x q rd s, t.1.val = w.blk ∧ Stay k d runs P ts H t x w.off q rd s a) ∨ ∃ t x up i0, Hit k d runs P ts H t x w.blk w.off up a i0 := by
    cases W.at_bar (rng hp) hi hl with
    | @init t i x r o n' hs' ha hc hp' he =>
      have ho := offs hs'; unfold Off at ho; rw [ha] at ho
      have ho' := (init_offsets ho).1
      obtain rfl : w.off = o := by unfold Bar at hb0; simp only at ho'; omega
      refine .inl (W.init_once (u := u) (u' := t) (c1 := 0) hsz hs' haz ha (Fin.ext (hu.trans hc.symm)) hz' (by rw [hu]; exact he)).symm
    | @test t i x r o q rd s v hs' ha hc hp' he =>
      have ho := offs hs'; unfold Off at ho; rw [ha] at ho
      obtain rfl := W.bar_eq hb0 ho hp hp'
      exact .inr (.inl ⟨t, x, i, r, q, rd, s, v, hs', ha, hc, he⟩)
    | @stay t x o q rd s hc hp' h =>
      obtain ⟨i, r, v, hs', ha, he⟩ := id h
      have ho := offs hs'; unfold Off at ho; rw [ha] at ho
      obtain rfl := W.bar_eq hb0 ho hp hp'
      exact .inr (.inr (.inl ⟨t, x, q, rd, s, hc, h⟩))
    | @hit t x o up i0 hp' h =>
      obtain ⟨w', _, _, hw', -, hb, ho, -⟩ := W.seat h
      obtain rfl := W.bar_eq hb0 (ho ▸ Wd.bar hw') hp hp'
      exact .inr (.inr (.inr ⟨t, x, up, i0, h⟩))
  have wz : H.Writes z0 := by simp [Exec.Writes, Exec.acc?, hz, Op.writes]
  have rz0 : ¬H.Reads z0 := by simp [Exec.Reads, Exec.acc?, hz, Op.reads]
  -- a path from it to the pair's first round, in every thread that comes here
  have path {t : Thread k} {i k1 : Nat} {x : Entry} {r : Rec} {y1 : Ev Loc} {b : E} (hs : Seen k d runs P ts t i x r) (hb : H.ev b = .own t (t, i) k1 y1) (hx : x.ph = 1) (hc : ld t.1 = ld w.blk) :
      ∃ (b' : E) (ib : Nat) (v' : Val), ib < i ∧ H.ev b' = .own t (t, ib) 2 (.acc ⟨[.cround (ld t.1) 1], .read (.strong .acquire .cluster) (.wait (.reached 512)) v'⟩) ∧ H.BasePath z0 b' ∧ ∀ (i' : Nat) (y : Entry) (r' : Rec), Seen k d runs P ts t i' y r' → y.ph = 1 → ib < i' := by
    obtain ⟨z1, u1, iz1, yz1, rz1, n1, hu1, hsz1, haz1, hn1, hz1, b', ib, v', ⟨yb, rb, hsb, hyb⟩, hlt, hb', hpath⟩ := W.setup hs hb (W.ph_key hx) hc.symm hj
    obtain rfl := W.init_once (c1 := 0) hsz hsz1 haz haz1 (Fin.ext (hu.trans hu1.symm)) hz' (by rw [hu]; exact hz1)
    refine ⟨b', ib, v', hlt, hb', hpath, fun i' y r' hs' hy => ?_⟩
    exact (W.lt_iff hsb hs').2 (by rw [hyb]; exact W.ph_key hy)
  have own_ {t : Thread k} {i k1 : Nat} {x : Entry} {r : Rec} {fp : Fp} {op : Op Empty .thread} {b : E} (hs : Seen k d runs P ts t i x r) (hb : H.ev b = .own t (t, i) k1 (.acc ⟨fp, op⟩)) (hx : x.ph = 1) (hc : ld t.1 = ld w.blk) (ho : ∀ v, op ≠ .nc v) (htc : H.tcgen05 b = false) : H.Cause z0 b := by
    obtain ⟨b', ib, v', hlt, hb', hpath, -⟩ := path hs hb hx hc
    exact W.ha.base_cause (hpath.trans (W.po_path hb' hb (.inl hlt) (by simp [tcgen05, hb']) htc)) (proxy_own hz nofun) (proxy_own hb fun _ v h => ho v (by cases h; rfl))
  have hcov {a : E} (hi : ¬H.IsInit a) (ho : H.Overlap a z0) : ∃ p, (w.off ≤ p ∧ p < w.off + 8) ∧ H.In a (sm w.blk p) := by
    obtain ⟨l, h1, h2⟩ := ho
    obtain ⟨p, rfl, h3, h4⟩ := mem_by.1 (in_z.1 h2)
    exact ⟨p, ⟨h3, h4⟩, h1⟩
  have fp_of {a : E} (h : H.fp a = mb w.blk w.off) : H.SameFp a z0 := fun l => by rw [in_z, Exec.In, h]
  have hitArr {a : E} (h : (bars k d runs P ts H).Arr w a) : H.obj a ∧ H.fp a = mb w.blk w.off := by
    obtain ⟨m, p, -, t, x, u, i0, -, h⟩ := h
    obtain ⟨q, wr, s, b, v, h1, -, h2, -⟩ := h.acc
    refine ⟨?_, h2⟩
    simp [Exec.obj, h1, Op.obj]
    cases h <;> rfl
  refine ⟨z0, ⟨⟨sm w.blk w.off, in_z.2 (mem_by.2 ⟨_, rfl, Nat.le_refl _, by omega⟩)⟩, wz, rz0, ?_, ?_, ?_, fun a h => fp_of (hitArr h).2, ?_, ?_⟩, u, iz, n, hz⟩
  · change _ = w.mode.state 0 ∅
    rw [Wd.fresh, ← hn]; simp [Exec.wv, hz, Exec.acc?]
  · intro a ha ho
    by_cases hi : H.IsInit a
    · exact .inl ⟨hi, by rintro ⟨_, _, h⟩; rw [hz] at h; cases h⟩
    obtain ⟨p, hp, hl⟩ := hcov hi ho
    right
    rcases at_ hi hp hl with rfl | ⟨_, _, _, _, _, _, _, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, he⟩ | ⟨t, x, up, i0, h⟩
    · exact .inl rfl
    · simp [Exec.Writes, Exec.acc?, he, Op.writes] at ha
    · simp [Exec.Writes, Exec.acc?, he, Op.writes] at ha
    · obtain ⟨m, p, h, -⟩ := W.arr_of hw h; exact .inr ⟨m, p, h⟩
  · intro b hr hf hi
    right
    obtain ⟨p, hp, hl⟩ := hcov hi ⟨sm w.blk w.off, (hf _).2 (in_z.2 (mem_by.2 ⟨_, rfl, Nat.le_refl _, by omega⟩)), in_z.2 (mem_by.2 ⟨_, rfl, Nat.le_refl _, by omega⟩)⟩
    rcases at_ hi hp hl with rfl | ⟨t, x, i, r, q, rd, s, v, hs, ha, hc, he⟩ | ⟨t, x, q, rd, s, hc, i, r, v, hs, ha, he⟩ | ⟨t, x, up, i0, h⟩
    · exact (rz0 hr).elim
    · obtain ⟨_, _, -, hwt, -⟩ := W.stay_seat hs ha
      exact own_ hs he hwt.1 (by rw [hc]) nofun (by simp [tcgen05, he])
    · obtain ⟨_, _, -, hwt, -⟩ := W.stay_seat hs ha
      exact own_ hs he hwt.1 (by rw [hc]) nofun (by simp [tcgen05, he])
    · obtain ⟨m, p, -, -, -, hat, -⟩ := W.arr_of hw h
      have hc := Wd.At.ld hw hat
      have sig {i : Nat} {i0 : E} {c : AsyncOp} {v : Val} {up : Upd} {r : Rec} (hs : Seen k d runs P ts t i x r) (hi : H.ev i0 = .own t (t, i) 0 (.issue c)) (he : H.ev b = .unit i0 (.signal (mb w.blk w.off) up v)) (ho : up.obj = true) (hp : ∀ b' ib v', H.ev b' = .own t (t, ib) 2 (.acc ⟨[.cround (ld t.1) 1], .read (.strong .acquire .cluster) (.wait (.reached 512)) v'⟩) → ib < i →
          (∀ (i' : Nat) (y : Entry) (r' : Rec), Seen k d runs P ts t i' y r' → y.ph = 1 → ib < i') → H.BasePath b' i0) : H.Cause z0 b := by
        obtain ⟨b', ib, v', hlt, hb', hpath, hord⟩ := path hs hi hat.1 hc
        exact .inr (.inr (.inr ⟨⟨_, _, _, _, _, hz⟩, by simp [Exec.obj, Exec.acc?, he, Access.signal, Op.obj, ho], i0, by simp [issueOf, he], BasePath.reach (hpath.trans (hp b' ib v' hb' hlt hord))⟩))
      cases h with
      | own hs ha he => exact own_ hs he hat.1 hc nofun (by simp [tcgen05, he])
      | sig hs ha hi he => exact sig hs hi he rfl fun b' ib v' hb' hlt _ => W.po_path hb' hi (.inl hlt) (by simp [tcgen05, hb']) (by simp [tcgen05, hi, AsyncOp.tcgen05, AsyncOp.committed])
      | com hs ha hc' hi he =>
        refine sig hs hi he rfl fun b' ib v' hb' hlt hord => ?_
        cases stands _ _ _ _ hs.mem with
        | s1 hw1 h2 g hg h =>
          unfold B1 at h; rw [ha] at h; simp only at h
          refine W.to_commit (g := g) hb' (by simp [tcgen05, hb']) hs ⟨h.1, by omega⟩ hw1 h2 hg hi (by simp [tcgen05, hi, AsyncOp.tcgen05, AsyncOp.committed]) fun i' y r' hs' hy _ => hord i' y r' hs' hy
        | s0 _ _ _ _ h => unfold B0 at h; rw [ha] at h; exact h.2.elim
        | s2 _ _ _ h => unfold B2 at h; rw [ha] at h; exact h.2.elim
        | s3 _ _ _ h => unfold B3 at h; rw [ha] at h; exact h.2.elim
        | start h => unfold BS at h; rw [ha] at h; exact h.2.elim
        | fin h => unfold BF at h; rw [ha] at h; exact h.2.elim
        | sR _ _ _ _ _ h => unfold BR at h; rw [ha] at h; exact h.2.elim
        | elect _ h | eR _ _ h | d0 _ _ _ _ h | d1 _ _ _ _ h | d3 _ h | ptr _ h => rw [h] at ha; cases ha
  · rintro q ⟨m, -, t, x, rd, s, hwt, i, r, v, hs, ha, he⟩
    refine fp_of ?_
    simp [Exec.fp, he, Ev.fp, hwt.2.1]
  · intro a ha b hr hf hi
    have hs : H.SameFp a b := fun l => (fp_of (hitArr ha).2 l).trans (hf l).symm
    refine .inr ⟨(hitArr ha).1, ?_, hs⟩
    obtain ⟨p, hp, hl⟩ := hcov hi ⟨sm w.blk w.off, (hf _).2 (in_z.2 (mem_by.2 ⟨_, rfl, Nat.le_refl _, by omega⟩)), in_z.2 (mem_by.2 ⟨_, rfl, Nat.le_refl _, by omega⟩)⟩
    rcases at_ hi hp hl with rfl | ⟨t, x, i, r, q, rd, s, v, hs, ha, hc, he⟩ | ⟨t, x, q, rd, s, hc, i, r, v, hs, ha, he⟩ | ⟨t, x, up, i0, h⟩
    · exact (rz0 hr).elim
    · simp [Exec.obj, Exec.acc?, he, Op.obj, Cond.obj]
    · simp [Exec.obj, Exec.acc?, he, Op.obj, Cond.obj]
    · obtain ⟨m, p, h, -⟩ := W.arr_of hw h; exact (hitArr ⟨m, p, h⟩).1
end Play
end Lachesis.MoeGemmSecond

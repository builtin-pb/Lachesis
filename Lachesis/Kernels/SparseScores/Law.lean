import Kernels.SparseScores.Bars
import Proofs.Kit.Matrix.Handoff

/-! # The barriers' plan keeps the ring's rules -/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

/-- How many a barrier counts. -/
def Wd.count : Wd → Nat | .qFull _ _ | .kFull _ _ => 2 | .qFree _ _ => 416 | .sFree _ _ => 128 | _ => 1
theorem Wd.set_up {w : Wd} (h : w.Ok) : ∃ j : Nat, inits[j]? = some (w.off, w.count) := by
  have key : ∀ p ∈ inits, ∃ j : Nat, inits[j]? = some p := fun p hp => List.mem_iff_getElem?.1 hp
  refine key _ ?_
  have h3 : ∀ s < 3, (qF s, 2) ∈ inits ∧ (sfqF s, 1) ∈ inits ∧ (qE s, 416) ∈ inits ∧ (kvF s, 2) ∈ inits ∧ (sfkF s, 1) ∈ inits ∧ (kvE s, 1) ∈ inits ∧ (tF s, 1) ∈ inits ∧ (tE s, 128) ∈ inits := by intro s hs; interval_cases s <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h3 w.ix h
  cases w <;> assumption
theorem Wd.fresh (w : Wd) : w.mode.state 0 ∅ = .mbar (MbState.fresh w.count) := by
  cases w <;> simp [mode, Mode.state, Mode.came, Mode.debt, Mode.brought, Mode.lump, MbState.fresh, count]
theorem inits_once : ∀ i < 24, ∀ j < 24, ∀ p ∈ inits[i]?, ∀ q ∈ inits[j]?, p.1 = q.1 → i = j := by decide

section
variable {k : KLaunch} {t : Thread k} {y : Entry} {i j : Nat}
/-! A step's entries are the thread's. -/
theorem in12h (hw : wp t = 12) (hi : i < its k t.1) (h : y ∈ head12 k t.1 (ln t = Elected k t.1 (wp t)) i) : y ∈ plan t := by
  refine in_job _ _ _ _ _ hi ?_; unfold job; rw [ite_eq_right (by omega), ite_eq_left hw]; exact (mem_task ..).2 (.inl h)
theorem in12s (hw : wp t = 12) (hi : i < its k t.1) (ho : Of k t.1 i j) (h : y ∈ split12 (ln t = Elected k t.1 (wp t)) i j) : y ∈ plan t := by
  refine in_job _ _ _ _ _ hi ?_; unfold job; rw [ite_eq_right (by omega), ite_eq_left hw]; exact (mem_task ..).2 (.inr (.inl ⟨j, ho, h⟩))
theorem in13s (hw : wp t = 13) (hi : i < its k t.1) (ho : Of k t.1 i j) (h : y ∈ split13 (ln t = Elected k t.1 (wp t)) i j) : y ∈ plan t := by
  refine in_job _ _ _ _ _ hi ?_; unfold job; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]; exact (mem_task ..).2 (.inr (.inl ⟨j, ho, h⟩))
theorem in14h (hw : wp t = 14) (hi : i < its k t.1) (h : y ∈ head14 k t.1 (ln t = Elected k t.1 (wp t)) i) : y ∈ plan t := by
  refine in_job _ _ _ _ _ hi ?_; unfold job; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]; exact (mem_task ..).2 (.inl h)
theorem in14s (hw : wp t = 14) (hi : i < its k t.1) (ho : Of k t.1 i j) (h : y ∈ split14 (ln t = Elected k t.1 (wp t)) i j) : y ∈ plan t := by
  refine in_job _ _ _ _ _ hi ?_; unfold job; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]; exact (mem_task ..).2 (.inr (.inl ⟨j, ho, h⟩))
theorem in15h (hw : wp t = 15) (hl : Lead t) (hi : i < its k t.1) (h : y ∈ head15 k t.1 i) : y ∈ plan t := by
  refine in_job _ _ _ _ _ hi ?_; unfold job; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; unfold only; rw [ite_eq_left (show ln t = Elected k t.1 (wp t) from hl)]; exact (mem_task ..).2 (.inl h)
theorem in15s (hw : wp t = 15) (hl : Lead t) (hi : i < its k t.1) (ho : Of k t.1 i j) (h : y ∈ split15 i j) : y ∈ plan t := by
  refine in_job _ _ _ _ _ hi ?_; unfold job; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; unfold only; rw [ite_eq_left (show ln t = Elected k t.1 (wp t) from hl)]; exact (mem_task ..).2 (.inr (.inl ⟨j, ho, h⟩))
theorem in15t (hw : wp t = 15) (hl : Lead t) (hi : i < its k t.1) (h : y ∈ tail15 k t.1 i) : y ∈ plan t := by
  refine in_job _ _ _ _ _ hi ?_; unfold job; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; unfold only; rw [ite_eq_left (show ln t = Elected k t.1 (wp t) from hl)]; exact (mem_task ..).2 (.inr (.inr h))
theorem in0h (hw : wp t < 12) (hi : i < its k t.1) (h : y ∈ head0 k t.1 i) : y ∈ plan t := by
  refine in_job _ _ _ _ _ hi ?_; unfold job; rw [ite_eq_left hw]; exact (mem_task ..).2 (.inl h)
theorem in0s (hw : wp t < 12) (hi : i < its k t.1) (ho : Of k t.1 i j) (h : y ∈ split0 k t.1 (wp t) (ln t) i j) : y ∈ plan t := by
  refine in_job _ _ _ _ _ hi ?_; unfold job; rw [ite_eq_left hw]; exact (mem_task ..).2 (.inr (.inl ⟨j, ho, h⟩))
theorem in0t (hw : wp t < 12) (hi : i < its k t.1) (h : y ∈ tail0 k t.1 i) : y ∈ plan t := by
  refine in_job _ _ _ _ _ hi ?_; unfold job; rw [ite_eq_left hw]; exact (mem_task ..).2 (.inr (.inr h))
/-- The fence with which the products of a third begin. -/
theorem fence15 (hw : wp t = 15) (hl : Lead t) (hi : i < its k t.1) (ho : Of k t.1 i j) {g : Nat} (hg : g < 3) : (⟨1, 128 * sj i j + 10 * g + 2, 5, .fence .tcAfter⟩ : Entry) ∈ plan t := by
  refine in15s hw hl hi ho ?_
  obtain rfl | rfl | rfl : g = 0 ∨ g = 1 ∨ g = 2 := by omega
  all_goals unfold split15 third; simp
end

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c' o m m' p p' : Nat} {x x' xf : Entry} {r r' : Rec} {e e' a b f i0 i1 : E} {up up' : Upd} {w w' : Wd} {y y' y0 : Ev Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- The plan's arrival at a barrier is every update of it. -/
theorem arr_of (hw : w.Ok) (hc : t.1.val = w.blk) (h : Hit k d runs P ts H t x w.off up e i0) : ∃ m p, (bars k d runs P ts H).arr w m p e ∧ up = w.mode.upd p ∧ p < w.mode.slots ∧ w.At m p t x ∧ (12 ≤ wp t → Lead t) := by
  obtain ⟨w', m, p, hw', hat, ho, hu, hp, hl⟩ := W.seat h
  obtain rfl := Wd.ext hw hw' (hc.symm.trans hat.2.1) ho
  exact ⟨m, p, ⟨hw, t, x, up, i0, hat, h⟩, hu, hp, hat, hl⟩

theorem arr_upd (h : (bars k d runs P ts H).arr w m p e) : ∃ t x i0, w.Ok ∧ w.At m p t x ∧ Hit k d runs P ts H t x w.off (w.mode.upd p) e i0 ∧ p < w.mode.slots ∧ (12 ≤ wp t → Lead t) := by
  obtain ⟨hw, t, x, u, i0, hat, h⟩ := h
  obtain ⟨m', p', -, hu, hp, hat', hl⟩ := W.arr_of hw hat.2.1 h
  obtain ⟨-, rfl⟩ := Wd.At.inj hw hat hat'
  exact ⟨t, x, i0, hw, hat, hu ▸ h, hp, hl⟩

theorem ph_key (h : x.ph = 1) : 60 < x.key (past k t.1) := by
  have : 1280 ≤ past k t.1 := by unfold past; omega
  unfold Entry.key; rw [h]; omega

/-- An ordinary event before an after-fence comes before the work of Tensor Memory issued behind it. -/
theorem to_tc (D : Doo t x i j y e) (Df : Doo t xf i' 0 (.fence .tcAfter) f) (D' : Doo t x' o j' (.issue c) i0) (h : i < i') (h' : i' < o) (hc : c.tcgen05 = true) (he : tcEv y = false := by rfl) : H.BasePath e i0 :=
  path_after Df.ev (W.po D.ev Df.ev (.inl h)) (W.po Df.ev D'.ev (.inl h')) (by simp [tcgen05, D'.ev, hc]) (not_allocator (D.tc.trans he))

/-- A barrier is set up once. -/
theorem init_once {u' : Thread k} {i2 : Nat} {x1 x2 : Entry} {r1 r2 : Rec} {n1 n2 : MbCount} {o : Nat} (h1 : Seen k d runs P ts u i x1 r1) (h2 : Seen k d runs P ts u' i2 x2 r2) (a1 : x1.act = .init o n1.1) (a2 : x2.act = .init o n2.1) (c1 : u.1 = u'.1)
    (e1 : H.ev a = .own u (u, i) 0 (.acc ⟨mb u.1 o, .fresh n1⟩)) (e2 : H.ev b = .own u' (u', i2) 0 (.acc ⟨mb u.1 o, .fresh n2⟩)) : a = b := by
  have key {t : Thread k} {i : Nat} {x : Entry} {r : Rec} {n : MbCount} (hs : Seen k d runs P ts t i x r) (ha : x.act = .init o n.1) : x.ph = 0 ∧ wp t = 13 ∧ ln t = Elected k t.1 (wp t) ∧ ∃ j < 24, x.n = 4 + j ∧ inits[j]? = some (o, n.1) := by
    cases W.st hs <;> try elsewhere ha
    case start h => unfold BS at h; rw [ha] at h; exact h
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

/-- **The barriers are set up before any thread of the block is past its first barrier**, and that comes before all that it does. -/
theorem setup (D : Doo t x i j y e) (hx : 52 < x.at_ k t.1) {j0 : Nat} {q : Nat × Nat} (hj : inits[j0]? = some q) :
    ∃ (z0 : E) (u : Thread k) (i0 : Nat) (yz : Entry) (rz : Rec) (n : MbCount), u.1 = t.1 ∧ Seen k d runs P ts u i0 yz rz ∧ yz.act = .init q.1 n.1 ∧ n.1 = q.2 ∧ H.ev z0 = .own u (u, i0) 0 (.acc ⟨mb t.1 q.1, .fresh n⟩) ∧
      ∃ (qb : E) (ib n3 : Nat) (v3 : Val) (xb : Entry), xb.at_ k t.1 = 52 ∧ ib < i ∧ Doo t xb ib 3 (barW t.1 false n3 v3) qb ∧ H.BasePath z0 qb := by
  have hW := elected_lt (k := k) t.1 13
  obtain ⟨u, hu1, hu2⟩ := W.thread t.1 (416 + Elected k t.1 13) (W.set.cta t) (by omega)
  have hw : wp u = 13 := by change u.2.val / 32 = 13; omega
  have hln : ln u = Elected k u.1 (wp u) := by rw [hw, hu1]; change u.2.val % 32 = _; omega
  have hct : u.1 = t.1 := Fin.ext hu1
  obtain ⟨x2, i2, y2, a, xb, ib, v3, n3, qb, h1, D2, h3, h4, h5, D3, -, hp⟩ := W.gate D false hct nofun nofun hx
  have hj' : j0 < 24 := (List.getElem?_eq_some_iff.1 hj).1
  have hy0 : (⟨0, 4 + j0, 2, .init q.1 q.2⟩ : Entry) ∈ plan u := by
    refine in_start _ _ _ _ _ ?_
    unfold start Pf.only
    rw [ite_eq_left hln]
    simp only [hw, ↓reduceIte, List.mem_append, List.mem_cons, List.mem_map]
    exact .inl (.inl (.inl (.inl (.inl (.inr (.inr (.inl ⟨(q, j0), List.mem_zipIdx_iff_getElem?.2 hj, rfl⟩)))))))
  obtain ⟨⟨r2, hs2⟩, hev2⟩ := D2
  obtain ⟨i0, rz, hlt0, hsz⟩ := W.past_ hs2 hy0 (by change _ < x2.at_ k u.1; rw [h1]; simp only [Entry.key, bkey]; simp; omega)
  have hd := hsz.is
  unfold Is at hd
  obtain ⟨n, hn, hv⟩ : ∃ n : MbCount, n.1 = q.2 ∧ (rz.own[0]?).bind (·[0]?) = some (.acc ⟨mb u.1 q.1, .fresh n⟩) := by cases hd with | init n hn => exact ⟨n, hn, rfl⟩
  obtain ⟨z0, hz0⟩ := W.there hsz hev2 (.inl hlt0) hv
  have hza : H.BasePath z0 a := W.path ⟨⟨rz, hsz⟩, hz0⟩ ⟨⟨r2, hs2⟩, hev2⟩ (.inl hlt0) rfl h3
  exact ⟨z0, u, i0, _, rz, n, hct, hsz, by rw [hn], hn, by rw [hct] at hz0; exact hz0, qb, ib, n3, v3, xb, h4, h5, D3, hza.trans hp⟩

theorem bar_eq {o1 o2 p : Nat} (h1 : Bar o1) (h2 : Bar o2) (h : o1 ≤ p ∧ p < o1 + 8) (h' : o2 ≤ p ∧ p < o2 + 8) : o1 = o2 := by unfold Bar at h1 h2; omega

/-- What sets a barrier up is one event, and causes what else is done there. -/
theorem word_ (hw : w.Ok) (D : Doo t x i j y e) (hx : x.ph = 1) (hc : t.1.val = w.blk) : ∃ z, (bars k d runs P ts H).Word H w z ∧ ∃ (u : Thread k) (i : Nat) (n : MbCount), H.ev z = .own u (u, i) 0 (.acc ⟨mb w.blk w.off, .fresh n⟩) := by
  obtain ⟨j0, hj⟩ := Wd.set_up hw
  have hx52 {t : Thread k} {x : Entry} (hx : x.ph = 1) : 52 < x.at_ k t.1 := by have := W.ph_key (t := t) hx; unfold Entry.at_; omega
  obtain ⟨z0, u, iz, yz, rz, n, hu, hsz, haz, hn, hz, -⟩ := W.setup D (hx52 hx) hj
  simp only at haz hn hz
  rw [hc] at hz
  have hu : u.1.val = w.blk := by rw [hu, hc]
  have hb0 := Wd.bar hw
  have in_z {l : Loc} : H.In z0 l ↔ l ∈ mb w.blk w.off := by simp [Exec.In, Exec.fp, hz, Ev.fp]
  have hz' : H.ev z0 = .own u (u, iz) 0 (.acc ⟨mb u.1 w.off, .fresh n⟩) := by rw [hu]; exact hz
  have rng {p : Nat} (h : w.off ≤ p ∧ p < w.off + 8) : 203520 ≤ p ∧ p < 203712 := by unfold Bar at hb0; omega
  -- what an event at the barrier's bytes is
  have at_ {a : E} {p : Nat} (hi : ¬H.IsInit a) (hp : w.off ≤ p ∧ p < w.off + 8) (hl : H.In a (sm w.blk p)) : a = z0 ∨ (∃ t x i r q v, Seen k d runs P ts t i x r ∧ x.act = .wait w.off q ∧ t.1.val = w.blk ∧ H.ev a = .own t (t, i) 0 (.acc ⟨mb w.blk w.off, .read (.strong .relaxed .cta) (.test (.parity q)) v⟩)) ∨
      (∃ t x q, t.1.val = w.blk ∧ Stay k d runs P ts H t x w.off q a) ∨ ∃ t x up i0, t.1.val = w.blk ∧ Hit k d runs P ts H t x w.off up a i0 := by
    cases W.at_bar (rng hp) hi hl with
    | @init t i x r o n' hs' ha hc hp' he =>
      have ho := W.off hs'; unfold Off at ho; rw [ha] at ho
      have ho' := (show ∀ p ∈ inits, p.1 % 8 = 0 from by decide) _ ho
      obtain rfl : w.off = o := by unfold Bar at hb0; simp only at ho'; omega
      refine .inl (W.init_once (u := u) (u' := t) hsz hs' haz ha (Fin.ext (hu.trans hc.symm)) hz' (by rw [hu]; exact he)).symm
    | @test t i x r o q v hs' ha hc hp' he =>
      have ho := W.off hs'; unfold Off at ho; rw [ha] at ho
      obtain rfl := W.bar_eq hb0 ho hp hp'
      exact .inr (.inl ⟨t, x, i, r, q, v, hs', ha, hc, he⟩)
    | @stay t x o q hc hp' h =>
      obtain ⟨i, r, v, hs', ha, he⟩ := id h
      have ho := W.off hs'; unfold Off at ho; rw [ha] at ho
      obtain rfl := W.bar_eq hb0 ho hp hp'
      exact .inr (.inr (.inl ⟨t, x, q, hc, h⟩))
    | @hit t x o up i0 hc hp' h =>
      obtain ⟨w', _, _, hw', -, ho, -⟩ := W.seat h
      obtain rfl := W.bar_eq hb0 (ho ▸ Wd.bar hw') hp hp'
      exact .inr (.inr (.inr ⟨t, x, up, i0, hc, h⟩))
  have wz : H.Writes z0 := by simp [Exec.Writes, Exec.acc?, hz, Op.writes]
  have rz0 : ¬H.Reads z0 := by simp [Exec.Reads, Exec.acc?, hz, Op.reads]
  -- a path from it to the first barrier, in every thread that comes here
  have path {t : Thread k} {i k1 : Nat} {x : Entry} {y1 : Ev Loc} {b : E} (hb : Doo t x i k1 y1 b) (hx : x.ph = 1) (hc : t.1.val = w.blk) :
      ∃ (qb : E) (ib n3 : Nat) (v3 : Val) (xb : Entry), xb.at_ k t.1 = 52 ∧ ib < i ∧ Doo t xb ib 3 (barW t.1 false n3 v3) qb ∧ H.BasePath z0 qb := by
    obtain ⟨z1, u1, iz1, yz1, rz1, n1, hu1, hsz1, haz1, hn1, hz1, h⟩ := W.setup hb (hx52 hx) hj
    obtain rfl := W.init_once hsz hsz1 haz haz1 (Fin.ext (by rw [hu, hu1, hc])) hz' (by rw [hu, ← hc]; exact hz1)
    exact h
  have own_ {t : Thread k} {i k1 : Nat} {x : Entry} {r : Rec} {fp : Fp} {op : Op Empty .thread} {b : E} (hs : Seen k d runs P ts t i x r) (hb : H.ev b = .own t (t, i) k1 (.acc ⟨fp, op⟩)) (hx : x.ph = 1) (hc : t.1.val = w.blk) (ho : ∀ v, op ≠ .nc v) (htc : H.tcgen05 b = false) : H.Cause z0 b := by
    obtain ⟨qb, ib, n3, v3, xb, -, hlt, hb', hpath⟩ := path ⟨⟨r, hs⟩, hb⟩ hx hc
    exact W.ha.base_cause (hpath.trans (W.po_path hb'.ev hb (.inl hlt) (hb'.tc.trans rfl) htc)) (proxy_own hz nofun) (proxy_own hb fun _ v h => ho v (by cases h; rfl))
  have hcov {a : E} (hi : ¬H.IsInit a) (ho : H.Overlap a z0) : ∃ p, (w.off ≤ p ∧ p < w.off + 8) ∧ H.In a (sm w.blk p) := by
    obtain ⟨l, h1, h2⟩ := ho
    obtain ⟨p, rfl, h3, h4⟩ := mem_by.1 (in_z.1 h2)
    exact ⟨p, ⟨h3, h4⟩, h1⟩
  have fp_of {a : E} (h : H.fp a = mb w.blk w.off) : H.SameFp a z0 := fun l => by rw [in_z, Exec.In, h]
  have hitArr {a : E} (h : (bars k d runs P ts H).Arr w a) : H.obj a ∧ H.fp a = mb w.blk w.off := by
    obtain ⟨m, p, -, t, x, u, i0, hat, h⟩ := h
    obtain ⟨q, s, b, v, h1, -, h2, -⟩ := h.acc
    refine ⟨?_, by rw [h2, hat.2.1]⟩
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
    rcases at_ hi hp hl with rfl | ⟨_, _, _, _, _, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, _, he⟩ | ⟨t, x, up, i0, hc, h⟩
    · exact .inl rfl
    · simp [Exec.Writes, Exec.acc?, he, Op.writes] at ha
    · simp [Exec.Writes, Exec.acc?, he, Op.writes] at ha
    · obtain ⟨m, p, h, -⟩ := W.arr_of hw hc h; exact .inr ⟨m, p, h⟩
  · intro b hr hf hi
    right
    obtain ⟨p, hp, hl⟩ := hcov hi ⟨sm w.blk w.off, (hf _).2 (in_z.2 (mem_by.2 ⟨_, rfl, Nat.le_refl _, by omega⟩)), in_z.2 (mem_by.2 ⟨_, rfl, Nat.le_refl _, by omega⟩)⟩
    rcases at_ hi hp hl with rfl | ⟨t, x, i, r, q, v, hs, ha, hc, he⟩ | ⟨t, x, q, hc, i, r, v, hs, ha, he⟩ | ⟨t, x, up, i0, hc, h⟩
    · exact (rz0 hr).elim
    · obtain ⟨_, _, -, hwt, -⟩ := W.stay_seat hs ha
      exact own_ hs he hwt.1 hc nofun (by simp [tcgen05, he])
    · obtain ⟨_, _, -, hwt, -⟩ := W.stay_seat hs ha
      exact own_ hs he hwt.1 hc nofun (by simp [tcgen05, he])
    · obtain ⟨m, p, -, -, -, hat, -⟩ := W.arr_of hw hc h
      have sig {i : Nat} {i0 : E} {c : AsyncOp} {v : Val} {up : Upd} (D : Doo t x i 0 (.issue c) i0) (he : H.ev b = .unit i0 (.signal (mb t.1 w.off) up v)) (ho : up.obj = true) (hp : ∀ qb ib n3 v3 xb, xb.at_ k t.1 = 52 → ib < i → Doo t xb ib 3 (barW t.1 false n3 v3) qb → H.BasePath qb i0) : H.Cause z0 b := by
        obtain ⟨qb, ib, n3, v3, xb, h1, hlt, hb', hpath⟩ := path D hat.1 hc
        exact .inr (.inr (.inr ⟨⟨_, _, _, _, _, hz⟩, by simp [Exec.obj, Exec.acc?, he, Access.signal, Op.obj, ho], i0, by simp [issueOf, he], BasePath.reach (hpath.trans (hp qb ib n3 v3 xb h1 hlt hb'))⟩))
      cases h with
      | own hs ha he => exact own_ hs he hat.1 hc nofun (by simp [tcgen05, he])
      | sig hs ha hi he => exact sig ⟨⟨_, hs⟩, hi⟩ he rfl fun qb ib n3 v3 xb _ hlt hb' => W.path hb' ⟨⟨_, hs⟩, hi⟩ (.inl hlt) rfl rfl
      | @com i r e i0 v hs ha hi he =>
        refine sig ⟨⟨_, hs⟩, hi⟩ he rfl fun qb ib n3 v3 xb h1 hlt hb' => ?_
        have D : Doo t x i 0 (.issue .commit) i0 := ⟨⟨_, hs⟩, hi⟩
        cases W.st hs <;> try elsewhere ha
        case s15 hw1 hel i1 j1 hi1 hj1 h =>
          unfold S15 at h; rw [ha] at h; simp only at h
          obtain ⟨i2, f, h2, Df⟩ := W.fence_ D (fence15 hw1 hel hi1 hj1 (g := 0) (by decide)) rfl (lt_at rfl h.1 (by dsimp only; omega))
          exact W.to_tc hb' Df D ((W.idx hb' Df).2 (by rw [h1]; exact hx52 rfl)) h2 rfl
  · rintro q ⟨m, -, t, x, hwt, i, r, v, hs, ha, he⟩
    refine fp_of ?_
    simp [Exec.fp, he, Ev.fp, hwt.2.1]
  · intro a ha b hr hf hi
    have hs : H.SameFp a b := fun l => (fp_of (hitArr ha).2 l).trans (hf l).symm
    refine .inr ⟨(hitArr ha).1, ?_, hs⟩
    obtain ⟨p, hp, hl⟩ := hcov hi ⟨sm w.blk w.off, (hf _).2 (in_z.2 (mem_by.2 ⟨_, rfl, Nat.le_refl _, by omega⟩)), in_z.2 (mem_by.2 ⟨_, rfl, Nat.le_refl _, by omega⟩)⟩
    rcases at_ hi hp hl with rfl | ⟨t, x, i, r, q, v, hs, ha, hc, he⟩ | ⟨t, x, q, hc, i, r, v, hs, ha, he⟩ | ⟨t, x, up, i0, hc, h⟩
    · exact (rz0 hr).elim
    · simp [Exec.obj, Exec.acc?, he, Op.obj, Cond.obj]
    · simp [Exec.obj, Exec.acc?, he, Op.obj, Cond.obj]
    · obtain ⟨m, p, h, -⟩ := W.arr_of hw hc h; exact (hitArr ⟨m, p, h⟩).1
end Play
end Lachesis.SparseScores.Pf

import Kernels.FA4Causal.Init
import Proofs.Kit.Matrix.Handoff

/-! # What a wait has heard

The ring of all barriers of the tiles in one execution: each phase of each barrier has its arrivals, one a seat (`Sync`), and who is past a wait for `m` phases comes after each arrival of these.
-/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- The bytes of a barrier of block `c`. -/
def Wd.fp (c : Nat) : Wd → Fp | .bar z => [.bar c (bar_ z)] | wd => mb c wd.off
/-- The stage of a record in which its thread arrives, and that in which it waits. -/
def Wd.stA (wd : Wd) : Nat := if wd.isBar then 2 else 0
def Wd.stW (wd : Wd) : Nat := if wd.isBar then 3 else 1

/-- Event `a` takes seat `p` of phase `n` of barrier `wd` for entry `x` of thread `t`: it is the thread's own, or the signal of what `e0` issued. -/
structure Hits (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (wd : Wd) (n p : Nat) (t : Thread k) (x : Item) (i : Nat) (e0 a : E) : Prop where
  seat : Arrives_ k q t.1 (wld runs t) (wp t) (ln t) wd n p x.place
  does : wd.Does p x.act
  src : ∃ y, Do k q runs P ts F' H t x i wd.stA y e0 ∧ (a = e0 ∨ wd.isBar = false ∧ H.issueOf a = some e0 ∧ ∃ op, y = .issue op)
  upd : Update H a (wd.mode.upd p)
  fp : H.fp a = wd.fp t.1
  scope : (H.scope? a = some .cta ∨ H.scope? a = some .cluster) ∧ H.proxy a = .generic

/-! ## What an arrival does -/

/-- Takes apart what an arrival does. -/
macro "does" h:ident : tactic => `(tactic| (simp only [Wd.Does] at $h:ident; (try split at $h:ident); all_goals (try first | (cases $h:ident; done) | (obtain ⟨_, _, _, _, _, _, h'⟩ := $h:ident; cases h'; done) | (obtain ⟨_, _, h'⟩ := $h:ident; cases h'; done))))

theorem Wd.Does.arrive {wd : Wd} {p o tx : Nat} (h : wd.Does p (.arrive o tx)) (hp : p < wd.mode.slots) : wd.isBar = false ∧ o = wd.off ∧ wd.mode.upd p = .mb 1 (tx : Nat) := by
  cases wd <;> does h
  case qF.isTrue h0 | kF.isTrue h0 | an.isTrue h0 => subst h0; cases h; exact ⟨rfl, rfl, rfl⟩
  all_goals
    cases h
    refine ⟨rfl, rfl, ?_⟩
    simp only [mode, Mode.slots, List.length_nil] at hp
    simp only [mode, Mode.upd, List.sum_nil]
    split
    · rfl
    · first | rfl | (rw [ite_eq_left (by omega)]; rfl)
theorem Wd.Does.load {wd : Wd} {p o o' : Nat} {x col row h b} (hd : wd.Does p (.load o o' x col row h b)) (hp : p < wd.mode.slots) : wd.isBar = false ∧ o' = wd.off ∧ wd.mode.upd p = .mb 0 (-16384) := by
  cases wd <;> does hd
  all_goals
    rename_i h0
    obtain ⟨_, _, _, _, _, _, h⟩ := hd
    cases h
    simp only [mode, Mode.slots, List.length_nil, List.length_cons] at hp
    have : p = 1 ∨ p = 2 := by omega
    rcases this with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
theorem Wd.Does.commit {wd : Wd} {p o : Nat} (h : wd.Does p (.commit o)) (hp : p < wd.mode.slots) : wd.isBar = false ∧ o = wd.off ∧ wd.mode.upd p = .mb 1 0 := by
  cases wd <;> does h
  all_goals
    cases h
    simp only [mode, Mode.slots, List.length_nil] at hp
    obtain rfl : p = 0 := by omega
    exact ⟨rfl, rfl, rfl⟩
theorem Wd.Does.ask {wd : Wd} {p : Nat} (h : wd.Does p .ask) (hp : p < wd.mode.slots) : wd = .an ∧ p = 1 := by
  cases wd <;> does h
  simp only [mode, Mode.slots, List.length_nil, List.length_cons] at hp
  exact ⟨rfl, by omega⟩
theorem Wd.Does.bar {wd : Wd} {p s n : Nat} {b : Fin 16} {ws : Bool} (h : wd.Does p (.bar s b n ws)) : ∃ z, wd = .bar z ∧ b = bar_ z ∧ n = 64 := by
  cases wd <;> does h
  obtain ⟨_, _, h⟩ := h; cases h; exact ⟨_, rfl, rfl, rfl⟩

theorem Waits_.act {k q c W w l} {wd : Wd} {m : Nat} {x : Entry} (h : Waits_ k q c W w l wd m x) (hb : wd.isBar = false) : x.act = .wait wd.off (odd m) := by
  cases h <;> first | rfl | cases hb
theorem Waits_.act_bar {k q c W w l} {z m : Nat} {x : Entry} (h : Waits_ k q c W w l (.bar z) m x) : ∃ s, x.act = .bar s (bar_ z) 64 true := by
  cases h <;> exact ⟨_, rfl⟩
theorem Waits_.late {k q c W w l} {wd : Wd} {m : Nat} {x : Entry} (h : Waits_ k q c W w l wd m x) : Place.lt (0, 22, 1) x.place := by
  cases h <;> exact .inl (Nat.succ_pos _)
theorem Arrives_.late {k q c W w l} {wd : Wd} {n p : Nat} {pl : Place} (h : Arrives_ k q c W w l wd n p pl) : Place.lt (0, 22, 1) pl := by
  cases h <;> first | exact .inl (Nat.succ_pos _) | exact .inr ⟨rfl, .inl (show 22 < 30 by omega)⟩

/-- An event at a barrier of the tiles: its setting up, a wait's two readings, or an arrival. -/
inductive AtWord (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c : Nat) (wd : Wd) (e : E) : Prop
  | init {t x i n} (hw : wd.isBar = false) (hc : t.1.val = c) (ha : x.act = .init wd.off n.1) (D : Do k q runs P ts F' H t x i 0 (.acc ⟨mb t.1 wd.off, .fresh n⟩) e)
  | test {t x i b v m} (hw : wd.isBar = false) (hc : t.1.val = c) (hx : Waits_ k q t.1 (wld runs t) (wp t) (ln t) wd m x.toEntry) (D : Do k q runs P ts F' H t x i 0 (.acc ⟨mb t.1 wd.off, .read (.strong .relaxed .cta) (.test (.parity b)) v⟩) e)
  | wait {t x i m cd v} (hc : t.1.val = c) (hx : Waits_ k q t.1 (wld runs t) (wp t) (ln t) wd m x.toEntry) (D : Do k q runs P ts F' H t x i wd.stW (.acc ⟨wd.fp t.1, .read (.strong .acquire .cta) (.wait cd) v⟩) e) (hcd : wd.isBar = false → cd = .parity (odd m)) (ho : cd.obj = true)
  | hit {t x i n p e0} (hc : t.1.val = c) (h : Hits k q runs P ts F' H wd n p t x i e0 e)

/-- Behind each wait of warp 12 but the last of a tile stands an after-fence. -/
theorem Waits_.fenced {k q c W l} {wd : Wd} {m : Nat} {x : Entry} (h : Waits_ k q c W 12 l wd m x) : wd = .an ∨ (⟨x.t, x.j, x.s + 1, .fence .tcAfter⟩ : Entry) ∈ prog k q c W 12 l := by
  have n1 := fun t => n_pos (k := k) (q := q) (c := c) (W := W) t
  cases h with
  | an => exact .inl rfl
  | nt h | kF h | kU h | qF h | qU h | ntE h | kUE h | qFE h | qUE h | ly h | hd0 h | sc h | hd h | hdE h => omega
  | bar0 h | bar h | sd h | sn h | snE h => omega
  | @qFm t u h ht hu =>
    refine .inr (in12 h ht (.inl ⟨0, n1 t, ?_⟩))
    unfold part12; dsimp only; rw [ite_eq_left rfl]; interval_cases u <;> mm
  | @kFm t j h ht hj =>
    refine .inr (in12 h ht (.inl ⟨j, hj, ?_⟩))
    unfold part12; dsimp only
    by_cases h0 : j = 0
    · subst h0; rw [ite_eq_left rfl, ite_eq_left rfl]; mm
    · rw [ite_eq_right h0, ite_eq_right h0]; mm
  | @vFm t j h ht h1 hj =>
    rcases Nat.lt_or_ge j (W.n k q c t) with hj' | hj'
    · refine .inr (in12 h ht (.inl ⟨j, hj', ?_⟩))
      dsimp only; rw [ite_eq_left hj']; unfold part12; dsimp only; rw [ite_eq_right (by omega)]; mm
    · obtain rfl : j = W.n k q c t := by omega
      refine .inr (in12 h ht (.inr fun m => ?_))
      dsimp only; rw [ite_eq_right (by omega)]; unfold step12; dsimp only; mm
  | @rd t j u h ht h1 hj hu =>
    rcases Nat.lt_or_ge j (W.n k q c t) with hj' | hj'
    · refine .inr (in12 h ht (.inl ⟨j, hj', ?_⟩))
      dsimp only; rw [ite_eq_left hj']; unfold part12 weigh; dsimp only; rw [ite_eq_right (by omega)]; interval_cases u <;> mm
    · obtain rfl : j = W.n k q c t := by omega
      refine .inr (in12 h ht (.inr fun m => ?_))
      dsimp only; rw [ite_eq_right (by omega)]; unfold step12 weigh; dsimp only; interval_cases u <;> mm
  | @tl t j u h ht h1 hj hu =>
    rcases Nat.lt_or_ge j (W.n k q c t) with hj' | hj'
    · refine .inr (in12 h ht (.inl ⟨j, hj', ?_⟩))
      dsimp only; rw [ite_eq_left hj']; unfold part12 weigh; dsimp only; rw [ite_eq_right (by omega)]; interval_cases u <;> mm
    · obtain rfl : j = W.n k q c t := by omega
      refine .inr (in12 h ht (.inr fun m => ?_))
      dsimp only; rw [ite_eq_right (by omega)]; unfold step12 weigh; dsimp only; interval_cases u <;> mm
theorem Arrives_.commit_at {k q c W w l} {wd : Wd} {n p o : Nat} {pl : Place} (h : Arrives_ k q c W w l wd n p pl) (hd : wd.Does p (.commit o)) : w = 12 ∧ ∃ t < W.T, pl.1 = t + 1 ∧ (0 < pl.2.1 ∨ 1 < pl.2.2) ∧ (pl.2.1 < W.n k q c t ∨ pl.2.1 = W.n k q c t ∧ pl.2.2 < 48) := by
  have h1 := h.inv
  have n1 := fun t => n_pos (k := k) (q := q) (c := c) (W := W) t
  cases wd <;> does hd <;> simp only [ArrivesInv] at h1
  case kU s =>
    obtain ⟨t, j, h2, -, h3, -, ⟨h5, -, -, rfl⟩ | ⟨h5, h6, -, -, rfl⟩⟩ := h1
    · exact ⟨h2, t, h3, rfl, by simp only; split_ifs <;> omega, .inl h5⟩
    · refine ⟨h2, t, h3, rfl, .inl h5, ?_⟩
      simp only; split_ifs <;> omega
  case sc u =>
    obtain ⟨t, j, h2, -, -, h3, h5, -, -, rfl⟩ := h1
    exact ⟨h2, t, h3, rfl, by simp only; split_ifs <;> omega, .inl h5⟩
  case qU u | sd u =>
    obtain ⟨h2, -, h4, h3, -, rfl⟩ := h1
    have := n1 n
    exact ⟨h2, n, h3, rfl, .inl (by simp only; omega), .inr ⟨rfl, by simp only; omega⟩⟩
theorem place_one {k q c W w l} (hw : w < 16) {x y : Entry} (hx : x ∈ prog k q c W w l) (hy : y ∈ prog k q c W w l) (h : x.place = y.place) : x = y := by
  have ha := asc (k := k) (q := q) (c := c) (W := W) (l := l) hw
  by_contra hne
  have ir : ∀ {a b : Entry}, a.lt b → a.place ≠ b.place := by
    intro a b h e; unfold Entry.lt at h; simp only [Entry.place, Prod.mk.injEq] at e; omega
  rcases List.pairwise_iff_getElem.1 ha with h1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  rcases Nat.lt_trichotomy i j with h2 | h2 | h2
  · exact ir (h1 i j hi hj h2) h
  · subst h2; exact hne rfl
  · exact ir (h1 j i hj hi h2) h.symm
theorem first_fence {k q c W l t} (ht : t < W.T) : (⟨t + 1, 0, 1, .fence .tcAfter⟩ : Entry) ∈ prog k q c W 12 l :=
  in12 rfl ht (.inl ⟨0, n_pos _, by unfold part12; dsimp only; rw [ite_eq_left rfl]; mm⟩)

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' m n p c : Nat} {x x' : Item} {r r' : Rec} {e e' i0 a b : E} {y y' : Ev Loc} {wd : Wd}
include W

/-- An event comes after the waits that the plan has before its entry. -/
theorem waited (hD : Do k q runs P ts F' H t x i j y e) {en : Entry} (hx : Waits_ k q t.1 (wld runs t) (wp t) (ln t) wd m en) (hlt : en.lt x.toEntry) :
    ∃ (x' : Item) (i' : Nat) (y' : Ev Loc) (e' : E), x'.toEntry = en ∧ i' < i ∧ Do k q runs P ts F' H t x' i' wd.stW y' e' ∧ H.tcgen05 e' = false := by
  obtain ⟨⟨r, hs⟩, hev⟩ := hD
  obtain ⟨i', m', r', hi, hs'⟩ := W.done_ hs.came (hx.mem (W.wp_lt t)) hlt
  have hd := hs'.is
  have : ∃ y', (r'.own[wd.stW]?).bind (·[0]?) = some y' ∧ ∃ fp sc cd v, y' = .acc ⟨fp, .read sc (.wait cd) v⟩ := by
    unfold Is at hd
    cases hx <;> cases hd <;> exact ⟨_, rfl, _, _, _, _, rfl⟩
  obtain ⟨y', hy', fp, sc, cd, v, rfl⟩ := this
  obtain ⟨e', he'⟩ := W.there hs' hev (.inl hi) hy'
  exact ⟨_, i', _, e', rfl, hi, he', by simp [tcgen05, he'.ev]⟩

/-- What an ordinary event does before another of its thread. -/
theorem path (h : Do k q runs P ts F' H t x i j y e) (h' : Do k q runs P ts F' H t x' i' j' y' e') (hlt : i < i' ∨ i = i' ∧ j < j') (a : H.tcgen05 e = false) (b : H.tcgen05 e' = false) : H.BasePath e e' := W.V.path h.ev h'.ev hlt a b
theorem idx (h : Do k q runs P ts F' H t x i j y e) (h' : Do k q runs P ts F' H t x' i' j' y' e') : i < i' ↔ x.toEntry.lt x'.toEntry := by
  obtain ⟨⟨_, h1⟩, -⟩ := h; obtain ⟨⟨_, h2⟩, -⟩ := h'; exact W.lt_iff h1.came h2.came

theorem lead_lt (c w : Nat) : (world runs c).lead w < 32 := Nat.mod_lt _ (by decide)
omit W in
theorem lane_lt (t : Thread k) : ln t < 32 := Nat.mod_lt _ (by decide)

/-- An entry of a trace has its two tables' lines. -/
theorem ent_waits (h : Came P ts F' t i x) : WaitsAll k q t.1 (wld runs t) (wp t) (ln t) x.toEntry := (waits_all (W.wp_lt t)).all _ (W.ent h)
theorem ent_arrives (h : Came P ts F' t i x) : ArrivesAll k q t.1 (wld runs t) (wp t) (ln t) x.toEntry := (arrives_all (W.wp_lt t)).all _ (W.ent h)
theorem ent_far (h : Came P ts F' t i x) : Far (wld runs t) (wp t) (ln t) x.toEntry := (far (W.wp_lt t) (Nat.mod_lt _ (by decide))).all _ (W.ent h)

/-- **What a thread does past the first lines comes after the setting up of each barrier.** -/
theorem set_up (hD : Do k q runs P ts F' H t x i j y e) (hx : Place.lt (0, 22, 1) x.place) {o cn : Nat} {pl : Place} (ho : (o, pl, cn) ∈ ini) :
    ∃ (z : E) (u : Thread k) (xz : Item) (iz : Nat) (n : MbCount), u.1 = t.1 ∧ xz.act = .init o cn ∧ n.1 = cn ∧ Do k q runs P ts F' H u xz iz 0 (.acc ⟨mb t.1 o, .fresh n⟩) z ∧ ∃ (x' : Item) (ib jb : Nat) (yb : Ev Loc) (b : E), ib < i ∧ Do k q runs P ts F' H t x' ib jb yb b ∧ H.tcgen05 b = false ∧ x'.t = 0 ∧ H.BasePath z b := by
  classical
  obtain ⟨⟨r, hs⟩, hev⟩ := id hD
  have U := uses0 W.V W.L (W.clean 1 t.1) le_rfl
  have bars {u : Thread k} : (⟨0, 20, 1, .bar 154 0 0 true⟩ : Entry) ∈ prog k q u.1 (wld runs u) (wp u) (ln u) ∧ (⟨0, 22, 1, .bar 174 0 0 true⟩ : Entry) ∈ prog k q u.1 (wld runs u) (wp u) (ln u) := by
    constructor <;> refine in_before (List.mem_append_left _ ?_) <;> unfold start <;> mm
  obtain ⟨i1, m1, r1, hi1, hs1⟩ := W.done_ hs.came (bars (u := t)).1 (by unfold Entry.lt; simp only [Place.lt, Entry.place] at hx; simp only; omega)
  obtain ⟨i2, m2, r2, hi2, hs2⟩ := W.done_ hs.came (bars (u := t)).2 hx
  have hlt : i1 < i2 := (W.lt_iff hs1.came hs2.came).2 (by unfold Entry.lt; simp)
  have at_ {i : Nat} {s m j : Nat} {r : Rec} (h : Seen k q runs P ts F' t i ⟨⟨0, j, 1, .bar s 0 0 true⟩, m⟩ r) : AtBar t.1 0 r ∧ ∃ u v, r.own[2]? = some [arrEv t.1 0 0 512 u] ∧ r.own[3]? = some [waitEv t.1 0 u v] := by
    have hd := h.is; unfold Is at hd
    cases hd
    exact ⟨⟨_, List.mem_append_left _ (List.mem_append_right _ (.head _)), _, .head _, .head _⟩, _, _, rfl, rfl⟩
  obtain ⟨a1, -⟩ := at_ hs1
  obtain ⟨a2, u', v', o2, o3⟩ := at_ hs2
  obtain ⟨b, hb⟩ := W.there hs2 hev (.inl hi2) (j := 3) (j1 := 0) (y1 := waitEv t.1 0 u' v') (by rw [o3]; rfl)
  -- the lane that sets up, in its second round
  have hle := W.lead_lt t.1 0
  let u : Thread k := (t.1, ⟨(world runs t.1).lead 0, by have := W.set.nthreads; omega⟩)
  have hwu : wp u = 0 := by change (world runs t.1).lead 0 / 32 = 0; omega
  have hlu : ln u = (world runs t.1).lead 0 := by change (world runs t.1).lead 0 % 32 = _; omega
  obtain ⟨ia, ja, ra, ua, a, hra, hA, hpa, ha, -, hpath⟩ := W.V.gate U (t := t) rfl hs2.rec_ o2 hb.ev (t' := u) rfl (by have := u.2.isLt; have := W.set.nthreads; omega)
  obtain ⟨i0, r0, hl0, hr0, hA0, -⟩ := cnt_last (p := fun r => decide (AtBar t.1 0 r)) (rs := runs u) (i := ia) (by
    have := cnt_lt (p := fun r => decide (AtBar t.1 0 r)) hs1.rec_ (by simpa using a1) hlt
    unfold pass at hpa; omega)
  have hA0 : AtBar u.1 0 r0 := by simpa using hA0
  have seen0 {i : Nat} {r : Rec} {e : E} {j : Nat} {y : Ev Loc} (hr : (runs u)[i]? = some r) (h : AtBar u.1 0 r) (hev : H.ev e = .own u (u, i) j y) (hy : Real r y) : ∃ x, Seen k q runs P ts F' u i x r ∧ (x.place = (0, 20, 1) ∨ x.place = (0, 22, 1)) := by
    rcases W.planned hev hr hy with hq | ⟨x, hs⟩
    · exact (hq.no_bar h).elim
    · refine ⟨x, hs, ?_⟩
      obtain ⟨s, n', w', hx⟩ := hs.is.at_bar h
      have := (seldom (k := k) (q := q) (c := u.1) (W := world runs u.1) (l := ln u) (W.wp_lt u)).all _ (W.ent hs.came)
      unfold Seldom at this; rw [hx] at this
      obtain ⟨h1, h2 | h2, h3⟩ := this.1 rfl <;> simp only [Entry.place, h1, h2, h3, true_or, or_true]
  obtain ⟨xa, sa, pa⟩ := seen0 hra hA ha (.inl ⟨⟨[.bar t.1 0], _⟩, rfl, _, .head _, by simp⟩)
  obtain ⟨st, hst, ac, hac, hl⟩ := id hA0
  obtain ⟨k0, hk0⟩ := List.mem_iff_getElem?.1 hst
  obtain ⟨j0, hj0⟩ := List.mem_iff_getElem?.1 hac
  obtain ⟨e0, he0⟩ := W.V.back ha (i' := i0) (k'' := k0) (j := j0) (.inl hl0) (z := .acc ac) (by simp [ownAt, hr0, hk0, hj0])
  obtain ⟨x0, s0, p0⟩ := seen0 hr0 hA0 he0 (.inl ⟨ac, rfl, _, hl, by simp⟩)
  have hla := W.lt_of s0.came sa.came hl0
  have hpa : xa.place = (0, 22, 1) := by
    simp only [Entry.place, Prod.mk.injEq] at p0 pa ⊢
    unfold Entry.lt at hla; omega
  have hz0 := ini_mem (k := k) (q := q) (c := u.1) (W := wld runs u) hwu hlu _ ho
  have hof := ini_off _ ho
  obtain ⟨iz, mz, rz, hlz, hsz⟩ := W.done_ sa.came hz0 (by
    simp only [Entry.place, Prod.mk.injEq] at hpa
    unfold Entry.lt; simp only at hof ⊢; omega)
  obtain ⟨n, hn, hv⟩ : ∃ n : MbCount, n.1 = cn ∧ (rz.own[0]?).bind (·[0]?) = some (.acc ⟨mb u.1 o, .fresh n⟩) := by
    have hd := hsz.is; unfold Is at hd; cases hd with | init n hn => exact ⟨n, hn, rfl⟩
  obtain ⟨z, hz⟩ := W.there hsz ha (.inl hlz) hv
  exact ⟨z, u, _, iz, n, rfl, rfl, hn, hz, _, i2, 3, _, b, hi2, hb, by simp [tcgen05, hb.ev, waitEv], rfl, (W.V.path hz.ev ha (.inl hlz) (by simp [tcgen05, hz.ev]) (by simp [tcgen05, ha, arrEv])).trans hpath⟩

/-- A barrier is set up once. -/
theorem init_one {o n n' c : Nat} (hc : t.1.val = c) (hc' : u.1.val = c) (ha : x.act = .init o n) (ha' : x'.act = .init o n') (h : Do k q runs P ts F' H t x i 0 y e) (h' : Do k q runs P ts F' H u x' i' 0 y' e') : e = e' := by
  obtain ⟨⟨r, hs⟩, hev⟩ := h
  obtain ⟨⟨r', hs'⟩, hev'⟩ := h'
  have f := W.ent_far hs.came; have f' := W.ent_far hs'.came
  unfold Far at f f'; rw [ha] at f; rw [ha'] at f'
  obtain ⟨h1, h2, h3⟩ := f; obtain ⟨h1', h2', h3'⟩ := f'
  have hv : t.1 = u.1 := Fin.ext (hc.trans hc'.symm)
  obtain rfl : t = u := Prod.ext hv (Fin.ext (by
    have a : t.2.val / 32 = 0 := h1; have b : u.2.val / 32 = 0 := h1'
    have c' : t.2.val % 32 = _ := h2; have d' : u.2.val % 32 = _ := h2'
    have hw : wld runs t = wld runs u := by unfold wld; rw [hv]
    rw [h1, hw] at c'; rw [h1'] at d'; omega))
  have hp := (ini_one _ h3 _ h3').1 rfl
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := W.one hs.came hs'.came (by simp only [Entry.place, Prod.mk.injEq]; exact hp.2.1)
  have : r = r' := Option.some.inj (hs.rec_.symm.trans hs'.rec_)
  subst this
  have hd := hs.is; unfold Is at hd; rw [ha] at hd
  cases hd with | init n hn =>
  obtain ⟨_, r1, h5, h6, j1, h7⟩ := W.V.of_own hev
  cases h5; rw [hs.rec_] at h6; cases h6
  rcases j1 with _ | j1 <;> simp at h7
  subst h7
  exact (W.V.once hev hev' hs.rec_ rfl).1

omit W in
theorem bar_inj {z z' : Nat} (h : z < 8) (h' : z' < 8) (e : bar_ z = bar_ z') : z = z' := by
  unfold bar_ at e; have := congrArg Fin.val e; simp [Fin.ofNat] at this; omega

theorem at_word (hO : wd.Ok) (hi : ¬H.IsInit e) (ha : H.IsMemOp e) {l : Loc} (hlw : l ∈ wd.fp c) (hl : H.In e l) : AtWord k q runs P ts F' H c wd e := by
  have hoff {wd : Wd} (hb : wd.isBar = false) (hO : wd.Ok) : wd.off % 8 = 0 ∧ (wd.off < 240 ∨ wd.off = 2336 ∨ wd.off = 2344) := by
    obtain ⟨pl, h⟩ := wd.ini hb hO; have := ini_off _ h; exact ⟨this.1, this.2.1⟩
  -- the block, and the byte
  have hlo : (∃ z, wd = .bar z ∧ l = .bar c (bar_ z)) ∨ wd.isBar = false ∧ ∃ p, l = sm c p ∧ wd.off ≤ p ∧ p < wd.off + 8 := by
    cases wd
    case bar z => exact .inl ⟨z, rfl, List.mem_singleton.1 hlw⟩
    all_goals exact .inr ⟨rfl, mem_by.1 hlw⟩
  cases hev : H.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t rr j y =>
    obtain ⟨b, rfl⟩ : ∃ b, y = .acc b := by
      cases y <;> simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at ha ⊢
    have hl' : l ∈ b.fp := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl
    rcases W.evo hev with ⟨x, i, rfl, D, hA⟩ | ⟨-, -, h⟩ | h | h
    · have hc : t.1.val = c := by
        obtain ⟨⟨r, hs⟩, -⟩ := D
        obtain ⟨_, r1, h5, h6, j1, h7⟩ := W.V.of_own hev
        cases h5
        obtain ⟨st, h8, h9⟩ := Option.bind_eq_some_iff.1 h7
        have := (W.V.home_rec h6).1 st (List.mem_of_getElem? h8) b (List.mem_of_getElem? h9) l hl'
        rcases hlo with ⟨z, -, rfl⟩ | ⟨-, p, rfl, -⟩
        · exact (this.2 _ _ rfl).symm
        · exact (this.1 _ _ _ _ (sm_eq _ _)).symm
      have hE := W.ent_waits D.seen.choose_spec.came
      have hG := W.ent_arrives D.seen.choose_spec.came
      have hF := W.ent_far D.seen.choose_spec.came
      have sm_in {o n : Nat} (h : l ∈ by_ t.1 o n) : wd.isBar = false ∧ ∃ p, l = sm c p ∧ (wd.off ≤ p ∧ p < wd.off + 8) ∧ o ≤ p ∧ p < o + n := by
        obtain ⟨p, rfl, h1, h2⟩ := mem_by.1 h
        rcases hlo with ⟨z, -, h3⟩ | ⟨hb, p', h3, h4, h5⟩
        · rw [sm_eq] at h3; cases h3
        · rw [sm_eq, sm_eq] at h3; cases h3; exact ⟨hb, p, by rw [hc], ⟨h4, h5⟩, h1, h2⟩
      generalize hx : x.act = a at hA
      cases hA with
      | meetA | meetW | wg | room | relinq | free => rcases hlo with ⟨z, -, rfl⟩ | ⟨-, p, rfl, -⟩ <;> simp [sm_eq] at hl'
      | grant | freeCells => obtain ⟨_, _, h⟩ := mem_cells hl'; rcases hlo with ⟨z, -, h'⟩ | ⟨-, p, h', -⟩ <;> rw [h'] at h <;> (try rw [sm_eq] at h) <;> cases h
      | @barA s b' n ws u =>
        have hl2 := List.mem_singleton.1 hl'
        rcases hlo with ⟨z, rfl, rfl⟩ | ⟨-, p, rfl, -⟩
        · cases hl2
          have hz : z < 8 := hO
          obtain ⟨wd', m, p, h1, h2⟩ := hG.all (by rw [hx]; simp only [comes, Bool.and_eq_true, bne_iff_ne]; exact bar_ne hz)
          have h3 := (h1.ok (W.wp_lt t) (lane_lt _) fun w => W.lead_lt _ w)
          obtain ⟨z', rfl, h4, rfl⟩ := (hx ▸ h2 : wd'.Does p _).bar
          obtain rfl := bar_inj hz h3.1 h4
          exact .hit hc ⟨h1, h2, ⟨_, D, .inl rfl⟩, ⟨.thread, .cta, none, u, by rw [Exec.acc?, hev]; rfl, trivial⟩, by simp [Exec.fp, hev, Ev.fp, Wd.fp, hc], .inl (by simp [scope?, acc?, hev, Op.scope?]), proxy_own hev (by simp)⟩
        · rw [sm_eq] at hl2; cases hl2
      | @barW s b' n u v =>
        have hl2 := List.mem_singleton.1 hl'
        rcases hlo with ⟨z, rfl, rfl⟩ | ⟨-, p, rfl, -⟩
        · cases hl2
          have hz : z < 8 := hO
          unfold WaitsAll at hE; rw [hx] at hE
          rcases hE with h | h | ⟨wd', m, hb, h1⟩
          · exact ((bar_ne hz).1 h).elim
          · exact ((bar_ne hz).2 h).elim
          · cases wd' <;> first | (cases hb; done) | skip
            obtain ⟨s', h2⟩ := h1.act_bar
            rw [hx] at h2; injection h2 with h2 h3
            obtain rfl := bar_inj hz (h1.ok (W.wp_lt t)) h3
            exact .wait hc h1 (show Do k q runs P ts F' H t x i 3 (.acc ⟨[.bar t.1 (bar_ z)], _⟩) e from D) (by intro h; cases h) rfl
        · rw [sm_eq] at hl2; cases hl2
      | handleW | handle => obtain ⟨hb, p, -, h1, h2⟩ := sm_in hl'; have := hoff hb hO; simp only [handleAt] at h2; omega
      | told ho => obtain ⟨hb, p, -, h1, h2⟩ := sm_in hl'; have := hoff hb hO; rcases ho with rfl | rfl <;> simp only [answerAt] at h2 <;> omega
      | ld | st => obtain ⟨hb, p, -, h1, h2⟩ := sm_in hl'; have := hoff hb hO; unfold Far at hF; rw [hx] at hF; simp only at hF; omega
      | stv => obtain ⟨hb, p, -, h1, h2⟩ := sm_in hl'; have := hoff hb hO; unfold Far at hF; rw [hx] at hF; simp only at hF; omega
      | stl hg =>
        obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 hl'
        obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte (hg.2 j' _ hj')
        rcases hlo with ⟨z, -, h'⟩ | ⟨-, p, h', -⟩ <;> rw [h'] at h <;> (try rw [sm_eq] at h) <;> cases h
      | @init o n =>
        obtain ⟨hb, p, -, h1, h2⟩ := sm_in hl'
        have := hoff hb hO
        unfold Far at hF; rw [hx] at hF; simp only at hF
        have h3 := ini_off _ hF.2.2
        simp only at h3
        obtain rfl : o = wd.off := by omega
        exact .init hb hc hx D
      | @test o b' v =>
        obtain ⟨hb, p, -, h1, h2⟩ := sm_in hl'
        unfold WaitsAll at hE; rw [hx] at hE
        obtain ⟨wd', m, hb', h3⟩ := hE
        have h4 := h3.act hb'; rw [hx] at h4; injection h4 with h4 h5
        obtain rfl := Wd.apart hb hb' hO (h3.ok (W.wp_lt t)) h1 (h4 ▸ h2)
        subst h4
        exact .test hb hc h3 D
      | @wait o b' v =>
        obtain ⟨hb, p, -, h1, h2⟩ := sm_in hl'
        unfold WaitsAll at hE; rw [hx] at hE
        obtain ⟨wd', m, hb', h3⟩ := hE
        have h4 := h3.act hb'; rw [hx] at h4; injection h4 with h4 h5
        obtain rfl := Wd.apart hb hb' hO (h3.ok (W.wp_lt t)) h1 (h4 ▸ h2)
        subst h4
        have e1 : wd.stW = 1 := by unfold Wd.stW; rw [hb]; rfl
        have e2 : wd.fp t.1 = mb t.1 wd.off := by cases wd <;> first | rfl | cases hb
        exact .wait (cd := .parity b') (v := v) hc h3 (by rw [e1, e2]; exact D) (fun _ => by rw [h5]) rfl
      | @arrive o tx v =>
        obtain ⟨hb, p, -, h1, h2⟩ := sm_in hl'
        obtain ⟨wd', m, p', h3, h4⟩ := hG.all (by rw [hx]; rfl)
        have h5 := (h3.ok (W.wp_lt t) (lane_lt _) fun w => W.lead_lt _ w)
        obtain ⟨hb', h6, h7⟩ := (hx ▸ h4 : wd'.Does p' _).arrive h5.2
        obtain rfl := Wd.apart hb hb' hO h5.1 h1 (h6 ▸ h2)
        subst h6
        have e1 : wd.stA = 0 := by unfold Wd.stA; rw [hb]; rfl
        have e2 : wd.fp t.1 = mb t.1 wd.off := by cases wd <;> first | rfl | cases hb
        exact .hit hc ⟨h3, h4, ⟨_, by rw [e1]; exact D, .inl rfl⟩, ⟨.thread, .cta, some .ret, v, by rw [h7, Exec.acc?, hev]; rfl, trivial⟩, by rw [e2]; simp [Exec.fp, hev, Ev.fp], .inl (by simp [scope?, acc?, hev, Op.scope?]), proxy_own hev (by simp)⟩
    · obtain ⟨v, -, j', -, h⟩ := h l hl'
      rcases hlo with ⟨z, -, h'⟩ | ⟨-, p, h', -⟩ <;> rw [h'] at h <;> simp [sm_eq] at h
    · rw [h] at hl'; cases hl'
    · obtain ⟨_, _, _, h⟩ := h l hl'
      rcases hlo with ⟨z, -, h'⟩ | ⟨-, p, h', -⟩ <;> rw [h'] at h <;> simp [sm_eq] at h
  | unit i0 b' =>
    have hl' : l ∈ b'.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    have heap {g : Fp} (h : l ∈ g) (hg : ∀ l ∈ g, ∃ a, k.allocLoc 1 a = some l) : False := by
      obtain ⟨a, ha⟩ := hg l h
      obtain ⟨_, _, _, _, _, h⟩ := allocLoc_byte ha
      rcases hlo with ⟨z, -, h'⟩ | ⟨-, p, h', -⟩ <;> rw [h'] at h <;> (try rw [sm_eq] at h) <;> cases h
    have ncell {a b c' : Nat} (h : l = .cell a b c') : False := by rcases hlo with ⟨z, -, h'⟩ | ⟨-, p, h', -⟩ <;> rw [h'] at h <;> (try rw [sm_eq] at h) <;> cases h
    rcases W.evu hev with ⟨t, x, i, j, op, b, hK⟩ | ⟨h, -⟩
    swap; · obtain ⟨_, _, _, h⟩ := h l hl'; exact (ncell h).elim
    have hlb : l ∈ b.fp := hK.fp ▸ hl'
    have hc : t.1.val = c := by
      obtain ⟨t', i', n, j', r, y, b0, h0, hr, hy, hb, hfp, -⟩ := W.V.of_unit hev
      have h0' := hK.issue.ev
      rw [h0] at h0'
      simp only [Event.own.injEq, Prod.mk.injEq] at h0'
      obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := h0'
      obtain ⟨st, h8, h9⟩ := Option.bind_eq_some_iff.1 hb
      have := (W.V.home_rec hr).2 st (List.mem_of_getElem? h8) b0 (List.mem_of_getElem? h9) l (hfp ▸ hl')
      rcases hlo with ⟨z, -, rfl⟩ | ⟨-, p, rfl, -⟩
      · exact (this.2 _ _ rfl).symm
      · exact (this.1 _ _ _ _ (sm_eq _ _)).symm
    have sm_in {o n : Nat} (h : l ∈ by_ t.1 o n) : wd.isBar = false ∧ ∃ p, l = sm c p ∧ (wd.off ≤ p ∧ p < wd.off + 8) ∧ o ≤ p ∧ p < o + n := by
      obtain ⟨p, rfl, h1, h2⟩ := mem_by.1 h
      rcases hlo with ⟨z, -, h3⟩ | ⟨hb, p', h3, h4, h5⟩
      · rw [sm_eq] at h3; cases h3
      · rw [sm_eq, sm_eq] at h3; cases h3; exact ⟨hb, p, by rw [hc], ⟨h4, h5⟩, h1, h2⟩
    have hG := W.ent_arrives hK.issue.seen.choose_spec.came
    have hF := W.ent_far hK.issue.seen.choose_spec.came
    -- a signal
    have sig {o : Nat} {up : Upd} {v : Val} (hbb : b = .signal (mb t.1 o) up v) (hso : up.obj = true) (hd : comes x.act = true) (hup : ∀ (wd' : Wd) p, wd'.Does p x.act → p < wd'.mode.slots → wd'.isBar = false ∧ o = wd'.off ∧ wd'.mode.upd p = up) : AtWord k q runs P ts F' H c wd e := by
      subst hbb
      obtain ⟨hb, p, -, h1, h2⟩ := sm_in hlb
      obtain ⟨wd', m, p', h3, h4⟩ := hG.all hd
      have h5 := (h3.ok (W.wp_lt t) (lane_lt _) fun w => W.lead_lt _ w)
      obtain ⟨hb', h6, h7⟩ := hup wd' p' h4 h5.2
      obtain rfl := Wd.apart hb hb' hO h5.1 h1 (h6 ▸ h2)
      subst h6
      have e1 : wd.stA = 0 := by unfold Wd.stA; rw [hb]; rfl
      have e2 : wd.fp t.1 = mb t.1 wd.off := by cases wd <;> first | rfl | cases hb
      have hr := hK.rmw _ _ _ _ rfl
      exact .hit hc ⟨h3, h4, ⟨_, by rw [e1]; exact hK.issue, .inr ⟨hb, by simp [issueOf, hev], _, rfl⟩⟩, ⟨.unit, .cluster, none, v, by rw [h7, Exec.acc?, hev]; simp [hr], trivial⟩, by rw [e2]; simp only [Exec.fp, hev]; exact hK.fp, .inr (by simp [scope?, acc?, hev, hr, Op.scope?]), by obtain ⟨fp', op'⟩ := b'; simp only at hr; subst hr; simp [Exec.proxy, hev, Op.operand?, Op.obj, hso]⟩
    have hA := hK.acc
    generalize hx : x.act = a at hA hG hF sig
    cases hA with
    | loadR hm => exact (heap hlb fun l hl => by obtain ⟨_, _, _, -, -, -, -, h⟩ := hm.source l hl; exact ⟨_, h⟩).elim
    | storeR hm =>
      obtain ⟨hb, p, -, h1, h2⟩ := sm_in (hm.source l hlb); have := hoff hb hO; unfold Far at hF; rw [hx] at hF; simp only at hF; omega
    | tcld => exact (ncell (List.mem_singleton.1 hlb)).elim
    | loadW hm =>
      have hb' : l ∈ by_ t.1 _ 16384 := (hm.whole l).1 (.inl hlb)
      obtain ⟨hb, p, -, h1, h2⟩ := sm_in hb'; have := hoff hb hO; unfold Far at hF; rw [hx] at hF; simp only at hF; omega
    | loadZ hm =>
      have hb' : l ∈ by_ t.1 _ 16384 := (hm.whole l).1 (.inr hlb)
      obtain ⟨hb, p, -, h1, h2⟩ := sm_in hb'; have := hoff hb hO; unfold Far at hF; rw [hx] at hF; simp only at hF; omega
    | loadS => exact sig rfl rfl rfl fun wd' p h hp => h.load hp
    | storeW hm =>
      exact (heap hlb fun l hl => by obtain ⟨r, e, y, -, -, -, -, -, -, h⟩ := (hm.place l).1 hl; exact ⟨_, h⟩).elim
    | commit => exact sig rfl rfl rfl fun wd' p h hp => h.commit hp
    | askW => obtain ⟨hb, p, -, h1, h2⟩ := sm_in hlb; have := hoff hb hO; simp only [answerAt] at h2; omega
    | askS => exact sig rfl rfl rfl fun wd' p h hp => by obtain ⟨rfl, rfl⟩ := h.ask hp; exact ⟨rfl, rfl, rfl⟩
    | tcst => exact (ncell (List.mem_singleton.1 hlb)).elim
    | scores hU ha =>
      have rows {o i : Nat} (ho : 3072 ≤ o) (h : l ∈ rowsOf t.1 o i) : False := by
        unfold rowsOf at h; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        obtain ⟨r, -, e, -, y, -, h⟩ := h
        rcases hlo with ⟨z, -, h3⟩ | ⟨hb, p', h3, h4, h5⟩ <;> rw [h3, sm_eq] at h
        · cases h
        · rw [sm_eq] at h; cases h; have := hoff hb hO; unfold spot2 at h4 h5; omega
      rcases hU.cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨-, _, rfl⟩ | ⟨_, rfl⟩
      · exact (rows (by unfold qAt; omega) hlb).elim
      · exact (rows (by unfold kAt; omega) hlb).elim
      all_goals obtain ⟨_, _, -, -, h⟩ := mem_plate hlb; exact (ncell h).elim
    | sums hU ha =>
      have cols {o i : Nat} (ho : 3072 ≤ o) (h : l ∈ colsOf t.1 o i) : False := by
        unfold colsOf at h; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        obtain ⟨r, -, e, -, y, -, h⟩ := h
        rcases hlo with ⟨z, -, h3⟩ | ⟨hb, p', h3, h4, h5⟩ <;> rw [h3, sm_eq] at h
        · cases h
        · rw [sm_eq] at h; cases h; have := hoff hb hO; unfold spot2 at h4 h5; omega
      rcases hU.cases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨-, _, rfl⟩ | ⟨_, rfl⟩
      · unfold probOf at hlb; simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hlb
        obtain ⟨r, -, e, -, h⟩ := hlb; exact (ncell h.symm).elim
      · exact (cols (by unfold kAt; omega) hlb).elim
      all_goals obtain ⟨_, _, -, -, h⟩ := mem_plate hlb; exact (ncell h).elim

/-! ## The ring -/

end Play

/-- The arrivals and waits of block `c` at its barriers. -/
def bars (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c : Nat) : Plan Wd E where
  dom _ := True
  mode := Wd.mode
  arr wd n p a := wd.Ok ∧ ∃ t x i e0, t.1.val = c ∧ Hits k q runs P ts F' H wd n p t x i e0 a
  wait wd m a := wd.Ok ∧ ∃ t x i y, t.1.val = c ∧ Waits_ k q t.1 (wld runs t) (wp t) (ln t) wd m x.toEntry ∧ Do k q runs P ts F' H t x i wd.stW y a

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' m n p p' c : Nat} {x x' : Item} {r r' : Rec} {e e' i0 e0 e0' a a' b : E} {y y' : Ev Loc} {wd : Wd}
include W

/-- A wait of the table, as an event: the acquiring read, and for a `bar.sync` its own arrival before it. -/
theorem wait_ev (hx : Waits_ k q t.1 (wld runs t) (wp t) (ln t) wd m x.toEntry) (D : Do k q runs P ts F' H t x i wd.stW y e) : ∃ cd v, y = .acc ⟨wd.fp t.1, .read (.strong .acquire .cta) (.wait cd) v⟩ ∧ (wd.isBar = false → cd = .parity (odd m)) ∧
    (wd.isBar = true → ∃ (u : Val) (a : E), cd = .past u.phase ∧ Do k q runs P ts F' H t x i 2 (.acc ⟨wd.fp t.1, .rmw (.strong (.relaxed, .release) .cta) (.bar (64, none) 0 64 1) none u⟩) a) := by
  obtain ⟨⟨r, hs⟩, hev⟩ := id D
  obtain ⟨_, r1, h5, h6, j1, h7⟩ := W.V.of_own hev
  cases h5; rw [hs.rec_] at h6; cases h6
  have hd := hs.is
  unfold Is at hd
  cases hb : wd.isBar
  · have h1 := hx.act hb
    have e1 : wd.stW = 1 := by unfold Wd.stW; rw [hb]; rfl
    have e2 : wd.fp t.1 = mb t.1 wd.off := by cases wd <;> first | rfl | cases hb
    rw [h1] at hd; rw [e1] at h7
    cases hd
    rcases j1 with _ | j1 <;> simp at h7
    exact ⟨_, _, by rw [e2, ← h7], fun _ => rfl, nofun⟩
  · obtain ⟨z, rfl⟩ : ∃ z, wd = .bar z := by cases wd <;> first | exact ⟨_, rfl⟩ | cases hb
    obtain ⟨s, h1⟩ := hx.act_bar
    rw [h1] at hd
    cases hd with
    | @bar _ _ _ _ told u v =>
      have h7 : (([[.acc ⟨[.bar t.1 (bar_ z)], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩]] : List (List (Ev Loc)))[0]?).bind (·[j1]?) = some y := h7
      rcases j1 with _ | j1 <;> simp at h7
      obtain ⟨a, ha⟩ := W.V.back hev (i' := i) (k'' := 2) (j := 0) (.inr ⟨rfl, show 2 < 3 by omega⟩) (z := .acc ⟨[.bar t.1 (bar_ z)], .rmw (.strong (.relaxed, .release) .cta) (.bar (64, none) 0 64 1) none u⟩) (by simp only [ownAt, hs.rec_]; rfl)
      exact ⟨_, _, h7.symm, nofun, fun _ => ⟨u, a, rfl, D.seen, ha⟩⟩

theorem wait_acq (hx : Waits_ k q t.1 (wld runs t) (wp t) (ln t) wd m x.toEntry) (D : Do k q runs P ts F' H t x i wd.stW y e) (D' : Do k q runs P ts F' H t x' i' j' y' e') (hlt : i < i') : H.Before e e' ∧ H.po e e' := by
  obtain ⟨cd, v, rfl, -⟩ := W.wait_ev hx D
  exact ⟨W.V.before_po D.ev D'.ev (.inl hlt), W.V.po D.ev D'.ev (.inl hlt)⟩

omit W in
theorem _root_.Lachesis.FA4Causal.Hits.from_ (h : Hits k q runs P ts F' H wd n p t x i e0 a) : e0 = a ∨ H.Before e0 a := by
  obtain ⟨y, -, rfl | ⟨-, h, -⟩⟩ := h.src
  · exact .inl rfl
  · exact .inr (.single (.inl (.inr (.inl h))))

/-- A wait that is `Past` an arrival's place has been, if what was waited for before has been heard. -/
theorem past_sound {w l : Nat} {pl : Place} (h : Past k q c (world runs c) wd m w l pl) (hO : wd.Ok) : ∀ {t : Thread k} {x : Item} {i j : Nat} {y : Ev Loc} {e : E}, t.1.val = c → wp t = w → ln t = l → x.place = pl → Do k q runs P ts F' H t x i j y e → (bars k q runs P ts F' H c).Earlier H e → ∃ q', (bars k q runs P ts F' H c).wait wd m q' ∧ H.Before q' e := by
  induction h with
  | here h hlt =>
    intro t x i j y e hc hw hl hp D _
    subst hc hw hl
    obtain ⟨x', i', y', e', rfl, hi, D', -⟩ := W.waited D h (by rw [Entry.lt_place, hp]; exact hlt)
    exact ⟨e', ⟨hO, t, x', i', y', rfl, h, D'⟩, (W.wait_acq h D' D hi).1⟩
  | @hop w l pl en wd2 m2 n2 p2 h hlt hn hps hb ih =>
    intro t x i j y e hc hw hl hp D E1
    subst hc hw hl
    obtain ⟨x', i', y', e', rfl, hi, D', -⟩ := W.waited D h (by rw [Entry.lt_place, hp]; exact hlt)
    have hbe := (W.wait_acq h D' D hi).1
    obtain ⟨a, ⟨-, t2, x2, i2, e2, hc2, hh⟩, hab, -⟩ := E1 wd2 m2 e' ⟨h.ok (W.wp_lt t), t, x', i', y', rfl, h, D'⟩ hbe n2 hn p2 hps
    obtain ⟨y2, D2, -⟩ := hh.src
    have hs := hh.seat
    rw [show wld runs t2 = world runs t.1 by unfold wld; rw [hc2], hc2] at hs
    have hb2 : H.Before e2 e := by
      rcases hh.from_ with rfl | h3
      · exact hab.trans hbe
      · exact (h3.trans hab).trans hbe
    obtain ⟨q', hq, hqb⟩ := ih _ _ _ (W.wp_lt t2) (lane_lt t2) hs hc2 rfl rfl rfl D2 fun w m q1 hq1 hb1 => E1 w m q1 hq1 (hb1.trans hb2)
    exact ⟨q', hq, hqb.trans hb2⟩

omit W in
theorem fp_mem (wd : Wd) (c : Nat) : ∃ l, l ∈ wd.fp c := by
  cases wd
  case bar z => exact ⟨_, .head _⟩
  all_goals exact ⟨_, mem_mb.2 ⟨le_rfl, by omega⟩⟩

omit W in
theorem hit_obj (h : Hits k q runs P ts F' H wd n p t x i e0 a) : H.obj a ∧ H.Reads a ∧ H.Writes a ∧ ¬H.IsInit a := by
  have := h.upd.modifies (Mode.upd_obj ..)
  exact ⟨this.obj, this.reads, this.writes, this.ni⟩
theorem wait_facts (hx : Waits_ k q t.1 (wld runs t) (wp t) (ln t) wd m x.toEntry) (D : Do k q runs P ts F' H t x i wd.stW y e) : H.fp e = wd.fp t.1 ∧ H.Reads e ∧ ¬H.Writes e := by
  obtain ⟨cd, v, rfl, -⟩ := W.wait_ev hx D
  simp [Exec.fp, D.ev, Ev.fp, Exec.Reads, Exec.Writes, Exec.acc?, Op.reads, Op.writes]

theorem tc_free {a : Access Loc Empty .thread} (h : H.ev e = .own t (t, i) j (.acc a)) (hn : (match a.op with | .rmw _ (.alloc ..) _ _ | .rmw _ (.dealloc ..) _ _ | .rmw _ (.relinquish _) _ _ => false | _ => true) = true) : H.tcgen05 e = false := by
  obtain ⟨fp, op⟩ := a
  unfold tcgen05; rw [h]
  cases op <;> first | rfl | (rename_i u _ _; cases u <;> first | rfl | cases hn)

/-- **What a thread has waited for reaches what it arrives by**, a commit by the after-fence behind the wait. -/
theorem to_src (h : Hits k q runs P ts F' H wd n p t x i e0 a) (D : Do k q runs P ts F' H t x' i' j y e) (htc : H.tcgen05 e = false) (hlt : x'.place.lt x.place) (hW : (∃ wd' m, Waits_ k q t.1 (wld runs t) (wp t) (ln t) wd' m x'.toEntry) ∨ x'.t = 0) : H.BasePath e e0 := by
  obtain ⟨y0, D0, hD0⟩ := h.src
  have hi : i' < i := (W.idx D D0).2 (Entry.lt_place.2 hlt)
  have ord (h1 : H.tcgen05 e0 = false) : H.BasePath e e0 := W.V.path D.ev D0.ev (.inl hi) htc h1
  rcases hD0 with rfl | ⟨hb, h1, op, rfl⟩
  · exact ord h.upd.plain
  obtain ⟨⟨r, hs⟩, hev⟩ := id D0
  by_cases ho : op.tcgen05 = false
  · exact ord (by simp [tcgen05, hev, ho])
  -- a commit
  have hc : ∃ o, x.act = .commit o := by
    have hd := hs.is; unfold Is at hd
    obtain ⟨_, r1, h5, h6, j1, h7⟩ := W.V.of_own hev
    cases h5; rw [hs.rec_] at h6; cases h6
    have hdo := h.does
    have e1 : wd.stA = 0 := by unfold Wd.stA; rw [hb]; rfl
    rw [e1] at h7
    cases hx : x.act <;> rw [hx] at hd hdo <;> cases hd <;> first
      | exact ⟨_, rfl⟩
      | (exfalso; rcases j1 with _ | _ | j1 <;> simp [met] at h7; done)
      | (exfalso; rcases j1 with _ | j1 <;> simp at h7; subst h7; exact ho rfl)
      | (exfalso; cases wd <;> does hdo; done)
      | skip
  obtain ⟨o, hx⟩ := hc
  have hop : op = .commit := by
    have hd := hs.is; unfold Is at hd; rw [hx] at hd
    obtain ⟨_, r1, h5, h6, j1, h7⟩ := W.V.of_own hev
    cases h5; rw [hs.rec_] at h6; cases h6
    have e1 : wd.stA = 0 := by unfold Wd.stA; rw [hb]; rfl
    rw [e1] at h7
    cases hd; rcases j1 with _ | j1 <;> simp at h7; exact h7.symm
  subst hop
  obtain ⟨hw, t0, ht0, p1, p2, p3⟩ := h.seat.commit_at (hx ▸ h.does)
  have hfe : ∃ f ∈ prog k q t.1 (wld runs t) (wp t) (ln t), f.act = .fence .tcAfter ∧ x'.place.lt f.place ∧ f.place.lt x.place := by
    have hx' : x'.toEntry ∈ prog k q t.1 (wld runs t) (wp t) (ln t) := W.ent D.seen.choose_spec.came
    simp only [Entry.place] at p1 p2 p3
    have first : x'.t < t0 + 1 → _ := fun h1 => (⟨_, hw ▸ first_fence ht0, rfl, by simp only [Place.lt, Entry.place]; omega, by simp only [Place.lt, Entry.place]; omega⟩ : ∃ f ∈ prog k q t.1 (wld runs t) (wp t) (ln t), f.act = .fence .tcAfter ∧ x'.place.lt f.place ∧ f.place.lt x.place)
    rcases hW with ⟨wd', m, hW⟩ | h0
    · rcases (hw ▸ hW : Waits_ k q t.1 (wld runs t) 12 (ln t) wd' m x'.toEntry).fenced with rfl | hf
      · refine first ?_
        generalize hen : x'.toEntry = en at hW
        cases hW with
        | @an t1 ht1 =>
          rw [show x'.place = (t1 + 1, World.n k q t.1 (wld runs t) t1, 48) by rw [hen]; simp only [Entry.place, hw]; rfl] at hlt
          simp only [Place.lt, Entry.place] at hlt
          simp only
          by_contra hge
          obtain rfl : t1 = t0 := by omega
          omega
      · refine ⟨⟨x'.t, x'.j, x'.s + 1, .fence .tcAfter⟩, hw ▸ hf, rfl, .inr ⟨rfl, .inr ⟨rfl, Nat.lt_succ_self _⟩⟩, ?_⟩
        rcases Classical.em (x.place = (x'.t, x'.j, x'.s + 1)) with h2 | h2
        · have := place_one (W.wp_lt t) (W.ent hs.came) (hw ▸ hf) h2
          rw [this] at hx; cases hx
        · simp only [Place.lt, Entry.place, Prod.mk.injEq] at hlt h2 ⊢; omega
    · exact first (by omega)
  obtain ⟨f, hf, hfa, h2, h3⟩ := hfe
  obtain ⟨jf, mf, rf, hjf, hsf⟩ := W.done_ hs.came hf (Entry.lt_place.2 h3)
  obtain ⟨ef, hef⟩ := W.there hsf hev (.inl hjf) (j := 0) (j1 := 0) (y1 := .fence .tcAfter) (by have hd := hsf.is; unfold Is at hd; rw [hfa] at hd; cases hd; rfl)
  exact path_after hef.ev (W.V.po D.ev hef.ev (.inl ((W.idx D hef).2 (Entry.lt_place.2 h2)))) (W.V.po hef.ev hev (.inl hjf)) (by simp [tcgen05, hev, AsyncOp.tcgen05]) (not_allocator htc)

/-- **What an event at a barrier is**, but its setting up: an update of it or a reading, in a thread past the first lines, that all of these reach. -/
structure Live (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c : Nat) (wd : Wd) (e : E) : Prop where
  fp : H.fp e = wd.fp c
  obj : H.obj e
  reads : H.Reads e
  arr : H.Writes e → (bars k q runs P ts F' H c).Arr wd e
  src : ∃ t x i j y e0, t.1.val = c ∧ Do k q runs P ts F' H t x i j y e0 ∧ Place.lt (0, 22, 1) x.place ∧ (e0 = e ∧ H.proxy e = .generic ∨ H.issueOf e = some e0) ∧ ∀ (x' : Item) (i' j' : Nat) (y' : Ev Loc) (e' : E), Do k q runs P ts F' H t x' i' j' y' e' → H.tcgen05 e' = false → x'.t = 0 → x'.place.lt x.place → H.BasePath e' e0

theorem live (hO : wd.Ok) (hi : ¬H.IsInit e) (ha : H.IsMemOp e) (hl : ∃ l ∈ wd.fp c, H.In e l) :
    (∃ (t : Thread k) (x : Item) (i : Nat) (n : MbCount), wd.isBar = false ∧ t.1.val = c ∧ x.act = .init wd.off n.1 ∧ Do k q runs P ts F' H t x i 0 (.acc ⟨mb t.1 wd.off, .fresh n⟩) e) ∨ Live k q runs P ts F' H c wd e := by
  obtain ⟨l, h1, h2⟩ := hl
  have ord {t : Thread k} {x : Item} {i j : Nat} {y : Ev Loc} {e : E} (D : Do k q runs P ts F' H t x i j y e) (h : H.tcgen05 e = false) : ∀ (x' : Item) (i' j' : Nat) (y' : Ev Loc) (e' : E), Do k q runs P ts F' H t x' i' j' y' e' → H.tcgen05 e' = false → x'.t = 0 → x'.place.lt x.place → H.BasePath e' e :=
    fun x' i' j' y' e' D' h' _ hlt => W.V.path D'.ev D.ev (.inl ((W.idx D' D).2 (Entry.lt_place.2 hlt))) h' h
  cases W.at_word hO hi ha h1 h2 with
  | @init t x i n hw hc ha D => exact .inl ⟨t, x, i, n, hw, hc, ha, D⟩
  | @test t x i b' v m hw hc hx D =>
    refine .inr ⟨?_, by simp [Exec.obj, Exec.acc?, D.ev, Op.obj, Cond.obj], by simp [Exec.Reads, Exec.acc?, D.ev, Op.reads], fun h => by simp [Exec.Writes, Exec.acc?, D.ev, Op.writes] at h, t, x, i, _, _, e, hc, D, hx.late, .inl ⟨rfl, proxy_own D.ev (by simp)⟩, ord D (W.tc_free D.ev rfl)⟩
    rw [show H.fp e = mb t.1 wd.off by simp [Exec.fp, D.ev, Ev.fp], hc]; cases wd <;> first | rfl | cases hw
  | @wait t x i m cd v hc hx D hcd ho =>
    exact .inr ⟨by simp [Exec.fp, D.ev, Ev.fp, hc], by simp [Exec.obj, Exec.acc?, D.ev, Op.obj, ho], by simp [Exec.Reads, Exec.acc?, D.ev, Op.reads], fun h => by simp [Exec.Writes, Exec.acc?, D.ev, Op.writes] at h, t, x, i, _, _, e, hc, D, hx.late, .inl ⟨rfl, proxy_own D.ev (by simp)⟩, ord D (W.tc_free D.ev rfl)⟩
  | @hit t x i n p e0 hc h =>
    obtain ⟨y, D, hD⟩ := h.src
    refine .inr ⟨by rw [h.fp, hc], (hit_obj h).1, (hit_obj h).2.1, fun _ => ⟨n, p, hO, t, x, i, e0, hc, h⟩, t, x, i, _, y, e0, hc, D, h.seat.late, ?_, fun x' i' j' y' e' D' h' h0 hlt => W.to_src h D' h' hlt (.inr h0)⟩
    rcases hD with rfl | ⟨-, h1, -⟩
    · refine .inl ⟨rfl, ?_⟩
      obtain ⟨pf, sc, b', v', hac, -⟩ := h.upd
      have := D.ev
      cases y with
      | acc a1 => exact proxy_own this (by rintro fp v h; cases h; rw [Exec.acc?, this] at hac; cases hac)
      | _ => simp [Exec.acc?, this] at hac
    · exact .inr h1

/-- Who arrives or waits is live. -/
theorem active (hA : (bars k q runs P ts F' H c).Active wd) : wd.Ok ∧ ∃ e, Live k q runs P ts F' H c wd e := by
  obtain ⟨l0, hl0⟩ := fp_mem wd c
  have key {e : E} (hO : wd.Ok) (hi : ¬H.IsInit e) (ho : H.obj e) (hr : H.Reads e) (hf : H.fp e = wd.fp c) : ∃ e, Live k q runs P ts F' H c wd e := by
    rcases W.live hO hi (.inl hr) ⟨l0, hl0, by rw [Exec.In, hf]; exact hl0⟩ with ⟨t', x', i', n', -, hc', ha', D'⟩ | h
    · simp [Exec.Reads, Exec.acc?, D'.ev, Op.reads] at hr
    · exact ⟨e, h⟩
  obtain ⟨e, ⟨n, p, hO, t, x, i, e0, hc, h⟩ | ⟨m, hO, t, x, i, y, hc, hx, D⟩⟩ := hA
  · exact ⟨hO, key hO (hit_obj h).2.2.2 (hit_obj h).1 (hit_obj h).2.1 (by rw [h.fp, hc])⟩
  · obtain ⟨cd, v, rfl, h1, h2⟩ := W.wait_ev hx D
    have ho : cd.obj = true := by
      cases hb : wd.isBar
      · rw [h1 hb]; rfl
      · obtain ⟨_, _, rfl, -⟩ := h2 hb; rfl
    exact ⟨hO, key hO (not_init_own D.ev) (by simp [Exec.obj, Exec.acc?, D.ev, Op.obj, ho]) (W.wait_facts hx D).2.1 (by rw [(W.wait_facts hx D).1, hc])⟩

/-- One event sets a barrier up, and causes all else there. -/
theorem word (hO : wd.Ok) {e1 : E} (hA : Live k q runs P ts F' H c wd e1) : ∃ z, (bars k q runs P ts F' H c).Word H wd z ∧ (∀ l, H.In z l ↔ l ∈ wd.fp c) ∧ (wd.isBar = false → ∃ (u : Thread k) (xz : Item) (iz : Nat) (n : MbCount), u.1.val = c ∧ xz.act = .init wd.off n.1 ∧ Do k q runs P ts F' H u xz iz 0 (.acc ⟨mb u.1 wd.off, .fresh n⟩) z) := by
  classical
  obtain ⟨l0, hl0⟩ := fp_mem wd c
  have arrL {a : E} (h : (bars k q runs P ts F' H c).Arr wd a) : H.fp a = wd.fp c ∧ H.obj a := by
    obtain ⟨n, p, -, t, x, i, e0, hc, h⟩ := h; exact ⟨by rw [h.fp, hc], (hit_obj h).1⟩
  have waitL {a : E} (h : (bars k q runs P ts F' H c).Wait wd a) : H.fp a = wd.fp c := by
    obtain ⟨m, -, t, x, i, y, hc, hx, D⟩ := h; rw [(W.wait_facts hx D).1, hc]
  cases hb : wd.isBar
  · -- a barrier of memory: warp 0 sets it up
    obtain ⟨pl, hini⟩ := wd.ini hb hO
    have e2 (c : Nat) : wd.fp c = mb c wd.off := by cases wd <;> first | rfl | cases hb
    obtain ⟨t, x, i, j, y, e1, hc, D, hlate, -⟩ := hA.src
    obtain ⟨z, u, xz, iz, n, hu, haz, hn, Dz, -⟩ := W.set_up D hlate hini
    have huc : u.1.val = c := by rw [hu, hc]
    have hz := Dz.ev
    rw [hc] at hz
    have in_z {l : Loc} : H.In z l ↔ l ∈ wd.fp c := by rw [Exec.In, show H.fp z = mb c wd.off by simp [Exec.fp, hz, Ev.fp], e2]
    have sfp {a : E} (h : H.fp a = wd.fp c) : H.SameFp a z := fun l => by rw [in_z, Exec.In, h]
    -- it reaches what a thread does later
    have path {t' : Thread k} {x' : Item} {i' j' : Nat} {y' : Ev Loc} {e0 : E} (hc' : t'.1.val = c) (D' : Do k q runs P ts F' H t' x' i' j' y' e0) (hl' : Place.lt (0, 22, 1) x'.place)
        (hp : ∀ (x1 : Item) (i1 j1 : Nat) (y1 : Ev Loc) (e1 : E), Do k q runs P ts F' H t' x1 i1 j1 y1 e1 → H.tcgen05 e1 = false → x1.t = 0 → x1.place.lt x'.place → H.BasePath e1 e0) : H.BasePath z e0 := by
      obtain ⟨z', u', xz', iz', n', hu', haz', hn', Dz', x1, ib, jb, yb, b', hib, Db, htb, h0, hpb⟩ := W.set_up D' hl' hini
      obtain rfl := W.init_one huc (by rw [hu', hc']) haz haz' Dz Dz'
      exact hpb.trans (hp _ _ _ _ _ Db htb h0 (Entry.lt_place.1 ((W.idx Db D').1 hib)))
    have cause {b' : E} (h : Live k q runs P ts F' H c wd b') : H.Cause z b' := by
      obtain ⟨t', x', i', j', y', e0, hc', D', hl', hs, hp⟩ := h.src
      have hp := path hc' D' hl' hp
      rcases hs with ⟨rfl, hpx⟩ | hs
      · exact W.ha.base_cause hp (proxy_own hz nofun) hpx
      · exact .inr (.inr (.inr ⟨⟨_, _, _, _, _, hz⟩, h.obj, e0, hs, hp.reach⟩))
    refine ⟨z, ⟨⟨l0, in_z.2 hl0⟩, by simp [Exec.Writes, Exec.acc?, hz, Op.writes], by simp [Exec.Reads, Exec.acc?, hz, Op.reads], ?_, ?_, ?_, fun a h => sfp (arrL h).1, fun a h => sfp (waitL h), ?_⟩, fun _ => in_z, fun _ => ⟨u, xz, iz, n, huc, by rw [haz, hn], by rw [huc]; exact ⟨Dz.seen, hz⟩⟩⟩
    · change _ = wd.mode.state 0 ∅
      rw [Wd.fresh hb, ← hn]; simp [Exec.wv, hz, Exec.acc?]
    · intro a _ hw ⟨l, h1, h2⟩
      by_cases hi : H.IsInit a
      · exact .inl ⟨hi, by rintro ⟨_, _, h⟩; rw [hz] at h; cases h⟩
      right
      rcases W.live hO hi (.inr hw) ⟨l, in_z.1 h2, h1⟩ with ⟨t', x', i', n', -, hc', ha', D'⟩ | h
      · exact .inl (W.init_one hc' huc ha' haz D' Dz)
      · exact .inr (h.arr hw)
    · intro b' _ hr ho hf hi
      rcases W.live hO hi (.inl hr) ⟨l0, hl0, (hf _).2 (in_z.2 hl0)⟩ with ⟨t', x', i', n', -, hc', ha', D'⟩ | h
      · simp [Exec.Reads, Exec.acc?, D'.ev, Op.reads] at hr
      · exact .inr (cause h)
    · intro a ha' b' _ hr ho hf hi
      refine .inr ⟨(arrL ha').2, ?_, fun l => (sfp (arrL ha').1 l).trans (hf l).symm⟩
      rcases W.live hO hi (.inl hr) ⟨l0, hl0, (hf _).2 (in_z.2 hl0)⟩ with ⟨t', x', i', n', -, hc', ha', D'⟩ | h
      · simp [Exec.Reads, Exec.acc?, D'.ev, Op.reads] at hr
      · exact h.obj
  · -- a `bar.sync`'s: it begins with the block
    obtain ⟨z, rfl⟩ : ∃ z, wd = .bar z := by cases wd <;> first | exact ⟨_, rfl⟩ | cases hb
    have liv {e : E} (hi : ¬H.IsInit e) (ha : H.IsMemOp e) (hl : H.In e (.bar c (bar_ z))) : Live k q runs P ts F' H c (.bar z) e := by
      rcases W.live hO hi ha ⟨_, .head _, hl⟩ with ⟨_, _, _, _, h, -⟩ | h
      · cases h
      · exact h
    have root : ∀ e, H.Reads e → H.In e (.bar c (bar_ z)) → ∃ z0, H.IsInit z0 ∧ H.In z0 (.bar c (bar_ z)) := by
      refine fun e => before_induction (P := fun e => H.Reads e → H.In e (.bar c (bar_ z)) → ∃ z0, H.IsInit z0 ∧ H.In z0 (.bar c (bar_ z))) W.ha W.he.finite_noninitial (fun x ih hr hl => ?_) e
      obtain ⟨s, hs⟩ := W.ha.wf.rf_total x _ hr hl
      obtain ⟨hw, -, hsl, -⟩ := W.ha.wf.rf_wf _ _ _ hs
      by_cases hi : H.IsInit s
      · exact ⟨s, hi, hsl⟩
      · exact ih s (.single (.inr (.inr ⟨_, hs⟩))) hi (liv hi (.inr hw) hsl).reads hsl
    obtain ⟨z0, hzi, hzl⟩ : ∃ z0, H.IsInit z0 ∧ H.In z0 (.bar c (bar_ z)) := root _ hA.reads (by rw [Exec.In, hA.fp]; exact .head _)
    obtain ⟨l, v, hzv⟩ := id hzi
    obtain rfl : .bar c (bar_ z) = l := by simpa [Exec.In, Exec.fp, hzv] using hzl
    have sfp {a : E} (h : H.fp a = Wd.fp c (.bar z)) : H.SameFp a z0 := fun l => by
      rw [Exec.In, Exec.In, h, show H.fp z0 = [.bar c (bar_ z)] by simp [Exec.fp, hzv]]; rfl
    refine ⟨z0, ⟨⟨_, hzl⟩, by simp [Exec.Writes, hzv], by simp [Exec.Reads, Exec.acc?, hzv], ?_, ?_, fun _ _ _ _ _ _ => .inl hzi, fun a h => sfp (arrL h).1, fun a h => sfp (waitL h), ?_⟩, fun l => by rw [Exec.In, show H.fp z0 = [.bar c (bar_ z)] by simp [Exec.fp, hzv]]; rfl, nofun⟩
    · rw [show H.wv z0 = v by simp [Exec.wv, hzv], W.he.initial_value hzv]
      simp [bars, Wd.mode, Mode.state, KLaunch.prog, KLaunch.init, Loc.init]
    · intro a _ ha ⟨l, h1, h2⟩
      have hl : l = .bar c (bar_ z) := by simpa [Exec.In, Exec.fp, hzv] using h2
      subst hl
      by_cases hi : H.IsInit a
      · obtain ⟨l', v', ha'⟩ := id hi
        obtain rfl : Loc.bar c (bar_ z) = l' := by simpa [Exec.In, Exec.fp, ha'] using h1
        exact .inr (.inl (W.he.init_unique ha' hzv))
      · exact .inr (.inr ((liv hi (.inr ha) h1).arr ha))
    · intro a ha' b' _ hr ho hf hi
      exact .inr ⟨(arrL ha').2, (liv hi (.inl hr) ((hf _).2 hzl)).obj, fun l => (sfp (arrL ha').1 l).trans (hf l).symm⟩

omit W in
theorem arr_stage {c w l m p : Nat} {a : Act} {r : Rec} (h : wd.Does p a) (hd : Did k q c w l m a r) : ∃ y0, r.own[wd.stA]? = some [y0] := by
  cases wd <;> cases hd <;> does h <;> first | exact ⟨_, rfl⟩ | skip
omit W in
/-- A unit has one signal. -/
theorem sig_one {c w l j j' : Nat} {a : Act} {b b' : Access Loc Nat .unit} (h : UAcc k q c w l a j b) (ho : b.op.obj = true) (h' : UAcc k q c w l a j' b') (ho' : b'.op.obj = true) : j = j' := by
  have pr {c a : Nat} {A B : Fp} {tmem acc : Bool} {U : List (Access Loc Nat .unit)} {j : Nat} {b : Access Loc Nat .unit} (hU : Product c a A B tmem acc U) (hb : U[j]? = some b) (ho : b.op.obj = true) : False := by
    rcases hU.cases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨-, _, rfl⟩ | ⟨_, rfl⟩ <;> cases ho
  cases h <;> first | (cases ho; done) | (cases h' <;> first | rfl | (cases ho'; done)) | exact (pr ‹_› ‹_› ho).elim
omit W in
theorem _root_.Lachesis.FA4Causal.Work.sig {c : AsyncOp} {b0 : Access Loc Nat .unit} {b' : Access Loc E .unit} (hK : Work k q runs P ts F' H t x i j c b0 b' i0 e) (ho : b'.op.obj = true) : b0.op.obj = true := by
  have hr := hK.read; have hw := hK.write; have hc := hK.copy
  obtain ⟨fp, op⟩ := b0
  cases op with
  | read s q v => rw [hr _ _ _ rfl] at ho; exact ho
  | write s n => rw [hw _ _ rfl] at ho; cases ho
  | copy q => obtain ⟨e', _, _, h, -⟩ := hc q rfl; rw [h] at ho; cases ho
  | rmw s u v w => have := hK.rmw _ _ _ _ rfl; rw [this] at ho; exact ho
/-- An arrival is one event. -/
theorem hits_one (h : Hits k q runs P ts F' H wd n p t x i e0 a) (h' : Hits k q runs P ts F' H wd n' p' t x' i' e0' a') (hp : x.place = x'.place) : a = a' := by
  obtain ⟨y, D, hD⟩ := h.src
  obtain ⟨y', D', hD'⟩ := h'.src
  obtain ⟨⟨r, hs⟩, hev⟩ := id D
  obtain ⟨⟨r', hs'⟩, hev'⟩ := id D'
  obtain ⟨rfl, rfl⟩ := W.one hs.came hs'.came hp
  have hr := hs.rec_.symm.trans hs'.rec_
  cases hr
  obtain ⟨y0, hy0⟩ := arr_stage h.does hs.is
  obtain ⟨_, r1, h5, h6, j1, h7⟩ := W.V.of_own hev
  cases h5; rw [hs.rec_] at h6; cases h6
  obtain rfl : y0 = y := by rw [hy0] at h7; rcases j1 with _ | j1 <;> simp at h7; exact h7
  obtain ⟨rfl, rfl⟩ := W.V.once hev hev' hs.rec_ hy0
  rcases hD with rfl | ⟨hb, h1, op, rfl⟩ <;> rcases hD' with rfl | ⟨-, h1', op', h2'⟩
  · rfl
  · rw [h2'] at hev; have := (hit_obj h).2.1; simp [Exec.Reads, Exec.acc?, hev] at this
  · have := (hit_obj h').2.1; simp [Exec.Reads, Exec.acc?, hev] at this
  · have unit {a : E} (h : H.issueOf a = some e0) : ∃ b, H.ev a = .unit e0 b := by
      cases hev : H.ev a <;> simp [issueOf, hev] at h
      subst h; exact ⟨_, rfl⟩
    obtain ⟨b, hb1⟩ := unit h1
    obtain ⟨b', hb2⟩ := unit h1'
    have o1 : b.op.obj = true := by have := (hit_obj h).1; simpa [Exec.obj, Exec.acc?, hb1] using this
    have o2 : b'.op.obj = true := by have := (hit_obj h').1; simpa [Exec.obj, Exec.acc?, hb2] using this
    rcases W.evu hb1 with ⟨t2, x2, i2, j2, op2, b2, hK⟩ | ⟨hcell, -⟩
    · obtain ⟨j', b3, h3, h4, h5⟩ := hK.uniq hb2
      exact (h5 (sig_one h3 (h4 ▸ o2) hK.acc (hK.sig o1))).symm
    · exfalso
      obtain ⟨l, hl⟩ := fp_mem wd t.1
      have hl' : l ∈ b.fp := by have := h.fp; simp only [Exec.fp, hb1] at this; rw [this]; exact hl
      obtain ⟨_, _, _, rfl⟩ := hcell l hl'
      cases wd <;> first | (cases hb; done) | (obtain ⟨_, h, -⟩ := mem_by.1 hl; rw [sm_eq] at h; cases h)

/-- **The barriers of the tiles keep the ring's rules.** -/
theorem rules (c : Nat) : (bars k q runs P ts F' H c).Rules H := by
  have thr {t u : Thread k} (hc : t.1.val = c) (hc' : u.1.val = c) (hw : wp t = wp u) (hl : ln t = ln u) : t = u := by
    have a : t.2.val / 32 = u.2.val / 32 := hw
    have b : t.2.val % 32 = u.2.val % 32 := hl
    exact Prod.ext (Fin.ext (hc.trans hc'.symm)) (Fin.ext (by omega))
  refine ⟨W.he.finite_noninitial, fun _ _ => trivial, fun _ => trivial, fun _ => trivial, Wd.valid, fun wd hA => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hO : wd.Ok := by obtain ⟨e, ⟨_, _, h, -⟩ | ⟨_, h, -⟩⟩ := hA <;> exact h
    obtain ⟨-, e, h⟩ := W.active hA
    exact (W.word hO h).imp fun _ h => h.1
  · rintro wd n p a ⟨-, t, x, i, e0, hc, h⟩
    exact (h.seat.ok (W.wp_lt t) (lane_lt t) fun w => W.lead_lt _ w).2
  · rintro wd n p a a' ⟨-, t, x, i, e0, hc, h⟩ ⟨-, t', x', i', e0', hc', h'⟩
    have hs := h'.seat
    rw [show wld runs t' = wld runs t by unfold wld; rw [hc, hc'], show t'.1.val = t.1.val by rw [hc, hc']] at hs
    obtain ⟨h1, h2, h3⟩ := h.seat.uniq (W.wp_lt t) (W.wp_lt t') (lane_lt t) (lane_lt t') hs
    obtain rfl := thr hc hc' h1 h2
    exact W.hits_one h h' h3
  · rintro wd n p n' p' a ⟨-, t, x, i, e0, hc, h⟩ ⟨-, t', x', i', e0', hc', h'⟩
    obtain ⟨y, D, hD⟩ := h.src
    obtain ⟨y', D', hD'⟩ := h'.src
    have he : e0 = e0' := by
      rcases hD with rfl | ⟨-, h1, -⟩ <;> rcases hD' with rfl | ⟨-, h1', -⟩
      · rfl
      · rw [issueOf, D.ev] at h1'; cases h1'
      · rw [issueOf, D'.ev] at h1; cases h1
      · rw [h1] at h1'; exact Option.some.inj h1'
    subst he
    have hev := D.ev.symm.trans D'.ev
    simp only [Event.own.injEq, Prod.mk.injEq] at hev
    obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := hev
    obtain rfl : x = x' := by
      obtain ⟨_, s1⟩ := D.seen; obtain ⟨_, s2⟩ := D'.seen
      by_contra hne
      rcases s1.came with h3 | ⟨h0, F, h3⟩ <;> rcases s2.came with h4 | ⟨h0', F1, h4⟩
      · rw [h3] at h4; cases h4; exact hne rfl
      · have := (List.getElem?_eq_some_iff.1 h3).1; rw [(W.L t).path.split.2] at this; omega
      · have := (List.getElem?_eq_some_iff.1 h4).1; rw [(W.L t).path.split.2] at this; omega
      · rw [h3] at h4; cases h4; exact hne rfl
    exact h.seat.fun_ (W.wp_lt t) h'.seat
  · rintro wd n p a ⟨-, t, x, i, e0, hc, h⟩; exact h.upd
  · rintro wd m qe ⟨hO, t, x, i, y, hc, hx, D⟩
    obtain ⟨cd, v, rfl, h1, h2⟩ := W.wait_ev hx D
    cases hb : wd.isBar
    · obtain rfl := h1 hb
      exact .inl ⟨(by cases wd <;> first | rfl | cases hb), _, _, _, _, _, _, D.ev⟩
    · obtain ⟨u, a, rfl, Da⟩ := h2 hb
      obtain ⟨z, rfl⟩ : ∃ z, wd = .bar z := by cases wd <;> first | exact ⟨_, rfl⟩ | cases hb
      have hrv : H.rv a = u := by simp [Exec.rv, Exec.acc?, Da.ev, Op.rv?]
      have seat : ∃ n p, m = n + 1 ∧ Arrives_ k q t.1 (wld runs t) (wp t) (ln t) (.bar z) n p x.place ∧ (Wd.bar z).Does p x.act := by
        obtain ⟨s, hs⟩ := hx.act_bar
        generalize hen : x.toEntry = en at hx hs
        cases hx with
        | bar0 hw ht ha => exact ⟨_, _, rfl, .bar0' hw ht ha, _, _, rfl⟩
        | bar hw ht h3 hj ha => exact ⟨_, _, rfl, .bar' hw ht h3 hj ha, _, _, rfl⟩
      obtain ⟨n, p, rfl, hs, hd⟩ := seat
      refine .inr ⟨rfl, n, p, a, rfl, ⟨hO, t, x, i, a, hc, hs, hd, ⟨_, Da, .inl rfl⟩, ⟨.thread, .cta, none, u, by rw [Exec.acc?, Da.ev]; rfl, trivial⟩, by simp [Exec.fp, Da.ev, Ev.fp], .inl (by simp [scope?, acc?, Da.ev, Op.scope?]), proxy_own Da.ev (by simp)⟩, ?_, ?_⟩
      · exact W.ha.base_cause (W.V.path Da.ev D.ev (.inr ⟨rfl, show 2 < 3 by omega⟩) (W.tc_free Da.ev rfl) (W.tc_free D.ev rfl)) (proxy_own Da.ev (by simp)) (proxy_own D.ev (by simp))
      · rw [hrv]; exact ⟨_, _, _, _, _, _, D.ev⟩
  · rintro wd n p a ⟨hO, t, x, i, e0, hc, h⟩ E1
    obtain ⟨y, D, -⟩ := h.src
    have hs := h.seat
    rw [show wld runs t = world runs c by unfold wld; rw [hc], hc] at hs
    obtain ⟨q', hq, hb⟩ := W.past_sound (hs.past (W.wp_lt t) (lane_lt t)) hO hc rfl rfl rfl D fun w m q1 hq1 hb1 => E1 w m q1 hq1 (by rcases h.from_ with rfl | h3 <;> [exact hb1; exact hb1.trans h3])
    exact ⟨q', hq, by rcases h.from_ with rfl | h3 <;> [exact hb; exact hb.trans h3]⟩
  · rintro wd m q' ⟨hO, t, x, i, y, hc, hx, D⟩ hn
    have hb : wd.isBar = false := by cases wd <;> first | rfl | cases hn
    obtain ⟨en, h1, h2⟩ := hx.floor hb
    obtain ⟨x', i', y', e', rfl, hi, D', -⟩ := W.waited D h1 h2
    exact ⟨e', ⟨hO, t, x', i', y', hc, h1, D'⟩, (W.wait_acq h1 D' D hi).2⟩

/-- **Who waited has heard**: each arrival of the phases that the wait asked for, by a path that every ordinary event takes. -/
theorem heard (hx : Waits_ k q t.1 (wld runs t) (wp t) (ln t) wd m x.toEntry) (hq : Do k q runs P ts F' H t x i wd.stW y e) (hn : n < m) (hp : p < wd.mode.slots) :
    ∃ (u : Thread k) (xa : Item) (ia : Nat) (e0 a : E), u.1 = t.1 ∧ Hits k q runs P ts F' H wd n p u xa ia e0 a ∧ H.Before a e ∧ H.BasePath a e := by
  obtain ⟨a, ⟨-, u, xa, ia, e0, hc, h⟩, hb, hS⟩ := (((W.rules t.1).good W.ha e).wait (show (bars k q runs P ts F' H t.1).wait wd m e from ⟨hx.ok (W.wp_lt t), t, x, i, y, rfl, hx, hq⟩)).reached n hn p hp
  obtain ⟨cd, v, rfl, -⟩ := W.wait_ev hx hq
  refine ⟨u, xa, ia, e0, a, Fin.ext hc, h, hb, ?_⟩
  obtain ⟨y0, D0, hD0⟩ := h.src
  have hfp := h.fp; rw [hc] at hfp
  have had : H.address a = (ids (Thread k) Nat Nat Loc).host.address (H.fp a) := by
    cases hev : H.ev a <;> simp [Exec.address, hev, Exec.fp]
  have hca : H.ctaOf a = t.1.val := by
    rcases hD0 with rfl | ⟨hb, h1, -⟩
    · rw [W.V.cta_own D0.ev, hc]
    · cases hev : H.ev a with
      | unit i0 b1 =>
        have : e0 = i0 := by simpa [issueOf, hev] using h1.symm
        subst this
        have e2 : wd.fp t.1 = mb t.1 wd.off := by cases wd <;> first | rfl | cases hb
        exact W.V.cta_unit hev D0.ev (by simpa [Exec.fp, hev, e2] using hfp)
      | _ => simp [issueOf, hev] at h1
  have hms : H.MorallyStrong a e := heard_by hq.ev (W.V.cta_own hq.ev) hca h.scope.1 h.scope.2 hfp (by rw [had, hfp]; simp [Exec.address, hq.ev, Ev.fp])
  exact (hS hms).2.base (by rintro ⟨_, _, _, _, h'⟩; obtain ⟨pf, sc, b', v', hac, -⟩ := h.upd; simp [Exec.acc?, h'] at hac) (not_restrictedFence_acc hq.ev)
end Play
end Lachesis.FA4Causal

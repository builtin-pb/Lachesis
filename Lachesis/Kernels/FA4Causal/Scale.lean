import Kernels.FA4Causal.Bytes

/-! # The rows' scales, sums and maxima

One lane writes a word and one lane reads it, by turns: the word goes over with the barrier that their warps share, and the reader's `heeded` says that it was read.
-/

namespace Lachesis.FA4Causal
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- The word of row `r` of half `u`: its scale, or with `top` its maximum. -/
def wordAt (top : Bool) (u r : Nat) : Nat := if top then maxAt u r else scaleAt u r
/-- Turn `2 (K t + t + j)` puts the word of the block of keys `j` of tile `t`, the next one takes it. -/
inductive ScaleT (k : KLaunch) (q : Call) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (H : Exec (ids (Thread k) Nat Nat Loc) E) (c : Nat) (top : Bool) (u r : Nat) : Nat → E → Prop
  | put {t x i t0 j e} {v : Nat} (hx : ∃ o, x.act = .st o) (hc : t.1.val = c) (hw : wp t < 8) (hu : wp t / 4 = u) (hr : 32 * (wp t % 4) + ln t = r) (ht : t0 < (world runs c).T) (h1 : 1 ≤ j) (hj : j ≤ (world runs c).n k q c t0) (htop : top = true → j = (world runs c).n k q c t0)
      (hp : x.place = (t0 + 1, j, if top then 1 else if j < (world runs c).n k q c t0 then 7 else 0)) (D : Do k q runs P ts F' H t x i 0 (.acc ⟨by_ c (wordAt top u r) 4, .write .weak v⟩) e) : ScaleT k q runs P ts F' H c top u r (2 * ((world runs c).K k q c t0 + t0 + j)) e
  | get {t x i t0 j e} {v : Val} (hc : t.1.val = c) (hw : 8 ≤ wp t ∧ wp t < 12) (hu : u < 2) (hr : 32 * (wp t % 4) + ln t = r) (ht : t0 < (world runs c).T) (h1 : 1 ≤ j) (hj : j ≤ (world runs c).n k q c t0) (htop : top = true → j = (world runs c).n k q c t0)
      (hp : x.place = (t0 + 1, j, 50 * u + if top then 2 else 1)) (D : Do k q runs P ts F' H t x i 0 (.acc ⟨by_ c (wordAt top u r) 4, .read .weak .ret v⟩) e) : ScaleT k q runs P ts F' H c top u r (2 * ((world runs c).K k q c t0 + t0 + j) + 1) e

theorem wd_c {t : Thread k} {c : Nat} (hc : t.1.val = c) : wld runs t = world runs c := by unfold wld; rw [hc]
theorem thr_eq {t u : Thread k} {c : Nat} (hc : t.1.val = c) (hc' : u.1.val = c) (hw : wp t = wp u) (hl : ln t = ln u) : t = u := by
  have a : t.2.val / 32 = u.2.val / 32 := hw
  have b : t.2.val % 32 = u.2.val % 32 := hl
  exact Prod.ext (Fin.ext (hc.trans hc'.symm)) (Fin.ext (by omega))
/-- The thread of a warp and lane. -/
theorem Setup.thread (h : Setup k d q) {c w l : Nat} (t : Thread k) (hc : t.1.val = c) (hw : w < 16) (hl : l < 32) : ∃ u : Thread k, u.1.val = c ∧ wp u = w ∧ ln u = l :=
  ⟨(t.1, ⟨32 * w + l, by have := h.nthreads; omega⟩), hc, show (32 * w + l) / 32 = w by omega, show (32 * w + l) % 32 = l by omega⟩

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u' : Thread k} {i i' j j' k' m n p p' c u r : Nat} {x x' : Item} {e e' i0 e0 a b w : E} {y y' : Ev Loc} {l : Loc} {top : Bool}
include W

omit W in
/-- A barrier whose every seat is an arrival of the thread itself. -/
theorem _root_.Lachesis.FA4Causal.Wd.own {wd : Wd} {p : Nat} (h : (match wd with | .rd _ | .tl _ | .hd _ | .ly _ | .sn _ | .nt | .bar _ => true | _ => false) = true) {pl : Place} : ∀ x : Item, x.place = pl → wd.Does p x.act → (∃ o tx, x.act = .arrive o tx) ∨ ∃ s b n w, x.act = .bar s b n w := by
  intro x _ hd
  cases wd <;> first | (cases h; done) | exact .inl ⟨_, _, hd⟩ | (obtain ⟨_, _, h⟩ := hd; exact .inr ⟨_, _, _, _, h⟩)

/-- One entry, and a stage that holds one event: one event. -/
theorem same_ev (D : Do k q runs P ts F' H t x i j y e) (D' : Do k q runs P ts F' H t x' i' j y' e') (hp : x.place = x'.place) (hy : ∀ r, Is k q t x r → ∃ y0, r.own[j]? = some [y0]) : e = e' := by
  obtain ⟨⟨r, hs⟩, hev⟩ := D
  obtain ⟨⟨r', hs'⟩, hev'⟩ := D'
  obtain ⟨rfl, rfl⟩ := W.one hs.came hs'.came hp
  have hr := hs.rec_.symm.trans hs'.rec_
  cases hr
  obtain ⟨y0, hy0⟩ := hy r hs.is
  obtain ⟨_, r1, h5, h6, j1, h7⟩ := W.V.of_own hev
  cases h5; rw [hs.rec_] at h6; cases h6
  obtain rfl : y0 = y := by rw [hy0] at h7; rcases j1 with _ | j1 <;> simp at h7; exact h7
  exact (W.V.once hev hev' hs.rec_ hy0).1

omit W in
theorem put_mem {c w l t0 j : Nat} {W : World} (hw : w < 8) (ht : t0 < W.T) (h1 : 1 ≤ j) (hj : j ≤ W.n k q c t0) (htop : top = true → j = W.n k q c t0) :
    (⟨t0 + 1, j, if top then 1 else if j < W.n k q c t0 then 7 else 0, .st fun l => wordAt top (w / 4) (rowOf w l)⟩ : Entry) ∈ prog k q c W w l := by
  cases top
  · simp only [wordAt, Bool.false_eq_true, ↓reduceIte]
    rcases Nat.lt_or_ge j (W.n k q c t0) with hj' | hj'
    · refine in0 hw ht (.inl ⟨j, hj', ?_⟩)
      rw [ite_eq_left hj']; unfold part0 soft; dsimp only
      have h0 : ¬j = 0 := by omega
      by_cases h2 : j ≤ q.cutBy (W.block k c t0) <;> simp only [h0, h2, ↓reduceIte] <;> mm
    · obtain rfl : j = W.n k q c t0 := by omega
      rw [ite_eq_right (by omega)]; exact in0 hw ht (.inr (.head _))
  · obtain rfl := htop rfl
    exact in0 hw ht (.inr (.tail _ (.head _)))

theorem scale_turns (hu : u < 2) (hr : r < 128) (hp : wordAt top u r ≤ p ∧ p < wordAt top u r + 4) : Turns H c p (ScaleT k q runs P ts F' H c top u r) := by
  have hrg : (if top then 1308 else 284) ≤ p ∧ p < if top then 2332 else 1308 := by
    unfold wordAt scaleAt maxAt at hp; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢ <;> omega
  have hrg' : 284 ≤ p ∧ p < 2332 := by cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrg <;> omega
  -- a word handed over, and handed back
  have ahead {N N' : Nat} {a b : E} (ha : ScaleT k q runs P ts F' H c top u r (2 * N) a) (hb : ScaleT k q runs P ts F' H c top u r (2 * N' + 1) b) (hN : N ≤ N') : H.Cause a b := by
    generalize h1 : 2 * N = κ at ha
    generalize h2 : 2 * N' + 1 = κ' at hb
    cases ha with
    | get => omega
    | @put t x i t0 j e v hxa hc hw huw hrw ht hj1 hj htop hp1 D =>
      cases hb with
      | put => omega
      | @get t' x' i' t0' j' e' v' hc' hw' hu' hrw' ht' hj1' hj' htop' hp1' D' =>
        subst hc
        have hs : (t0 + 1, j, if j < (world runs t.1).n k q t.1 t0 then 8 else 2) = (t0 + 1, j, if j < (world runs t.1).n k q t.1 t0 then 8 else 2) := rfl
        have hl := lane_lt t; have hl' := lane_lt t'
        have hwd : (Wd.bar (wp t' - 8 + 4 * u)) = .bar (wp t) := by congr 1; omega
        have ha1 : Arrives_ k q t.1 (wld runs t) (wp t) (ln t) (.bar (wp t)) _ _ _ := .bar (t := t0) (j := j) hw ht hj
        have hw1 : Waits_ k q t'.1 (wld runs t') (wp t') (ln t') (.bar (wp t' - 8 + 4 * u)) _ _ := .bar (t := t0') (j := j') hw' (by rw [wd_c hc']; exact ht') hj1' (by rw [wd_c hc', hc']; exact hj') hu'
        rw [hwd] at hw1
        have := W.over D (W.tc_free D.ev rfl) ha1 (Wd.own rfl) (by
            rw [hp1]; cases top
            · simp only [Bool.false_eq_true, ↓reduceIte]; plt
            · obtain rfl := htop rfl; simp only [↓reduceIte]; plt)
          D' (.inl (W.tc_free D'.ev rfl)) hw1 (by rw [hp1']; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> plt) (by rw [wd_c hc', hc']; change _ < _ + 1; unfold wld; omega) (Fin.ext hc'.symm)
        exact W.ha.base_cause this (proxy_own D.ev (by simp)) (proxy_own D'.ev (by simp))
  have back {N N' : Nat} {a b : E} (ha : ScaleT k q runs P ts F' H c top u r (2 * N' + 1) a) (hb : ScaleT k q runs P ts F' H c top u r (2 * N) b) (hN : N' < N) : H.Cause a b := by
    generalize h1 : 2 * N = κ at hb
    generalize h2 : 2 * N' + 1 = κ' at ha
    cases hb with
    | get => omega
    | @put t x i t0 j e v hxa hc hw huw hrw ht hj1 hj htop hp1 D =>
      cases ha with
      | put => omega
      | @get t' x' i' t0' j' e' v' hc' hw' hu' hrw' ht' hj1' hj' htop' hp1' D' =>
        subst hc
        have hl := lane_lt t; have hl' := lane_lt t'
        have ha1 : Arrives_ k q t'.1 (wld runs t') (wp t') (ln t') (.hd u) _ _ _ := .hd (t := t0') (j := j') hw' (by rw [wd_c hc']; exact ht') hj1' (by rw [wd_c hc', hc']; exact hj') hu'
        have hw1 : Waits_ k q t.1 (wld runs t) (wp t) (ln t) (.hd (wp t / 4)) _ _ := .hd (t := t0) (j := j - 1) hw ht (by change _ < (world runs t.1).n k q t.1 t0; omega)
        rw [huw] at hw1
        have := W.over D' (W.tc_free D'.ev rfl) ha1 (Wd.own rfl) (by
            rw [hp1', wd_c hc', hc']; cases top
            · simp only [Bool.false_eq_true, ↓reduceIte]; plt
            · obtain rfl := htop' rfl; simp only [↓reduceIte, Nat.lt_irrefl]; plt)
          D (.inl (W.tc_free D.ev rfl)) hw1 (by rw [hp1]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> plt) (by rw [wd_c hc', hc']; unfold wld; omega) (Fin.ext hc')
        exact W.ha.base_cause this (proxy_own D'.ev (by simp)) (proxy_own D.ev (by simp))
  constructor
  · -- which access it is
    intro e hi hm hl
    rcases W.at_low hi hm hl hrg' with ⟨t, x, i, o, v, hc, hd, h, D⟩ | ⟨t, x, i, o, v, hc, hxa, hd, h, D⟩
    · have hln := lane_lt t
      generalize hpl : x.place = pl at hd
      cases hd with
      | @ldScale t0 j u' hw ht h1 hj hu' =>
        cases top
        · obtain ⟨rfl, hrr⟩ : u' = u ∧ 32 * (wp t % 4) + ln t = r := by simp only [wordAt, scaleAt, rowOf, Bool.false_eq_true, ↓reduceIte] at h hp; omega
          exact ⟨_, .get hc hw hu hrr ht h1 hj (by simp) hpl (by simpa only [wordAt, rowOf, hrr, Bool.false_eq_true, ↓reduceIte] using D)⟩
        · simp only [scaleAt, rowOf, ↓reduceIte] at h hrg; omega
      | @ldTop t0 u' hw ht hu' =>
        cases top
        · simp only [maxAt, rowOf, Bool.false_eq_true, ↓reduceIte] at h hrg; omega
        · obtain ⟨rfl, hrr⟩ : u' = u ∧ 32 * (wp t % 4) + ln t = r := by simp only [wordAt, maxAt, rowOf, ↓reduceIte] at h hp; omega
          exact ⟨_, .get hc hw hu hrr ht (n_pos _) le_rfl (fun _ => rfl) hpl (by simpa only [wordAt, rowOf, hrr, ↓reduceIte] using D)⟩
    · have hln := lane_lt t
      generalize hpl : x.place = pl at hd
      cases hd with
      | @scale t0 j hw ht h1 hj =>
        cases top
        · obtain ⟨huu, hrr⟩ : wp t / 4 = u ∧ 32 * (wp t % 4) + ln t = r := by simp only [wordAt, scaleAt, rowOf, Bool.false_eq_true, ↓reduceIte] at h hp; omega
          exact ⟨_, .put ⟨_, hxa⟩ hc hw huu hrr ht h1 hj (by simp) (by simpa using hpl) (by simpa only [wordAt, rowOf, hrr, huu, Bool.false_eq_true, ↓reduceIte] using D)⟩
        · simp only [scaleAt, rowOf, ↓reduceIte] at h hrg; omega
      | @top t0 hw ht =>
        cases top
        · simp only [maxAt, rowOf, Bool.false_eq_true, ↓reduceIte] at h hrg; omega
        · obtain ⟨huu, hrr⟩ : wp t / 4 = u ∧ 32 * (wp t % 4) + ln t = r := by simp only [wordAt, maxAt, rowOf, ↓reduceIte] at h hp; omega
          exact ⟨_, .put ⟨_, hxa⟩ hc hw huu hrr ht (n_pos _) le_rfl (fun _ => rfl) (by simpa using hpl) (by simpa only [wordAt, rowOf, hrr, huu, ↓reduceIte] using D)⟩
  · rintro κ e (⟨-, -, -, -, -, -, -, -, -, -, D⟩ | ⟨-, -, -, -, -, -, -, -, -, D⟩) <;> (simp only [Exec.In, Exec.fp, D.ev, Ev.fp]; exact mem_by.2 ⟨p, rfl, hp.1, hp.2⟩)
  · rintro κ e (⟨-, -, -, -, -, -, -, -, -, -, D⟩ | ⟨-, -, -, -, -, -, -, -, -, D⟩) <;> exact not_init_own D.ev
  · rintro κ e (⟨-, hc, -, -, -, -, -, -, -, -, D⟩ | ⟨hc, -, -, -, -, -, -, -, -, D⟩)
    · exact ⟨.write D.ev, by simp only [originCta, D.ev]; rw [W.V.cta_own D.ev, hc]⟩
    · exact ⟨.read D.ev, by simp only [originCta, D.ev]; rw [W.V.cta_own D.ev, hc]⟩
  · rintro κ e (⟨-, -, -, -, -, -, -, -, -, -, D⟩ | ⟨-, -, -, -, -, -, -, -, -, D⟩)
    · exact ⟨fun _ => by omega, fun h => by simp [Exec.Reads, Exec.acc?, D.ev, Op.reads] at h⟩
    · exact ⟨fun h => by simp [Exec.Writes, Exec.acc?, D.ev, Op.writes] at h, fun _ => by omega⟩
  · rintro κ e (⟨-, -, -, -, -, -, -, -, -, -, D⟩ | ⟨-, -, -, -, -, -, -, -, -, D⟩) hw
    · exact ⟨_, by simp [Exec.wv, D.ev, Exec.acc?]; rfl⟩
    · simp [Exec.Writes, Exec.acc?, D.ev, Op.writes] at hw
  · -- one turn after another
    intro κ κ' a b ha hb hlt hev
    have two {κ : Nat} {a : E} (h : ScaleT k q runs P ts F' H c top u r κ a) : ∃ N, κ = 2 * N ∨ κ = 2 * N + 1 := by cases h <;> [exact ⟨_, .inl rfl⟩; exact ⟨_, .inr rfl⟩]
    obtain ⟨N, rfl | rfl⟩ := two ha <;> obtain ⟨N', rfl | rfl⟩ := two hb
    · generalize h1 : 2 * N = κ at ha
      generalize h2 : 2 * N' = κ' at hb
      cases ha with
      | get => omega
      | @put t x i t0 j e v hxa hc hw huw hrw ht hj1 hj htop hp1 D =>
        cases hb with
        | get => omega
        | @put t' x' i' t0' j' e' v' hxa' hc' hw' huw' hrw' ht' hj1' hj' htop' hp1' D' =>
          have hl := lane_lt t; have hl' := lane_lt t'
          obtain rfl := thr_eq hc hc' (by omega) (by omega)
          have hii : i < i' := (W.idx D D').2 (Entry.lt_place.2 (by
            rw [hp1, hp1']
            rcases K_cmp k q c (world runs c) t0 t0' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩
            · exact .inl (by simp only; omega)
            · exact .inr ⟨rfl, .inl (by simp only; omega)⟩
            · omega))
          exact W.ha.base_cause (W.V.path D.ev D'.ev (.inl hii) (W.tc_free D.ev rfl) (W.tc_free D'.ev rfl)) (proxy_own D.ev (by simp)) (proxy_own D'.ev (by simp))
    · exact ahead ha hb (by omega)
    · exact back ha hb (by omega)
    · omega
  · intro κ a b ha hb hev
    cases ha with
    | get => omega
    | @put t x i t0 j e v hxa hc hw huw hrw ht hj1 hj htop hp1 D =>
      generalize h2 : 2 * ((world runs c).K k q c t0 + t0 + j) = κ' at hb
      cases hb with
      | get => omega
      | @put t' x' i' t0' j' e' v' hxa' hc' hw' huw' hrw' ht' hj1' hj' htop' hp1' D' =>
        have hl := lane_lt t; have hl' := lane_lt t'
        obtain rfl := thr_eq hc hc' (by omega) (by omega)
        left
        have hpp : x.place = x'.place := by
          rw [hp1, hp1']
          rcases K_cmp k q c (world runs c) t0 t0' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> [omega; skip; omega]
          obtain rfl : j = j' := by omega
          rfl
        obtain ⟨rfl, rfl⟩ := W.one D.seen.choose_spec.came D'.seen.choose_spec.came hpp
        obtain ⟨o, ho⟩ := hxa
        obtain ⟨⟨r1, hs⟩, hev1⟩ := D
        have hd := hs.is; unfold Is at hd; rw [ho] at hd
        cases hd
        exact (W.V.once hev1 D'.ev hs.rec_ (by
          obtain ⟨_, r2, h5, h6, j1, h7⟩ := W.V.of_own hev1
          cases h5; rw [hs.rec_] at h6; cases h6
          rcases j1 with _ | j1 <;> simp at h7
          simp only [List.getElem?_cons_zero, h7])).1
  · intro κ e he hodd
    generalize h2 : κ = κ' at he
    cases he with
    | put => omega
    | @get t x i t0 j e v hc hw huu hrw ht hj1 hj htop hp1 D =>
      have hl := lane_lt t
      obtain ⟨s, hsc, hsw, hsl⟩ := W.set.thread (c := c) (w := 4 * u + r / 32) (l := r % 32) t hc (by omega) (by omega)
      subst hc
      have hwd : (Wd.bar (wp t - 8 + 4 * u)) = .bar (wp s) := by congr 1; omega
      have ha1 : Arrives_ k q s.1 (wld runs s) (wp s) (ln s) (.bar (wp s)) _ _ _ := .bar (t := t0) (j := j) (by omega) (by rw [wd_c hsc]; exact ht) (by rw [wd_c hsc, hsc]; exact hj)
      have hw1 : Waits_ k q t.1 (wld runs t) (wp t) (ln t) (.bar (wp t - 8 + 4 * u)) _ _ := .bar (t := t0) (j := j) hw ht hj1 hj huu
      rw [hwd] at hw1
      obtain ⟨xa, ia, e0, a, hpa, hh, -⟩ := W.hear D (.inl (W.tc_free D.ev rfl)) hw1 (by rw [hp1]; cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> plt) (by rw [wd_c hsc, hsc]; exact Nat.lt_succ_self _) (Fin.ext hsc) ha1
      obtain ⟨y0, D0, -⟩ := hh.src
      have hput := put_mem (k := k) (q := q) (c := s.1) (W := wld runs s) (w := wp s) (l := ln s) (top := top) (t0 := t0) (j := j) (by omega) (by rw [wd_c hsc]; exact ht) hj1 (by rw [wd_c hsc, hsc]; exact hj) (by rw [wd_c hsc, hsc]; exact htop)
      obtain ⟨i1, m1, r1, hl1, hs1⟩ := W.done_ D0.seen.choose_spec.came hput (Entry.lt_place.2 (by
        rw [hpa]; cases top
        · simp only [Bool.false_eq_true, ↓reduceIte]; plt
        · rw [wd_c hsc, hsc]; obtain rfl := htop rfl; simp only [↓reduceIte, Nat.lt_irrefl]; plt))
      have hd := hs1.is
      unfold Is at hd
      obtain ⟨v1, hv1⟩ : ∃ v1 : Nat, (r1.own[0]?).bind (·[0]?) = some (.acc ⟨by_ s.1 (wordAt top (wp s / 4) (rowOf (wp s) (ln s))) 4, .write .weak v1⟩) := by cases hd; exact ⟨_, rfl⟩
      obtain ⟨e1, De⟩ := W.there hs1 D0.ev (.inl hl1) hv1
      have e2 : wordAt top (wp s / 4) (rowOf (wp s) (ln s)) = wordAt top u r := by
        rw [show wp s / 4 = u by omega, show rowOf (wp s) (ln s) = r by unfold rowOf; omega]
      rw [e2, hsc] at De
      refine ⟨e1, 2 * ((world runs t.1).K k q t.1 t0 + t0 + j), rfl, .put ⟨_, rfl⟩ hsc (by omega) (by omega) (by omega) ht hj1 hj htop (by simp only [Entry.place, wd_c hsc, hsc]) De, by simp [Exec.Writes, Exec.acc?, De.ev, Op.writes]⟩
end Play
end Lachesis.FA4Causal

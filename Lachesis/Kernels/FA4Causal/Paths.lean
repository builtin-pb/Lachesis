import Kernels.FA4Causal.Laws

/-! # From one use of a place to the next -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- What warp 12 issues to Tensor Memory stands in a tile, before its last wait. -/
def Tc (k : KLaunch) (q : Call) (c : Nat) (W : World) (x : Entry) : Prop := match x.act with
  | .scores _ _ _ | .sums _ _ _ _ | .commit _ => ∃ t < W.T, x.t = t + 1 ∧ (x.j < W.n k q c t ∨ x.j = W.n k q c t ∧ x.s < 48)
  | _ => True

theorem tc12 {c l : Nat} {W : World} : Each (Tc k q c W) (prog k q c W 12 l) := by
  refine each_prog (by decide) ?_ (by omega) (by omega) ?_ ?_ ?_
  · unfold start; each
    all_goals trivial
  · intro _; unfold start12; each
    all_goals trivial
  · intro t ht m; unfold step
    simp only [show ¬12 < 8 by decide, show ¬12 < 12 by decide, ↓reduceIte]
    unfold step12 part12 weigh eight six done_ answer; each
    all_goals first | trivial | (refine ⟨t, ht, rfl, ?_⟩; dsimp only; omega)
  · unfold fin fin12
    simp only [show ¬12 < 8 by decide, show ¬12 < 12 by decide, ↓reduceIte]; each
    all_goals trivial

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' m n p p' c : Nat} {x x' : Item} {r r' : Rec} {e e' i0 e0 e0' a a' b : E} {y y' : Ev Loc} {wd : Wd}
include W

/-- An event that a wait of its thread before it reaches: an ordinary one, or warp 12's issue of work on Tensor Memory, behind the wait's after-fence. -/
def Reachable (x : Item) (t : Thread k) (H : Exec (ids (Thread k) Nat Nat Loc) E) (e : E) : Prop := H.tcgen05 e = false ∨ wp t = 12 ∧ H.tcgen05 e = true ∧ match x.act with | .scores _ _ _ | .sums _ _ _ _ | .commit _ => True | _ => False

/-- **What a thread has waited for reaches what it does next.** -/
theorem into (D : Do k q runs P ts F' H t x' i' j' y' e') (htc : H.tcgen05 e' = false) (D0 : Do k q runs P ts F' H t x i j y e) (hR : Reachable x t H e) (hlt : x'.place.lt x.place) (hW : ∃ wd m, Waits_ k q t.1 (wld runs t) (wp t) (ln t) wd m x'.toEntry) : H.BasePath e' e := by
  have hi : i' < i := (W.idx D D0).2 (Entry.lt_place.2 hlt)
  rcases hR with h1 | ⟨hw, h1, h2⟩
  · exact W.V.path D.ev D0.ev (.inl hi) htc h1
  obtain ⟨⟨r, hs⟩, hev⟩ := id D0
  have hx := W.ent hs.came
  obtain ⟨t0, ht0, p1, p2⟩ : ∃ t0 < (wld runs t).T, x.t = t0 + 1 ∧ (x.j < World.n k q t.1 (wld runs t) t0 ∨ x.j = World.n k q t.1 (wld runs t) t0 ∧ x.s < 48) := by
    have := (tc12 (k := k) (q := q) (c := t.1) (W := wld runs t) (l := ln t)).all _ (hw ▸ hx)
    unfold Tc at this
    cases hx : x.act <;> rw [hx] at h2 this <;> first | exact h2.elim | exact this
  have ne {f : Entry} (hf : f ∈ prog k q t.1 (wld runs t) 12 (ln t)) (ha : f.act = .fence .tcAfter) : x.place ≠ f.place := fun h => by
    have := place_one (W.wp_lt t) hx (hw ▸ hf) h
    rw [this, ha] at h2; exact h2
  have hfe : ∃ f ∈ prog k q t.1 (wld runs t) (wp t) (ln t), f.act = .fence .tcAfter ∧ x'.place.lt f.place ∧ f.place.lt x.place := by
    obtain ⟨wd', m, hW⟩ := hW
    rcases (hw ▸ hW : Waits_ k q t.1 (wld runs t) 12 (ln t) wd' m x'.toEntry).fenced with rfl | hf
    · have h3 := ne (first_fence ht0) rfl
      have h4 : x.place ≠ (t0 + 1, 0, 0) := fun h => by
        have := place_one (W.wp_lt t) hx (hw ▸ (Waits_.qFm rfl ht0 (by omega : 0 < 2)).mem (by decide)) h
        rw [this] at h2; exact h2
      refine ⟨_, hw ▸ first_fence ht0, rfl, ?_, ?_⟩
      · generalize hen : x'.toEntry = en at hW
        cases hW with
        | @an t1 ht1 =>
          rw [show x'.place = (t1 + 1, World.n k q t.1 (wld runs t) t1, 48) by rw [hen]; simp only [Entry.place, hw]; rfl] at hlt
          simp only [Place.lt, Entry.place] at hlt ⊢
          by_contra hge
          obtain rfl : t1 = t0 := by omega
          omega
      · simp only [Place.lt, Entry.place, ne_eq, Prod.mk.injEq] at h3 h4 ⊢; omega
    · refine ⟨⟨x'.t, x'.j, x'.s + 1, .fence .tcAfter⟩, hw ▸ hf, rfl, .inr ⟨rfl, .inr ⟨rfl, Nat.lt_succ_self _⟩⟩, ?_⟩
      have h3 := ne hf rfl
      simp only [Place.lt, Entry.place, ne_eq, Prod.mk.injEq] at hlt h3 ⊢; omega
  obtain ⟨f, hf, hfa, h3, h4⟩ := hfe
  obtain ⟨jf, mf, rf, hjf, hsf⟩ := W.done_ hs.came hf (Entry.lt_place.2 h4)
  obtain ⟨ef, hef⟩ := W.there hsf hev (.inl hjf) (j := 0) (j1 := 0) (y1 := .fence .tcAfter) (by have hd := hsf.is; unfold Is at hd; rw [hfa] at hd; cases hd; rfl)
  exact path_after hef.ev (W.V.po D.ev hef.ev (.inl ((W.idx D hef).2 (Entry.lt_place.2 h3)))) (W.V.po hef.ev hev (.inl hjf)) h1 (not_allocator htc)

/-- **What arrives at `pl` for phase `n` reaches whatever is behind a wait for more phases.** -/
theorem hear_ (D : Do k q runs P ts F' H t x i j y e) (hR : Reachable x t H e) {en : Entry} (hw : Waits_ k q t.1 (wld runs t) (wp t) (ln t) wd m en) (hlt : en.place.lt x.place) (hn : n < m) (hu : u.1 = t.1) {pl : Place} (ha : Arrives_ k q u.1 (wld runs u) (wp u) (ln u) wd n p pl) :
    ∃ (xa : Item) (ia : Nat) (e0 a : E), xa.place = pl ∧ Hits k q runs P ts F' H wd n p u xa ia e0 a ∧ H.BasePath a e ∧ H.Before a e := by
  obtain ⟨xq, iq, yq, eq', rfl, hi, Dq, htc⟩ := W.waited D hw hlt
  obtain ⟨u', xa, ia, e0, a, hu', hh, hb, hp⟩ := W.heard hw Dq hn (ha.ok (W.wp_lt u) (lane_lt u) fun w => W.lead_lt _ w).2
  have hs := hh.seat
  have hcc : u'.1 = u.1 := hu'.trans hu.symm
  rw [show wld runs u' = wld runs u by unfold wld; rw [hcc], hcc] at hs
  obtain ⟨h1, h2, h3⟩ := hs.uniq (W.wp_lt u') (W.wp_lt u) (lane_lt u') (lane_lt u) ha
  obtain rfl : u' = u := Prod.ext hcc (Fin.ext (by have a : u'.2.val / 32 = u.2.val / 32 := h1; have b : u'.2.val % 32 = u.2.val % 32 := h2; omega))
  refine ⟨xa, ia, e0, a, h3, hh, hp.trans (W.into Dq htc D hR hlt ⟨_, _, hw⟩), hb.trans ?_⟩
  obtain ⟨cd, v, rfl, -⟩ := W.wait_ev hw Dq
  exact W.V.before_po Dq.ev D.ev (.inl hi)
theorem hear (D : Do k q runs P ts F' H t x i j y e) (hR : Reachable x t H e) {en : Entry} (hw : Waits_ k q t.1 (wld runs t) (wp t) (ln t) wd m en) (hlt : en.place.lt x.place) (hn : n < m) (hu : u.1 = t.1) {pl : Place} (ha : Arrives_ k q u.1 (wld runs u) (wp u) (ln u) wd n p pl) :
    ∃ (xa : Item) (ia : Nat) (e0 a : E), xa.place = pl ∧ Hits k q runs P ts F' H wd n p u xa ia e0 a ∧ H.BasePath a e :=
  let ⟨xa, ia, e0, a, h1, h2, h3, _⟩ := W.hear_ D hR hw hlt hn hu ha; ⟨xa, ia, e0, a, h1, h2, h3⟩

/-- **A hand-over**: what a thread does before its own arrival reaches what another does behind a wait for that. -/
theorem over (D' : Do k q runs P ts F' H u x' i' j' y' e') (htc : H.tcgen05 e' = false) {pl : Place} (ha : Arrives_ k q u.1 (wld runs u) (wp u) (ln u) wd n p pl) (hown : ∀ x : Item, x.place = pl → wd.Does p x.act → (∃ o tx, x.act = .arrive o tx) ∨ ∃ s b n w, x.act = .bar s b n w) (hla : x'.place.lt pl)
    (D : Do k q runs P ts F' H t x i j y e) (hR : Reachable x t H e) {en : Entry} (hw : Waits_ k q t.1 (wld runs t) (wp t) (ln t) wd m en) (hlt : en.place.lt x.place) (hn : n < m) (hu : u.1 = t.1) : H.BasePath e' e := by
  obtain ⟨xa, ia, e0, a, rfl, hh, hp⟩ := W.hear D hR hw hlt hn hu ha
  obtain ⟨y0, D0, h0⟩ := hh.src
  have : a = e0 := by
    refine h0.resolve_right fun ⟨hb, _, op, h⟩ => ?_
    subst h
    obtain ⟨⟨r, hs⟩, hev⟩ := D0
    obtain ⟨_, r1, h5, h6, j1, h7⟩ := W.V.of_own hev
    cases h5; rw [hs.rec_] at h6; cases h6
    have hd := hs.is; unfold Is at hd
    have e1 : wd.stA = 0 := by unfold Wd.stA; rw [hb]; rfl
    rw [e1] at h7
    rcases hown _ rfl hh.does with ⟨o, tx, hx⟩ | ⟨s, b, n', w', hx⟩
    · rw [hx] at hd; cases hd; rcases j1 with _ | j1 <;> simp at h7
    · obtain ⟨z, rfl, -⟩ := (hx ▸ hh.does : wd.Does p _).bar; cases hb
  subst this
  exact (W.V.path D'.ev D0.ev (.inl ((W.idx D' D0).2 (Entry.lt_place.2 hla))) htc hh.upd.plain).trans hp
end Play
end Lachesis.FA4Causal

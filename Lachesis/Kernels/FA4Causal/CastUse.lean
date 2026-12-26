import Kernels.FA4Causal.CastFrom
import Kernels.FA4Causal.Whole

/-! # The products and their events -/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

section
variable {c : Nat} {Wo : World} {w l t j u i : Nat}
/-- The products of a block's scores, and of its sums, are there. -/
theorem all_score (hw : w = 12) (hl : l = Wo.lead w) (ht : t < Wo.T) (hj : j < Wo.n k q c t) (hu : u < 2) (hi : i < 8) : (⟨t + 1, j, sAt j u + i, .scores u (2 * (Wo.K k q c t + j) % 3) i⟩ : Entry) ∈ prog k q c Wo w l := by
  have e8 : ∀ s st, (⟨t + 1, j, s + i, .scores u st i⟩ : Entry) ∈ eight Wo w l t j s u st := fun s st => mem_only.2 ⟨hl, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩
  refine in12 hw ht (.inl ⟨j, hj, ?_⟩)
  unfold part12; dsimp only
  by_cases h0 : j = 0
  · subst h0
    rw [ite_eq_left rfl]
    unfold sAt; rw [ite_eq_left rfl]
    interval_cases u
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (e8 _ _))))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (e8 _ _)))
  · rw [ite_eq_right h0]
    unfold sAt; rw [ite_eq_right h0]
    interval_cases u
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (e8 _ _))))))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (e8 _ _)))
theorem all_sum (hw : w = 12) (hl : l = Wo.lead w) (ht : t < Wo.T) (h1 : 1 ≤ j) (hj : j ≤ Wo.n k q c t) (hu : u < 2) (hi : i < 8) : ∃ st, (⟨t + 1, j, mAt k q c Wo t j u + if i < 6 then 6 + i else 8 + i, .sums u st i (decide (i ≠ 0) || decide (j ≠ 1))⟩ : Entry) ∈ prog k q c Wo w l := by
  have e6 : ∀ s st g p0 p1 p2 p3 vals, (⟨t + 1, j, s + if i < 6 then 6 + i else 8 + i, .sums u st i (decide (i ≠ 0) || decide (j ≠ 1))⟩ : Entry) ∈ weigh Wo w l t j s u st g (decide (j ≠ 1)) p0 p1 p2 p3 vals := fun s st g p0 p1 p2 p3 vals => by
    unfold weigh
    by_cases h6 : i < 6
    · rw [ite_eq_left h6]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_only.2 ⟨hl, List.mem_map.2 ⟨i, List.mem_range.2 (by omega), by simp [Nat.add_assoc]⟩⟩)))
    · rw [ite_eq_right h6]
      obtain ⟨i', rfl⟩ : ∃ i', i = 6 + i' := ⟨i - 6, by omega⟩
      exact List.mem_append_right _ (mem_only.2 ⟨hl, List.mem_map.2 ⟨i', List.mem_range.2 (by omega), by simp only [Entry.mk.injEq, true_and, and_true]; omega⟩⟩)
  rcases Nat.lt_or_eq_of_le hj with h | h
  · refine ⟨(2 * (Wo.K k q c t + j) - 1) % 3, in12 hw ht (.inl ⟨j, h, ?_⟩)⟩
    unfold part12; dsimp only
    rw [ite_eq_right (by omega)]
    unfold mAt; rw [ite_eq_left h]
    interval_cases u
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (e6 _ _ _ _ _ _ _ _))))))))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (e6 _ _ _ _ _ _ _ _))))))
  · refine ⟨(2 * (Wo.K k q c t + j) - 1) % 3, in12 hw ht (.inr fun m => ?_)⟩
    unfold step12; dsimp only
    rw [show mAt k q c Wo t j u = 6 + 20 * u by unfold mAt; rw [ite_eq_right (by omega)], ← h]
    interval_cases u
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (e6 _ _ _ _ _ _ _ _))))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (e6 _ _ _ _ _ _ _ _))))
end

theorem plate_get {c a r m : Nat} (hr : r < 128) (hm : m < 128) : (plate c a)[128 * r + m]? = some (.cell c r (a + m)) := by
  unfold plate; rw [range_flatMap_at (n := 128) (fun _ => by simp) hr hm]; simp [hm]
theorem prob_get {c u i r j : Nat} (hr : r < 128) (hj : j < 8) : (probOf c u i)[8 * r + j]? = some (.cell c r (64 + 128 * u + 8 * i + j)) := by
  unfold probOf; rw [range_flatMap_at (n := 8) (fun _ => by simp) hr hj]; simp [hj]

/-- A numbered cell of a write. -/
def Leaves_ (H : Exec (ids (Thread k) Nat Nat Loc) E) (w : E) (c r p v : Nat) : Prop := ∃ N i, H.wv w = .num N ∧ (H.fp w)[i]? = some (.cell c r p) ∧ v = cut 32 N i

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' m n p c g h r s t1 : Nat} {x x' xa : Item} {rc : Rec} {e e' i0 i1 a b f w : E} {y y' : Ev Loc} {en en' : Entry} {op op' : AsyncOp} {b1 b2 : Access Loc E .unit} {A B : Nat} {fp : Fp}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k q runs P ts F' H
set_option quotPrecheck false in
local notation "Celt" => Cel k q runs P ts F' H
set_option quotPrecheck false in
local notation "Tim" => Tim_ k q runs P ts F' H c

omit W in
/-- A record's issue. -/
theorem issue_ev (hX : (k.prog d).Executes runs H) (hs : Seen k q runs P ts F' t i x rc) (h0 : rc.own[0]? = some [.issue op]) : ∃ i0, Doo t x i 0 (.issue op) i0 := by
  obtain ⟨e, he⟩ := hX.own_event (t := t) (i := i) (k := 0) (j := 0) (x := .issue op) (by simp only [ownAt, hs.rec_, Option.bind_some, h0]; rfl)
  exact ⟨e, ⟨_, hs⟩, he⟩

/-- A unit's read, as an event. -/
theorem unit_read (D : Doo t x i 0 (.issue op) i0) (hs : Seen k q runs P ts F' t i x rc) (h0 : rc.own[0]? = some [.issue op]) {s : Strength Rd} {o : Use .unit} {v : Val} (hb : (rc.unit[0]?).bind (·[j]?) = some ⟨fp, .read s o v⟩) :
    ∃ e j', H.ev e = .unit i0 ⟨fp, .read s o v⟩ ∧ Work k q runs P ts F' H t x i j' op ⟨fp, .read s o v⟩ ⟨fp, .read s o v⟩ i0 e := by
  obtain ⟨e, ⟨fp1, op1⟩, he, hfp, h1, -⟩ := W.V.units D.ev hs.rec_ h0 hb
  simp only at hfp; subst hfp
  have h1 := h1 _ _ _ rfl
  simp only at h1; subst h1
  rcases W.evu he with ⟨t', x', i', j', c', b, K⟩ | ⟨-, t', i', y, r1, h3, h4, hn⟩
  · have h2 := K.issue.ev.symm.trans D.ev
    simp only [Event.own.injEq, Prod.mk.injEq, Ev.issue.injEq] at h2
    obtain ⟨rfl, ⟨-, rfl⟩, -, rfl⟩ := h2
    obtain rfl : x' = x := by
      obtain ⟨⟨_, s1⟩, -⟩ := K.issue
      rcases x'.toEntry.tri x.toEntry with h | h | h
      · exact absurd ((W.lt_iff s1.came hs.came).2 h) (Nat.lt_irrefl _)
      · exact (W.one s1.came hs.came h).2
      · exact absurd ((W.lt_iff hs.came s1.came).2 h) (Nat.lt_irrefl _)
    refine ⟨e, j', he, ?_⟩
    obtain rfl : b = ⟨fp1, .read s o v⟩ := by
      have hw := K.writes; have hf := K.fp; have hr := K.read
      obtain ⟨fp2, op2⟩ := b
      simp only at hf hw hr; subst hf
      cases op2 with
      | read s2 o2 v2 => have := hr _ _ _ rfl; simp only [Op.read.injEq] at this; obtain ⟨rfl, rfl, rfl⟩ := this; rfl
      | write => cases hw
      | copy => cases hw
      | rmw => cases hw
    exact K
  · exfalso
    have h2 := h3.symm.trans D.ev
    simp only [Event.own.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := h2
    obtain rfl := Option.some.inj (h4.symm.trans hs.rec_)
    exact hn ⟨_, hs⟩
theorem unit_write (D : Doo t x i 0 (.issue op) i0) (hs : Seen k q runs P ts F' t i x rc) (h0 : rc.own[0]? = some [.issue op]) {s : Strength Wr} {v : Nat} (hb : (rc.unit[0]?).bind (·[j]?) = some ⟨fp, .write s v⟩) : ∃ e, H.ev e = .unit i0 ⟨fp, .write s v⟩ := by
  obtain ⟨e, ⟨fp1, op1⟩, he, hfp, -, h1, -⟩ := W.V.units D.ev hs.rec_ h0 hb
  simp only at hfp; subst hfp
  have h1 := h1 _ _ rfl
  simp only at h1; subst h1
  exact ⟨e, he⟩

/-- **A product's events**: its two reads, the third if it adds, and its write. -/
theorem prod_ev (hX : (k.prog d).Executes runs H) (hs : Seen k q runs P ts F' t i x rc) (h0 : rc.own[0]? = some [.issue op]) {a0 : Nat} {FA FB : Fp} {tm ac : Bool} {U : List (Access Loc Nat .unit)} (hu : rc.unit[0]? = some U) (hU : Product t.1 a0 FA FB tm ac U) :
    ∃ i0 eA eB w jA jB vA vB N, Doo t x i 0 (.issue op) i0 ∧ Work k q runs P ts F' H t x i jA op ⟨FA, .read .weak (.feed (if tm then .tmem else .src)) vA⟩ ⟨FA, .read .weak (.feed (if tm then .tmem else .src)) vA⟩ i0 eA ∧ Work k q runs P ts F' H t x i jB op ⟨FB, .read .weak (.feed .src) vB⟩ ⟨FB, .read .weak (.feed .src) vB⟩ i0 eB ∧
      H.ev w = .unit i0 ⟨plate t.1 a0, .write .weak N⟩ ∧ ∃ vC, (ac = true → ∃ eC, H.ev eC = .unit i0 ⟨plate t.1 a0, .read .weak (.feed .acc) vC⟩) ∧
      ∀ NA NB NC, vA = .num NA → vB = .num NB → (ac = true → vC = .num NC) → ∀ r < 128, ∀ m < 128, Dots (fun f => cut 16 NA (16 * r + f)) (fun f => cut 16 NB (16 * m + f)) (if ac then cut 32 NC (128 * r + m) else 0) (cut 32 N (128 * r + m)) := by
  obtain ⟨i0, D⟩ := issue_ev hX hs h0
  obtain ⟨vA, vB, vC, ws, F, hF, hUe, hl, ho⟩ := hU
  have g {j : Nat} {b : Access Loc Nat .unit} (h : U[j]? = some b) : (rc.unit[0]?).bind (·[j]?) = some b := by rw [hu]; exact h
  obtain ⟨eA, jA, -, hA⟩ := W.unit_read D hs h0 (g (j := 0) (by rw [hUe]; rfl))
  obtain ⟨eB, jB, -, hB⟩ := W.unit_read D hs h0 (g (j := 1) (by rw [hUe]; rfl))
  obtain ⟨w, hw⟩ := W.unit_write D hs h0 (g (j := if ac then 3 else 2) (by rw [hUe]; cases ac <;> rfl))
  refine ⟨i0, eA, eB, w, jA, jB, vA, vB, _, D, hA, hB, hw, vC, fun hac => ?_, fun NA NB NC h1 h2 h3 r hr m hm => ?_⟩
  · subst hac
    obtain ⟨eC, -, hC, -⟩ := W.unit_read D hs h0 (g (j := 2) (by rw [hUe]; rfl))
    exact ⟨eC, hC⟩
  · subst h1 h2
    refine product_dots hF hl ?_ hr hm
    cases ac with
    | false => exact ho
    | true => rw [h3 rfl] at ho; exact ho

/-- What a read gets of its cells. -/
theorem got (hr : H.Reads e) (hall : ∀ l ∈ H.fp e, ∃ c r p v, l = .cell c r p ∧ ∀ w, H.rf w l e → Leaves_ H w c r p v) :
    ∃ M, H.rv e = .num M ∧ M < 2 ^ (32 * (H.fp e).length) ∧ ∀ (i c r p v : Nat), (H.fp e)[i]? = some (.cell c r p) → (∀ w, H.rf w (.cell c r p) e → Leaves_ H w c r p v) → cut 32 M i = v := by
  have hsp {c r p : Nat} : (H.space (.cell c r p)).bits = 32 := by rw [(W.space_ _).1]; rfl
  rcases W.ha.wf.rv_wf e hr with ⟨h3, w', l', hrf', hv⟩ | ⟨⟨M, hM, hlt⟩, hp⟩
  · obtain ⟨-, -, -, h4⟩ := W.ha.wf.rf_wf _ _ _ hrf'
    obtain ⟨_, _, _, _, rfl, h5⟩ := hall l' h4
    obtain ⟨N, _, h6, -⟩ := h5 _ hrf'
    rw [hv, h6] at h3; cases h3
  · refine ⟨M, hM, ?_, fun i c r p v hi hl => ?_⟩
    · have : ((H.fp e).map fun l => (H.space l).bits).sum = 32 * (H.fp e).length := by
        generalize H.fp e = L at hall
        clear hlt hp
        induction L with
        | nil => rfl
        | cons l L ih =>
          obtain ⟨_, _, _, _, rfl, -⟩ := hall l (.head _)
          rw [List.map_cons, List.sum_cons, ih fun l hl => hall l (.tail _ hl), hsp, List.length_cons]; omega
      rw [← this]; exact hlt
    · obtain ⟨w, hrf⟩ := W.ha.wf.rf_total e _ hr (List.mem_of_getElem? hi)
      obtain ⟨N, i', h1, h2, rfl⟩ := hl w hrf
      have := (hp w _ hrf).2 i i' (cut 32 N i') hi h2 (by rw [hsp, h1]; rfl)
      rw [hsp, hM] at this
      exact Option.some.inj this
end Play
end Lachesis.FA4Causal

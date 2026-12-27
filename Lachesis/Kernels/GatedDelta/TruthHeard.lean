import Kernels.GatedDelta.TruthArrive

/-! # A wait that is answered at the first barrier has heard every thread of it -/

namespace Lachesis.GatedDelta
open Front Flow Warp Exec

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded}

namespace History
variable {H : History k d} {t u : Thread k} {n i j : Nat} {r s : Rec}

/-- A barrier's third stage is one event. -/
theorem lone (hi : i < (H.runs t).length) {x : Bar} (hm : ((H.st t i).pc, x) ∈ barLines) {q : Nat} {z} (h : ownAt H.runs t i 2 q = some z) : q = 0 := by
  obtain ⟨w, hrec⟩ := cta_form (List.getElem?_eq_getElem hi) (bar_lines1 _ hm)
  rw [own_at (List.getElem?_eq_getElem hi), hrec] at h
  unfold Tree.meetRecord at h
  split at h
  · rcases q with _ | q
    · rfl
    · simp [Tree.met, barEvs] at h
  · simp at h

/-- **What an answered wait has heard.** -/
theorem bar_heard {b : H.E} {v v' : Val} (hb : H.X.ev b = .own t (t, i) 3 (waiting t.1 .alloc v v')) (hc : u.1 = t.1) (hw : wp u ≤ 8 ∨ wp u = 10) :
    ∃ (j : Nat) (a : H.E) (w : Val), j < (H.runs u).length ∧ H.Past u j ∧ ((H.st u j).pc, Bar.alloc) ∈ barLines ∧ H.X.ev a = .own u (u, j) 2 (arrival t.1 .alloc w) ∧ H.X.Sync a b := by
  classical
  let l : Loc := .bar t.1 (1 : Fin 16)
  have who : ∀ e, ¬H.X.IsInit e → H.X.In e l → ∃ (t' : Thread k) (i : Nat) (v v' : Val), i < (H.runs t').length ∧ H.Past t' i ∧ ((H.st t' i).pc, Bar.alloc) ∈ barLines ∧ t'.1 = t.1 ∧
      ownAt H.runs t' i 2 0 = some (arrival t.1 .alloc v) ∧ (H.X.ev e = .own t' (t', i) 2 (arrival t.1 .alloc v) ∨ H.X.ev e = .own t' (t', i) 3 (waiting t.1 .alloc v v')) := by
    intro e hi hl
    obtain ⟨t', i, x, v, v', h1, h2, h3, h4, h5, h6, h7⟩ := on_bar hi hl
    obtain rfl : x = .alloc := by cases x <;> simp [Bar.id] at h5 ⊢
    exact ⟨t', i, v, v', h1, h2, h3, Fin.ext h4, h6, h7⟩
  have fin : Set.Finite {a | ¬H.X.IsInit a ∧ H.X.Writes a ∧ H.X.In a l} := by
    refine (H.graph.finite_own (Q := fun a => ¬H.X.IsInit a ∧ H.X.Writes a ∧ H.X.In a l) fun a h => ?_)
    obtain ⟨t', i, v, v', -, -, -, -, -, h | h⟩ := who a h.1 h.2.2 <;> exact ⟨_, _, _, _, h⟩
  let A : Finset H.E := fin.toFinset
  have hA : ∀ a, a ∈ A ↔ ¬H.X.IsInit a ∧ H.X.Writes a ∧ H.X.In a l := fun a => by simp [A]
  have hwho : ∀ a ∈ A, ∃ (t' : Thread k) (i : Nat) (v : Val), i < (H.runs t').length ∧ H.Past t' i ∧ ((H.st t' i).pc, Bar.alloc) ∈ barLines ∧ t'.1 = t.1 ∧ H.X.ev a = .own t' (t', i) 2 (arrival t.1 .alloc v) := by
    intro a ha
    obtain ⟨h1, h2, h3⟩ := (hA a).1 ha
    obtain ⟨t', i, v, v', g1, g2, g3, g4, -, h | h⟩ := who a h1 h3
    · exact ⟨t', i, v, g1, g2, g3, g4, h⟩
    · simp [Exec.Writes, acc?, h, Op.writes] at h2
  have hone : ∀ e l', H.X.In e l → H.X.In e l' → l' = l := fun e l' hl hl' => by
    by_cases hi : H.X.IsInit e
    · obtain ⟨l0, v, he⟩ := hi
      simp only [Exec.In, Exec.fp, he, List.mem_singleton] at hl hl'; rw [hl', hl]
    · obtain ⟨t', i, v, v', -, -, -, -, -, h | h⟩ := who e hi hl <;> (simp only [Exec.In, Exec.fp, h] at hl'; exact List.mem_singleton.1 hl')
  have hinit : ∀ w, H.X.IsInit w → H.X.In w l → H.X.wv w = .bar ⟨[], 0, (0, none), 0⟩ := fun w hw hl => by
    obtain ⟨l0, v, he⟩ := id hw
    obtain rfl : l = l0 := by simpa [Exec.In, Exec.fp, he] using hl
    rw [Exec.wv, he, H.graph.initial_value he]; rfl
  have hwA : ∀ w, H.X.Writes w → H.X.In w l → H.X.IsInit w ∨ w ∈ A := fun w hw hl => (em (H.X.IsInit w)).imp_right fun hi => (hA w).2 ⟨hi, hw, hl⟩
  have harr : ∀ a ∈ A, ∃ t r k s u, H.X.ev a = .own t r k (.acc ⟨[l], .rmw s (.bar (320, none) 0 320 1) none u⟩) := fun a ha => by
    obtain ⟨t', i, v, -, -, -, -, h⟩ := hwho a ha; exact ⟨_, _, _, _, _, h⟩
  let P := (Finset.range 384).filter fun p => p / 32 ≤ 8 ∨ p / 32 = 10
  have hP : P.card = 320 := by decide +kernel
  haveI : Nonempty (Thread k) := ⟨t⟩
  haveI : Nonempty Val := ⟨v⟩
  choose! U I V h1 h2 h3 h4 h5 using hwho
  have hmaps : ∀ a ∈ A, (U a).2.val ∈ P := fun a ha => by
    have := at_gate (h1 a ha).le (h2 a ha) le_rfl (h3 a ha)
    have := H.setup.tid (U a)
    have hd : wp (U a) = (U a).2.val / 32 := rfl
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 this, by omega⟩
  have hinj : Set.InjOn (fun a => (U a).2.val) A := fun a ha a' ha' h => by
    have hU : U a = U a' := Prod.ext ((h4 a ha).trans (h4 a' ha').symm) (Fin.ext h)
    have g1 := h1 a ha; have g2 := h2 a ha; have g3 := h3 a ha; have g5 := h5 a ha
    rw [hU] at g1 g2 g3 g5
    rw [gate_once g1 (h1 a' ha') g2 (h2 a' ha') g3 (h3 a' ha')] at g5
    exact same_ev g5 (h5 a' ha') fun j j' z z' e1 e2 => (lone (h1 a' ha') (h3 a' ha') e1).trans (lone (h1 a' ha') (h3 a' ha') e2).symm
  have hle : A.card ≤ 320 := hP ▸ Finset.card_le_card_of_injOn _ hmaps hinj
  have hsum : ∑ b ∈ A, 1 ≤ 320 := by simpa using hle
  -- the wait is for the first phase
  obtain ⟨_, _, e0, h6⟩ := H.own hb
  cases e0
  obtain ⟨t', i', v1, v2, g1, g2, g3, g4, g5, g6⟩ := who b (not_init_own hb) (by simp [Exec.In, Exec.fp, hb, Ev.fp, l, Bar.id])
  obtain ⟨rfl, rfl, hph0⟩ : t' = t ∧ i' = i ∧ v1.phase = v.phase := by
    rcases g6 with h | h <;> rw [hb] at h
    · simp at h
    · simp at h; exact ⟨h.1.symm, h.2.1.2.symm, h.2.2.1.symm⟩
  obtain ⟨a0, ha0⟩ := H.earlier hb (.inr ⟨rfl, show 2 < 3 by omega⟩) g5
  have ha0A : a0 ∈ A := (hA a0).2 ⟨not_init_own ha0, by simp [Exec.Writes, acc?, ha0, Op.writes], by simp [Exec.In, Exec.fp, ha0, Ev.fp, l, Bar.id]⟩
  have hph := bar_phase H.ok hone hwA harr hinit hsum (fun _ _ => Nat.one_pos) a0 ha0A
  have hph : v.phase = 0 := by rw [← hph0]; simpa [Exec.rv, acc?, ha0, Op.rv?] using hph
  unfold waiting at hb
  rw [hph] at hb
  have hobs := bar_obs H.ok hone hwA harr hinit hsum (fun _ _ => Nat.one_pos) hb
  have hcard : 320 ≤ A.card := by
    have hrd : H.X.Reads b := by simp [Exec.Reads, acc?, hb, Op.reads]
    have hbl : H.X.In b l := by simp [Exec.In, Exec.fp, Ev.fp, hb, l, Bar.id]
    have hans := H.ok.blocks_answers hb (by simp [Op.blocks])
    have hrv0 : H.X.rv b = v' := by simp [Exec.rv, hb, Op.rv?, acc?]
    obtain ⟨w, hrf⟩ := H.ok.wf.rf_total b _ hrd hbl
    obtain ⟨hww, -, hlw, -⟩ := H.ok.wf.rf_wf w _ b hrf
    rcases hwA w hww hlw with hwi | hw
    · have hrv := H.ok.rv_one hone hrf (by simp [hinit w hwi hlw, Val.obj])
      rw [hrv0, hinit w hwi hlw] at hrv
      rw [hrv] at hans; simp [Op.answers, Cond.eval, BarState.phase] at hans
    · obtain ⟨c, hc, hc'⟩ := bar_state H.ok hone hwA harr hinit hsum (fun _ _ => Nat.one_pos) w hw
      have hwn : w ∉ A.filter (H.X.co · w) := fun hm' => H.ok.wf.co_irrefl w (Finset.mem_filter.1 hm').2
      have h9 := Finset.card_le_card (Finset.insert_subset hw (Finset.filter_subset (H.X.co · w) A))
      rw [Finset.card_insert_of_notMem hwn] at h9
      by_contra hlt
      have hwv : H.X.wv w = ((Upd.bar (320, none) 0 320 1).eval (H.X.rv w)).getD (H.X.rv w) := by
        obtain ⟨t, r, k, s, u, he⟩ := harr w hw
        simp [Exec.wv, Exec.rv, he, Op.rv?, acc?]
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_one] at hc hc'
      have : ∃ s, H.X.wv w = .bar ⟨[], s, (320, none), 0⟩ := by
        rw [hwv, hc]
        rcases hc' with rfl | h0
        · refine ⟨(A.filter (H.X.co · w)).card + 1, ?_⟩
          simp [Upd.eval, BarState.arrive]; omega
        · rw [h0]; exact ⟨1, by simp [Upd.eval, BarState.arrive]⟩
      obtain ⟨s, h10⟩ := this
      have hrv := H.ok.rv_one hone hrf (by simp [h10, Val.obj])
      rw [hrv0, h10] at hrv
      rw [hrv] at hans; simp [Op.answers, Cond.eval, BarState.phase] at hans
  have hu : u.2.val ∈ A.image fun a => (U a).2.val := by
    rw [Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hmaps) (by rw [Finset.card_image_of_injOn hinj, hP]; exact hcard)]
    have := H.setup.tid u
    have hd : wp u = u.2.val / 32 := rfl
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 this, by omega⟩
  obtain ⟨a, ha, hua⟩ := Finset.mem_image.1 hu
  obtain rfl : U a = u := Prod.ext ((h4 a ha).trans hc.symm) (Fin.ext hua)
  have hev := h5 a ha
  have ms : H.X.MorallyStrong a b := .of_cta hev hb (by rw [H.graph.own_cta hev, H.graph.own_cta hb]; exact congrArg Fin.val hc) rfl rfl
  exact ⟨I a, a, V a, h1 a ha, h2 a ha, h3 a ha, hev, Sync.of_obs (.inr ⟨hobs a ha, ms⟩) (by simp [Exec.rel, acc?, hev, Op.rel]) (heads_own hb rfl (by simp [Op.query])) (by simp [Exec.acq, acc?, hb, Op.acq]) ms (by rintro rfl; rw [hev] at hb; cases hb)⟩

end History
end Lachesis.GatedDelta

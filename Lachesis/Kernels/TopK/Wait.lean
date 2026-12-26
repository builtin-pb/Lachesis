import Kernels.TopK.Atoms

/-! # What a wait would be told by the last writes -/

namespace Lachesis.TopK
open Front Exec Phased World Classical

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}

def Act.isPoll : Act → Bool | .poll .. => true | _ => false

/-- Only meetings and waits at an mbarrier wait. -/
theorem Did.no_wait {e : Env Reg Loc} {m c : Nat} {a : Act} {ans : List Nat} {r : Rec} (hd : Did e m c a ans r) (h1 : a.meets = 0) (h2 : a.isPoll = false) {k' j : Nat} {fp : Fp} {s : Strength Lachesis.Rd} {q : Cond} {v : Val} :
    (r.own[k']?).bind (·[j]?) ≠ some (.acc ⟨fp, .read s (.wait q) v⟩) := by
  intro hx
  cases hd with
  | ld | st =>
    rcases k' with _ | k'
    · simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, Option.map_eq_some_iff] at hx
      obtain ⟨_, _, h⟩ := hx; simp at h
    · simp at hx
  | coll | bar | arr | await => simp [Act.meets] at h1
  | poll | pollNot => simp [Act.isPoll] at h2
  | pick | mapa => simp at hx
  | _ => rcases k' with _ | k' <;> rcases j with _ | j <;> simp [failRec, tileRec] at hx

namespace World
variable (W : World k d T0 runs G n)
include W

/-- **A warp's meeting that every lane has come to answers.** -/
theorem meet_answers {t : Thread k} {m : Nat}
    (hall : ∀ q : Fin 32, ∃ a i v', G.ev a = .own (mate W.set t q) (mate W.set t q, i) 0 (.acc ⟨[.meet t.1 (t.2.val / 32) full m], .rmw .weak .rendezvousArrive none v'⟩)) :
    ¬∀ z : Val, z.obj = true → (∀ w, ∀ l ∈ ([.meet t.1 (t.2.val / 32) full m] : Fp), LastAt G l w → G.wv w = z) → (Cond.reached 32).eval z ≠ some true := by
  intro hno
  set l := Loc.meet t.1 (t.2.val / 32) full m
  have hC := Warp.meet_counted (.unpaired W.set.dec.paired) W.later W.up t.1 (t.2.val / 32) full m
  obtain ⟨A, hA⟩ : ∃ A : Finset E, ∀ a, a ∈ A ↔ G.Arrival l a :=
    ⟨(W.up.finite_own (Q := G.Arrival l) fun a ⟨th, r, k, s, u, he⟩ => ⟨th, r, k, _, he⟩).toFinset, fun _ => by simp⟩
  choose a ha using hall
  have ha' : ∀ q, G.Arrival l (a q) := fun q => by
    obtain ⟨i, v', h⟩ := ha q; exact ⟨_, _, _, _, _, h⟩
  have hinj : Function.Injective a := fun q q' h => by
    have h1 : G.thOf (a q) = some (mate W.set t q) := by obtain ⟨i, v', h⟩ := ha q; simp [Exec.thOf, h]
    have h2 : G.thOf (a q') = some (mate W.set t q') := by obtain ⟨i, v', h⟩ := ha q'; simp [Exec.thOf, h]
    rw [h, h2] at h1
    have := congrArg (fun t : Thread k => t.2.val) (Option.some.inj h1)
    simp only [mate] at this
    exact Fin.ext (by omega)
  have hcard : 32 ≤ A.card := by
    have : (Finset.univ.image a).card = 32 := by rw [Finset.card_image_of_injective _ hinj]; simp
    rw [← this]; exact Finset.card_le_card fun x hx => by obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx; exact (hA _).2 (ha' q)
  have hcnt := bar_count (A := A) W.adm (fun e l' h1 h2 => hC.one h1 h2) (fun w hw hl => (hC.writes hw hl).imp_right (hA w).2) (fun a ha => (hA a).1 ha) hC.init
  have hev : ∀ x ∈ A, G.Writes x ∧ G.In x l := fun x hx => by
    obtain ⟨_, _, _, _, _, he⟩ := (hA x).1 hx
    exact ⟨by simp [Exec.Writes, Exec.acc?, he, Op.writes], by simp only [Exec.In, Exec.fp, he, Ev.fp]; exact List.mem_singleton_self l⟩
  refine hno (.arrived A.card) rfl (fun w l' hl' hlast => ?_) (by simp [Cond.eval, hcard])
  obtain rfl : l' = l := by simpa using hl'
  obtain ⟨h1, h2, h3⟩ := hlast
  rcases hC.writes h1 h2 with hi | hw'
  · exfalso
    obtain ⟨g1, g2⟩ := hev (a 0) ((hA _).2 (ha' 0))
    exact h3 _ g1 g2 (W.adm.wf.co_init w _ hi g1 ⟨l, h2, g2⟩ (by rintro rfl; obtain ⟨_, _, _, _, _, he⟩ := ha' 0; exact not_init_own he hi))
  · have hwA := (hA w).2 hw'
    rw [hcnt w hwA]
    have hf : A.filter (G.co · w) = A.erase w := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hco⟩; exact ⟨fun e => by subst e; exact W.adm.wf.co_irrefl _ hco, hx⟩
      · rintro ⟨hne, hx⟩
        obtain ⟨g1, g2⟩ := hev x hx
        exact ⟨hx, (W.adm.wf.co_total x w g1 h1 ⟨l, g2, h2⟩ hne).resolve_right (h3 x g1 g2)⟩
    rw [hf, Finset.card_erase_of_mem hwA]
    have := Finset.card_pos.2 ⟨w, hwA⟩
    congr 1; omega

theorem last_one {l : Loc} {w w' : E} (h : LastAt G l w) (h' : LastAt G l w') : w = w' := by
  by_contra hne
  rcases W.adm.wf.co_total w w' h.1 h'.1 ⟨l, h.2.1, h'.2.1⟩ hne with h1 | h1
  · exact h.2.2 _ h'.1 h'.2.1 h1
  · exact h'.2.2 _ h.1 h.2.1 h1

/-- **A barrier that every thread of the block has come to answers.** -/
theorem bar_answers {c : Nat} (hc : c < k.nctas) {b : Nat} (hall : ∀ t : Thread k, t.1.val = c → ∃ a, G.Arrives (.bar c 0) 0 1024 1 t a ∧ ridx runs G a = b) :
    ¬∀ z : Val, z.obj = true → (∀ w, ∀ l ∈ ([.bar c 0] : Fp), LastAt G l w → G.wv w = z) → (Cond.past b).eval z ≠ some true := by
  intro hno
  have bw := W.bar_word c hc
  by_cases h : ∃ L, LastAt G (.bar c 0) L
  · obtain ⟨L, hL⟩ := h
    obtain ⟨s, hs, -⟩ := bw.wv_bar W.adm hL.1 hL.2.1
    have := bw.last W.adm (p := b) (fun t ht => hall t (by rw [← W.cta]; exact ht)) (t0 := (⟨c, hc⟩, ⟨0, by rw [W.set.nthreads]; decide⟩)) (W.cta _) hL.1 hL.2.1 hL.2.2
    refine hno (.bar s) rfl (fun w l hl hw => ?_) ?_
    · obtain rfl : l = .bar c 0 := by simpa using hl
      rw [W.last_one hw hL, hs]
    · rw [hs] at this; simpa [Cond.eval, Val.phase] using this
  · refine hno (.bar ⟨List.replicate (b + 1) 0, 0, (0, none), 0⟩) rfl (fun w l hl hw => ?_) (by simp [Cond.eval, BarState.phase])
    obtain rfl : l = .bar c 0 := by simpa using hl
    exact (h ⟨w, hw⟩).elim

/-- **A round of a cluster's barrier that every thread of the cluster has come to answers.** -/
theorem round_answers {c m : Nat} {N : Nat} (hall : ∃ A : Finset E, (∀ a ∈ A, G.Arrival (.cround c m) a) ∧ N ≤ A.card) (hN : 0 < N) :
    ¬∀ z : Val, z.obj = true → (∀ w, ∀ l ∈ ([.cround c m] : Fp), LastAt G l w → G.wv w = z) → (Cond.reached N).eval z ≠ some true := by
  intro hno
  set l := Loc.cround c m
  have hC := W.round_counted c m
  obtain ⟨A, hA⟩ : ∃ A : Finset E, ∀ a, a ∈ A ↔ G.Arrival l a :=
    ⟨(W.up.finite_own (Q := G.Arrival l) fun a ⟨th, r, k, s, u, he⟩ => ⟨th, r, k, _, he⟩).toFinset, fun _ => by simp⟩
  obtain ⟨B, hB, hBc⟩ := hall
  have hcard : N ≤ A.card := hBc.trans (Finset.card_le_card fun x hx => (hA x).2 (hB x hx))
  have hcnt := bar_count (A := A) W.adm (fun e l' h1 h2 => hC.one h1 h2) (fun w hw hl => (hC.writes hw hl).imp_right (hA w).2) (fun a ha => (hA a).1 ha) hC.init
  have hev : ∀ x ∈ A, G.Writes x ∧ G.In x l := fun x hx => by
    obtain ⟨_, _, _, _, _, he⟩ := (hA x).1 hx
    exact ⟨by simp [Exec.Writes, Exec.acc?, he, Op.writes], by simp only [Exec.In, Exec.fp, he, Ev.fp]; exact List.mem_singleton_self l⟩
  obtain ⟨x0, hx0⟩ := Finset.card_pos.1 (hN.trans_le hcard)
  refine hno (.arrived A.card) rfl (fun w l' hl' hlast => ?_) (by simp [Cond.eval, hcard])
  obtain rfl : l' = l := by simpa using hl'
  obtain ⟨h1, h2, h3⟩ := hlast
  rcases hC.writes h1 h2 with hi | hw'
  · exfalso
    obtain ⟨g1, g2⟩ := hev x0 hx0
    exact h3 _ g1 g2 (W.adm.wf.co_init w _ hi g1 ⟨l, h2, g2⟩ (by rintro rfl; obtain ⟨_, _, _, _, _, he⟩ := (hA _).1 hx0; exact not_init_own he hi))
  · have hwA := (hA w).2 hw'
    rw [hcnt w hwA]
    have hf : A.filter (G.co · w) = A.erase w := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hco⟩; exact ⟨fun e => by subst e; exact W.adm.wf.co_irrefl _ hco, hx⟩
      · rintro ⟨hne, hx⟩
        obtain ⟨g1, g2⟩ := hev x hx
        exact ⟨hx, (W.adm.wf.co_total x w g1 h1 ⟨l, g2, h2⟩ hne).resolve_right (h3 x g1 g2)⟩
    rw [hf, Finset.card_erase_of_mem hwA]
    have := Finset.card_pos.2 ⟨w, hwA⟩
    congr 1; omega
end World
end Lachesis.TopK

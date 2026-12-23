import Proofs.Snapshot.Sampling.Lockstep.View

/-! # The barrier orders an execution's accesses by round -/
namespace Lachesis.Lockstep.View
open Front Project Exec Phased
variable {ℓ : KLaunch} {d : KDecoded} (v : View ℓ d) (plain : Plain d)
  {t u : Thread ℓ} {i j k : Nat} {e a b : v.E} {r : StepOut Loc} {x y : Ev Loc}

/-- The barrier's count and a thread's weight in it. -/
abbrev count (ℓ : KLaunch) : Nat := 32 * ((ℓ.nthreads + 31) / 32)
abbrev heavy (ℓ : KLaunch) (d : KDecoded) (t : Thread ℓ) : Nat := weight (ℓ.env d t.1 t.2)

include plain in
/-- An arrival is stage 2 of a barrier's record. -/
theorem arrival {q n w : Nat} {l : Loc} {c : Nat} (hl : l = .bar c 0) (ha : v.G.Arrives l q n w t a) : t.1 = c ∧
    ∃ i r, v.G.ev a = .own t (t, i) 2 (.acc ⟨[.bar t.1 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0
      (count ℓ) (heavy ℓ d t)) none (v.G.rv a)⟩) ∧ v.name a = .own t i 2 0 ∧ (v.rs t)[i]? = some r ∧ r.isBar = true := by
  subst hl
  obtain ⟨q', k, u, he⟩ := ha
  obtain ⟨hc, i, ins, u0, w0, u', w', rfl, hn, hr, ⟨rfl, hx⟩ | ⟨rfl, hx⟩⟩ := v.barrier plain he (c := c) (by simp [Ev.fp])
  · refine ⟨hc, i, _, ?_, hn, hr, rfl⟩
    have : v.G.rv a = u' := by simp only [Exec.rv, Exec.acc?, he, hx]; simp [Op.mapR]
    rw [this, he, hx]
  · simp at hx

include plain in
/-- **An event after a barrier's record, in its thread, finds its arrival and its wait.** -/
theorem crossed (he : v.G.ev e = .own t (t, i) k x) (lt : j < i) (hr : (v.rs t)[j]? = some r) (hb : r.isBar = true) :
    ∃ a b w, v.name a = .own t j 2 0 ∧ v.name b = .own t j 3 0 ∧
      v.G.ev a = .own t (t, j) 2 (.acc ⟨[.bar t.1 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0
        (count ℓ) (heavy ℓ d t)) none (v.G.rv a)⟩) ∧
      v.G.ev b = .own t (t, j) 3 (.acc ⟨[.bar t.1 0], .read (.strong .acquire .cta) (.wait (.past (v.G.rv a).phase)) w⟩) := by
  obtain ⟨ins, u0, w0, u, w, rfl, -⟩ := Shape.of_bar (v.shape plain hr) hb
  obtain ⟨b, hb, eb⟩ := v.index.acquire (q := 3) he lt hr rfl rfl rfl
  have arr : ownAt v.rs t j 2 0 = some (.acc ⟨[.bar t.1 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0
      (count ℓ) (heavy ℓ d t)) none u⟩) := by rw [ownAt, hr]; rfl
  obtain ⟨a, ea⟩ := v.index.part.earlier eb (by simp [Exec.obj, Exec.acc?, eb, Op.obj, Op.mapR, Cond.obj])
    (by simp [Exec.Reads, Exec.acc?, eb, Op.reads, Op.mapR]) (.inr ⟨rfl, by decide⟩) arr
  have hu : v.G.rv a = u := by simp only [Exec.rv, Exec.acc?, ea]; simp [Op.mapR]
  exact ⟨a, b, w, v.index.stage ea hr rfl, hb, by rw [hu]; exact ea, by rw [hu]; exact eb⟩

include plain in
theorem dull {q : Thread ℓ × Nat} (he : v.G.ev e = .own t q k x) : v.G.tcgen05 e = false := by
  obtain ⟨i, j, r, rfl, -, hr, hx⟩ := v.place he
  have sh := v.shape plain hr
  suffices ∀ st ∈ r.own, ∀ y ∈ st, (∀ c, y ≠ .issue c) ∧ y ≠ .asyncWait (.tc false) ∧ y ≠ .asyncWait (.tc true) ∧ y ≠ .fence .tcBefore ∧
      y ≠ .fence .tcAfter ∧ ∀ fp s u b w, y = .acc ⟨fp, .rmw s u b w⟩ → (u matches .alloc .. | .dealloc .. | .relinquish) = false by
    obtain ⟨st, hs, hj⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := this st (List.mem_of_getElem? hs) x (List.mem_of_getElem? hj)
    simp only [Exec.tcgen05, he]
    split <;> simp_all
    rename_i u _ _ _
    cases u <;> simp_all
  cases sh with
  | data hd =>
    simp only [List.mem_singleton, forall_eq]
    intro y hy
    cases hd y hy <;> simp
  | _ => simp [meetRec, barRec]

include plain in
theorem same_thread (ha : v.G.ev a = .own t (t, i) k x) {k' : Nat} (hb : v.G.ev b = .own t (t, j) k' y)
    (h : i < j ∨ i = j ∧ k < k') : v.G.CausalPo a b :=
  ⟨v.before ha hb h, by simp [Exec.allocator, v.dull plain ha], .inl ((v.dull plain ha).trans (v.dull plain hb).symm)⟩

include plain in
theorem rounds : v.G.Rounds (fun c => .bar c 0) (fun _ => 0) (fun _ => count ℓ) (heavy ℓ d) v.turn v.turn := by
  classical
  refine ⟨fun t0 => ⟨?_, ?_, ?_, ?_, ?_, fun t _ => weight_pos _, ?_⟩, ?_, ?_⟩
  · rintro w ⟨l, z, hw⟩ hl
    have : Loc.bar (v.G.cta t0) 0 = l := by simpa [Exec.In, Exec.fp, hw] using hl
    subst this
    rcases v.kinds plain w with ⟨l, h⟩ | ⟨_, _, _, _, h⟩ <;> rw [hw] at h <;> cases h
    simp [Exec.wv, hw, KLaunch.init, Loc.init, Exec.acc?]
  · intro e hl hi
    rcases v.kinds plain e with ⟨l, h⟩ | ⟨t, q, k, x, he⟩
    · exact absurd ⟨_, _, h⟩ hi
    obtain ⟨hc, i, ins, u0, w0, u, w, rfl, -, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
      v.barrier plain he (c := v.G.cta t0) (by simpa [Exec.In, Exec.fp, he] using hl)
    · exact ⟨t, by rw [v.cta t, hc], .inl ⟨_, _, _, by rw [← hc]; exact he⟩⟩
    · exact ⟨t, by rw [v.cta t, hc], .inr ⟨_, _, _, _, by rw [← hc]; exact he⟩⟩
  · refine ⟨∑ t, (v.rs t).length + 1, fun t a ha => ?_⟩
    obtain ⟨-, i, r, ea, -, hr, -⟩ := v.arrival plain rfl ha
    rw [v.turn_own ea]
    have h2 : rnd (v.rs t) i ≤ (v.rs t).length := (List.length_filter_le _ _).trans (by simp)
    have h3 := Finset.single_le_sum (f := fun t => (v.rs t).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    omega
  · intro t a a' ha ha' hι
    obtain ⟨-, i, r, ea, na, hr, hb⟩ := v.arrival plain rfl ha
    obtain ⟨-, i', r', ea', na', hr', hb'⟩ := v.arrival plain rfl ha'
    rw [v.turn_own ea, v.turn_own ea'] at hι
    obtain rfl := bar_unique hr hr' hb hb' hι
    exact v.index.inj (na.trans na'.symm)
  · intro t a ha hpos
    obtain ⟨hc, i, r, ea, na, hr, hb⟩ := v.arrival plain rfl ha
    rw [v.turn_own ea] at hpos ⊢
    obtain ⟨j, hj, r', hr', hb', hm⟩ := bar_of_lt (Nat.sub_lt hpos Nat.one_pos)
    obtain ⟨a', b, w, -, -, ea', eb⟩ := v.crossed plain ea hj hr' hb'
    exact ⟨a', b, ⟨_, _, _, by rw [← hc]; exact ea'⟩, by rw [v.turn_own ea']; omega, ⟨_, _, _, by rw [← hc]; exact eb⟩,
      v.before ea' eb (.inr ⟨rfl, by decide⟩), v.before eb ea (.inl hj)⟩
  · rw [v.cta, count, ← weight_sum (d := d) t0.1]
    have mem t := @Finset.mem_filter _ (v.G.cta · = (t0.1 : Nat)) (fun _ => Classical.propDecidable _) Finset.univ t
    refine Finset.sum_nbij' (fun t => t.2) (fun q => (t0.1, q)) (fun t _ => Finset.mem_univ _)
      (fun q _ => (mem _).2 ⟨Finset.mem_univ _, by rw [v.cta]⟩) (fun t ht => ?_) (fun q _ => rfl)
      (fun t ht => ?_)
    · rw [mem, v.cta] at ht; exact Prod.ext (Fin.ext ht.2.symm) rfl
    · rw [mem, v.cta] at ht; rw [heavy, ht.2]
  · intro x t q k y a hx mx off ha hι
    obtain ⟨-, i', r', ea, -, hr', hb'⟩ := v.arrival plain rfl ha
    obtain ⟨i, j, r, rfl, -, hr, hy⟩ := v.place hx
    rw [v.turn_own ea, v.turn_own hx] at hι
    refine v.same_thread plain hx ea ?_
    rcases Nat.lt_trichotomy i i' with h | rfl | h
    · exact .inl h
    · refine .inr ⟨rfl, ?_⟩
      by_contra! big
      obtain ⟨ins, u0, w0, u, w, rfl, -⟩ := Shape.of_bar (v.shape plain hr) (by rw [hr] at hr'; cases hr'; exact hb')
      apply off t
      rw [v.cta, Exec.In, Exec.fp, hx]
      rcases k with _ | _ | _ | _ | k <;> rcases j with _ | j <;> simp [barRec] at hy big ⊢ <;> subst hy <;>
        simp [Ev.fp, Warp.env_bar]
    · exact absurd hι (Nat.ne_of_lt (rnd_lt hr' hb' h))
  · intro y t q k z m hy my off hm
    obtain ⟨i, j, r, rfl, -, hr, -⟩ := v.place hy
    rw [v.turn_own hy] at hm
    obtain ⟨j', hj, r', hr', hb', rfl⟩ := bar_of_lt hm
    obtain ⟨a, b, w, -, -, ea, eb⟩ := v.crossed plain hy hj hr' hb'
    exact ⟨a, b, ⟨_, _, _, by rw [v.cta]; exact ea⟩, by rw [v.turn_own ea], ⟨_, _, _, by rw [v.cta]; exact eb⟩,
      v.same_thread plain eb hy (.inl hj)⟩

end Lachesis.Lockstep.View

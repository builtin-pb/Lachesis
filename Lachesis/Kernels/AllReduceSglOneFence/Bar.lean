import Kernels.AllReduceSglOneFence.Cell

/-! # Across a block's barrier

A sum's block meets twice, after its first wait (label `gate 0`) and after its rounds (`gate 1`). Whatever one of its threads does before a meeting comes, in base causality, before all that any does after it (`cross`), and is there if anything after it is (`beyond`); also where a run stopped short. -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow Exec

/-- The label of a block's meeting `m`. -/
def gate (m : Nat) : Nat := if m = 0 then 339 else far
theorem gate_eq {m : Nat} (hm : m < 2) : m = 0 ∧ gate m = 339 ∨ m = 1 ∧ gate m = far := by
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp [gate]

namespace Hist
open Host (base stop isSum Takes Arrives wordOf)
variable {S : Launches} {h : Hist S} {t u : S.Thread} {e e' : h.E} {a b k n m : Nat} {x y : Ev (Option Nat × Loc)}

/-- Two threads of one block of a sum. -/
def Block (t u : S.Thread) : Prop := isSum t ∧ u.1 = t.1 ∧ u.2.1.val = t.2.1.val

abbrev barrier (t : S.Thread) : Option Nat × Loc := (some t.1.val, .bar t.2.1.val 0)
theorem barrier_eq (t : S.Thread) : (S.prog.env t).bar 0 = barrier t := TopkMask.History.bar t 0

theorem Block.cta (b : Block t u) : h.X.cta u = (t.1.val, t.2.1.val) := by rw [Hist.cta]; exact Prod.ext (congrArg Fin.val b.2.1) b.2.2
theorem Block.isSum (b : Block t u) : isSum u := by have := b.1; unfold Host.isSum at *; rwa [b.2.1]

noncomputable def turn (h : Hist S) (e : h.E) : Nat := by classical exact if ∃ t k x, h.At e t 339 k x then 0 else 1
theorem At.turn (hm : m < 2) (he : h.At e t (gate m) k x) : h.turn e = m := by
  classical
  unfold Hist.turn
  rcases gate_eq hm with ⟨rfl, g⟩ | ⟨rfl, g⟩ <;> rw [g] at he
  · exact ite_eq_left ⟨_, _, _, he⟩
  · refine ite_eq_right ?_
    rintro ⟨u, n, y, he'⟩
    have := he.ev.symm.trans he'.ev
    obtain ⟨rfl, p, -⟩ := Event.own.inj this
    obtain ⟨r, m1, -⟩ := he'.act; obtain ⟨r', m2, -⟩ := he.act
    have := (h.prefix_ t).inc _ m1 _ m2 (show 339 < far by unfold far; decide)
    have e2 : h.pos t far = h.pos t 339 := congrArg Prod.snd p
    exact absurd this (by change ¬h.pos t 339 < h.pos t far; omega)

theorem gate_mem (s : isSum t) (hm : m < 2) (o) : ∃ pc, (gate m, bar (S.prog.env t) pc m (o (gate m))) ∈ h.script t o := by
  rcases gate_eq hm with ⟨rfl, g⟩ | ⟨rfl, g⟩ <;> rw [g]
  · exact ⟨52, Host.Line.mem _ _ (.bar0 s) (by decide +kernel)⟩
  · exact ⟨72, Host.Line.mem _ _ (.bar1 s) (by decide +kernel)⟩

/-- Thread `t`'s meeting `m` goes on, where it gets that far. -/
def Met (h : Hist S) (t : S.Thread) (m : Nat) : Prop := ∃ pc, (gate m, met (S.prog.env t) pc m (h.o t (gate m))) ∈ h.script t (h.o t)
noncomputable def arrival (h : Hist S) (t : S.Thread) (m : Nat) : Ev (Option Nat × Loc) := .acc ⟨[barrier t], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 512 1) none ((h.o t (gate m)).1.own 2)⟩
noncomputable def waiting (h : Hist S) (t : S.Thread) (m : Nat) : Ev (Option Nat × Loc) := .acc ⟨[barrier t], .read (.strong .acquire .cta) (.wait (.past ((h.o t (gate m)).1.own 2).phase)) ((h.o t (gate m)).1.own 3)⟩

/-- What the threads of a block do at its barrier. -/
theorem at_barrier (he : h.At e t a k x) {κ c : Nat} (hl : h.X.In e (some κ, .bar c 0)) :
    isSum t ∧ (some κ, Loc.bar c 0) = barrier t ∧ ∃ m < 2, a = gate m ∧ h.Met t m ∧ (k = 2 ∧ x = h.arrival t m ∨ k = 3 ∧ x = h.waiting t m) := by
  obtain ⟨r, m', st, hs, hx⟩ := he.script
  have hs' := List.mem_of_getElem? hs
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone (some κ, .bar c 0) := inferInstance
  rw [In, fp_own he.ev] at hl
  have hl := lone.mem.1 hl
  have nm : ∀ {p i w off}, (some κ, Loc.bar c 0) ∉ mem p i w off := by simp [mem]
  have np : ∀ {n w off}, (some κ, Loc.bar c 0) ∉ par t.1 n w off := by simp [par]
  have mt : (S.prog.env t).meet full = fun n => (some t.1.val, .meet t.2.1.val (t.2.2.val / 32) full n) := funext fun n => TopkMask.History.meet _ _ _
  have one' : ∀ {pc m w} {st : List (Ev (Option Nat × Loc))}, agrees pc w = true → (bar (S.prog.env t) pc m w).own[k]? = some st → x ∈ st → (some κ, Loc.bar c 0) ∈ x.fp → (some κ, Loc.bar c 0) = barrier t ∧
      (k = 2 ∧ x = .acc ⟨[barrier t], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 512 1) none (w.1.own 2)⟩ ∨ k = 3 ∧ x = .acc ⟨[barrier t], .read (.strong .acquire .cta) (.wait (.past (w.1.own 2).phase)) (w.1.own 3)⟩) := by
    intro pc m w st ag hs hx hl
    unfold bar at hs; rw [ite_eq_left ag] at hs
    rcases k with _ | _ | _ | _ | k <;> simp [met, syncEvs, meetEv, barEvs] at hs <;> subst st <;> simp at hx <;> (try casesm* _ ∨ _) <;> subst x <;>
      simp [Ev.fp, mt, barrier_eq] at hl
    all_goals obtain ⟨rfl, rfl⟩ := hl; simp [barrier_eq]
  have off : ∀ {pc m w}, ¬agrees pc w = true → (bar (S.prog.env t) pc m w).own[k]? = some st → False := by
    intro pc m w ag hs
    unfold bar at hs; rw [ite_eq_right ag] at hs
    rcases k with _ | _ | k <;> simp [unmet] at hs <;> subst st <;> simp at hx <;> subst x <;> simp [Ev.fp, mt] at hl
  cases h.toHost.line t m' with
  | bar0 s =>
    by_cases ag : agrees 52 (h.o t 339) = true
    · obtain ⟨e1, e2⟩ := one' ag hs hx hl
      refine ⟨s, e1, 0, by decide, rfl, ⟨52, ?_⟩, e2⟩
      have := m'; unfold bar at this; rwa [ite_eq_left ag] at this
    · exact (off ag hs).elim
  | bar1 s =>
    by_cases ag : agrees 72 (h.o t far) = true
    · obtain ⟨e1, e2⟩ := one' ag hs hx hl
      refine ⟨s, e1, 1, by decide, rfl, ⟨72, ?_⟩, e2⟩
      have := m'; unfold bar at this; rwa [ite_eq_left ag] at this
    · exact (off ag hs).elim
  | gather | scatter | fetch | put =>
    exfalso
    obtain rfl := List.mem_singleton.1 hs'
    obtain ⟨p, hj, rfl⟩ := List.mem_map.1 hx
    first
      | exact nm hl
      | (obtain ⟨⟨l, j⟩, n⟩ := p; have hj := List.fst_mem_of_mem_zipIdx hj; simp only [tiles, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hj; obtain ⟨_, -, _, -, rfl, -⟩ := hj; exact nm hl)
      | (obtain ⟨l, j⟩ := p; simp only [tiles, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hj; obtain ⟨_, -, _, -, rfl, -⟩ := hj; exact nm hl)
  | _ =>
    exfalso
    simp [one, letGo, arg, arrive, take, add, look, wordOf, word] at hs'; (try casesm* _ ∨ _) <;> subst st <;> simp at hx <;> subst x <;> simp [Ev.fp, nm, np] at hl

theorem met_own (hm : h.Met t m) : ∃ r, (gate m, r) ∈ h.script t (h.o t) ∧ r.own[2]? = some [h.arrival t m] ∧ r.own[3]? = some [h.waiting t m] := by
  obtain ⟨pc, hm⟩ := hm
  exact ⟨_, hm, by simp [met, syncEvs, barEvs, arrival, barrier_eq], by simp [met, syncEvs, barEvs, waiting, barrier_eq]⟩

/-- A thread that goes on past a meeting has met. -/
theorem went (he : h.At e t b k x) (s : isSum t) (hm : m < 2) (lt : gate m < b) : h.Met t m := by
  obtain ⟨pc, hb⟩ := gate_mem (h := h) s hm (h.o t)
  obtain ⟨r, hr, -⟩ := he.act
  have ac := acts_down hr lt hb
  refine ⟨pc, ?_⟩
  by_cases ag : agrees pc (h.o t (gate m)) = true
  · unfold bar at hb; rwa [ite_eq_left ag] at hb
  · have := (h.prefix_ t).last _ ac (by unfold bar; rw [ite_eq_right ag]; rfl) _ hr
    simp only at this; omega

theorem gate_nodup (s : isSum t) (hm : m < 2) (hk : k = 2 ∨ k = 3) : ∀ r, (gate m, r) ∈ h.script t (h.o t) → ∀ st, r.own[k]? = some st → st.Nodup := by
  intro r hr st hs
  obtain ⟨pc, hb⟩ := gate_mem (h := h) s hm (h.o t)
  obtain rfl := unique hr hb
  unfold bar at hs
  split at hs <;> rcases hk with rfl | rfl <;> simp [met, unmet, syncEvs, barEvs] at hs <;> subst st <;> simp

theorem arrives_of {e : h.E} (he : h.At e u (gate m) 2 (h.arrival u m)) (b : Block t u) : h.X.Arrives (barrier t) 0 512 1 u e := by
  exact ⟨_, _, (h.o u (gate m)).1.own 2, by rw [he.ev, arrival, show barrier u = barrier t by simp [barrier, b.2.1, b.2.2]]⟩

/-- An arrival at the barrier is a meeting's. -/
theorem of_arrives {e : h.E} {w : Nat} (ha : h.X.Arrives (barrier t) 0 512 w u e) : Block t u ∧ ∃ m < 2, h.Met u m ∧ h.At e u (gate m) 2 (h.arrival u m) := by
  obtain ⟨q, k, v, he⟩ := ha
  obtain ⟨a, ha⟩ := at_of he
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone (barrier t) := by unfold barrier; infer_instance
  obtain ⟨s, eq, m, hm, rfl, met_, ⟨rfl, e2⟩ | ⟨-, e2⟩⟩ := at_barrier ha (κ := t.1) (c := t.2.1) (by rw [In, fp_own he]; exact lone.mem.2 (.head _))
  · obtain ⟨e3, e4⟩ := Prod.mk.inj eq
    have e3 := Fin.ext (Option.some.inj e3)
    exact ⟨⟨by unfold Host.isSum; rw [e3]; exact s, e3.symm, (Loc.bar.inj e4).1.symm⟩, m, hm, met_, e2 ▸ ha⟩
  · simp [waiting] at e2

theorem isSum_threads (h : Hist S) (s : isSum t) : S.launches[t.1].ℓ.nthreads = 512 := by rw [h.nthreads, Host.threads]; exact ite_eq_left s

open Classical in
theorem weights (s : isSum t) : ∑ _u ∈ Finset.univ.filter (h.X.cta · = (t.1.val, t.2.1.val)), 1 = 512 := by
  let into := fun v : Fin S.launches[t.1].ℓ.nthreads => (⟨t.1, t.2.1, v⟩ : S.Thread)
  have inj : Function.Injective into := fun _ _ he => Fin.ext (congrArg (fun u : S.Thread => u.2.2.val) he)
  have eq : Finset.univ.filter (h.X.cta · = (t.1.val, t.2.1.val)) = Finset.univ.image into := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, cta]
    constructor
    · intro he
      obtain ⟨hk, hb⟩ := Prod.mk.inj he
      have := h.tid_lt u
      rw [Host.threads, hk, show (if t.1.val % 24 / 8 = 1 then 512 else 128) = 512 from ite_eq_left s] at this
      exact ⟨⟨_, this.trans_eq (isSum_threads h s).symm⟩, same_thread (Fin.ext hk.symm) hb.symm rfl⟩
    · rintro ⟨u, rfl⟩; rfl
  rw [eq, Finset.sum_const, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin, isSum_threads h s]; rfl

/-- **The block's barrier word.** -/
theorem barWord (s : isSum t) : h.X.BarWord (barrier t) (t.1.val, t.2.1.val) 0 512 (fun _ => 1) h.turn := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone (barrier t) := by unfold barrier; infer_instance
  classical
  refine ⟨?_, ?_, ⟨2, ?_⟩, ?_, ?_, fun _ _ => Nat.zero_lt_one, by convert weights (h := h) s⟩
  · rintro w ⟨l, v, hw⟩ hl
    obtain rfl : l = barrier t := by simpa [In, Exec.fp, hw, eq_comm] using hl
    simp only [wv, hw, h.graph.initial_value hw]
    exact Launches.init_word t.1 (l := .bar t.2.1.val 0) nofun
  · intro e hl hi
    obtain ⟨u, a, k, x, he⟩ := (h.init_or_at e).resolve_left hi
    obtain ⟨s', eq, m, hm, rfl, -, e2⟩ := at_barrier he hl
    obtain ⟨e3, e4⟩ := Prod.mk.inj eq
    have b : Block t u := ⟨s, (Fin.ext (Option.some.inj e3)).symm, (Loc.bar.inj e4).1.symm⟩
    refine ⟨u, b.cta, e2.imp ?_ ?_⟩
    · rintro ⟨rfl, rfl⟩; exact arrives_of he b
    · rintro ⟨rfl, rfl⟩; exact ⟨_, _, _, _, by rw [he.ev, waiting, ← eq]⟩
  · intro u a ha
    obtain ⟨-, m, hm, -, he⟩ := of_arrives ha
    rw [he.turn hm]; exact hm
  · intro u a a' ha ha' eq
    obtain ⟨b, m, hm, -, he⟩ := of_arrives ha; obtain ⟨-, m', hm', -, he'⟩ := of_arrives ha'
    rw [he.turn hm, he'.turn hm'] at eq
    subst eq
    exact he.same he' (gate_nodup b.isSum hm (.inl rfl))
  · intro u a ha pos
    obtain ⟨b, m, hm, -, he⟩ := of_arrives ha
    rw [he.turn hm] at pos ⊢
    obtain rfl : m = 1 := by omega
    have su := b.isSum
    obtain ⟨pc, hb⟩ := gate_mem (h := h) su (m := 0) (by decide) (h.o u)
    have lt : gate 0 < gate 1 := by unfold gate far; decide
    have mt := went he su (by decide) lt
    obtain ⟨r, m1, o2, o3⟩ := met_own mt
    obtain ⟨a', h1⟩ := he.before (.inl lt) m1 o2 (.head _)
    obtain ⟨b', h2⟩ := he.before (.inl lt) m1 o3 (.head _)
    refine ⟨a', b', arrives_of h1 b, by rw [h1.turn (by decide)], ?_, h1.po h2 (.inr ⟨rfl, by decide⟩), h2.po he (.inl lt)⟩
    have : h.X.rv a' = (h.o u (gate 0)).1.own 2 := by simp [rv, acc?, h1.ev, arrival, Op.rv?]
    rw [this]
    exact ⟨_, _, _, by rw [h2.ev, waiting, show barrier u = barrier t by simp [barrier, b.2.1, b.2.2]]⟩

/-- **Whoever is past a meeting has every thread's arrival at it behind it.** -/
theorem beyond (he : h.At e u b k x) (s : isSum u) (hm : m < 2) (lt : gate m < b) (bl : Block u t) : ∃ a, h.At a t (gate m) 2 (h.arrival t m) ∧ h.X.BasePath a e := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).Lone (barrier u) := by unfold barrier; infer_instance
  obtain ⟨r, m1, o2, o3⟩ := met_own (went he s hm lt)
  obtain ⟨a', h1⟩ := he.before (.inl lt) m1 o2 (.head _)
  obtain ⟨w, h2⟩ := he.before (.inl lt) m1 o3 (.head _)
  have ph : ((h.o u (gate m)).1.own 2).phase = m := by
    have := (barWord s).phase h.ok (arrives_of h1 ⟨s, rfl, rfl⟩)
    rwa [h1.turn hm, show h.X.rv a' = (h.o u (gate m)).1.own 2 by simp [rv, acc?, h1.ev, arrival, Op.rv?]] at this
  have wt : h.X.WaitsOn (barrier u) m u w := ⟨_, _, _, by rw [h2.ev, waiting, ph]⟩
  obtain ⟨a, ha, tn⟩ := (barWord s).arrived h.ok wt t bl.cta
  obtain ⟨-, m', hm', -, h3⟩ := of_arrives ha
  obtain rfl : m' = m := by rw [← tn, h3.turn hm']
  obtain ⟨_, _, _, ea⟩ := ha
  refine ⟨a, h3, .trans (Sync.base ((barWord s).sync h.ok ⟨_, _, _, ea⟩ wt tn.le) (not_restrictedFence_acc ea) (not_restrictedFence_acc h2.ev)) (h2.path he (.inl lt))⟩

/-- **What a thread of the block did before a meeting comes before all that follows it.** -/
theorem cross (he : h.At e t a k x) (he' : h.At e' u b n y) (hm : m < 2) (l1 : a < gate m) (l2 : gate m < b) (bl : Block u t) : h.X.BasePath e e' := by
  obtain ⟨c, hc, p⟩ := beyond he' bl.1 hm l2 bl
  exact (he.path hc (.inl l1)).trans p

end Hist
end Lachesis.AllReduceSglOneFence

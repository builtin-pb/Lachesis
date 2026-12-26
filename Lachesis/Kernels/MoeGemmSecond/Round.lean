import Kernels.MoeGemmSecond.Evs
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # The rounds of a pair's barrier -/

namespace Lachesis.MoeGemmSecond
open Front
open Flow (State)

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
  (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j k' L n : Nat} {x x' : Entry} {r r' : Rec} {e e' : E}
include W

/-- An arrival at a round. -/
theorem round_arr {k1 : Nat} {s : Strength (Rd × Wr)} {v : Val} (h : H.ev e = .own u (u, i) k1 (.acc ⟨[.cround L n], .rmw s .rendezvousArrive none v⟩)) :
    ld u.1 = L ∧ ∃ x r o p, Seen k d runs P ts u i x r ∧ x.act = .clu (some o) p n ∧ k1 = 2 ∧ s = .strong (.relaxed, o) .cluster := by
  rcases W.evo h with ⟨x, r, j, hs, hj, ha⟩ | ⟨⟨_, h⟩, -⟩ | ⟨_, -, -, _, h⟩
  · obtain ⟨rfl, rfl, ⟨o, p, v, hx, ho⟩ | ⟨p, v, hx, ho⟩⟩ := ha.at_round rfl
    · cases ho; exact ⟨rfl, x, r, o, p, hs, hx, rfl, rfl⟩
    · cases ho
  · cases h
  · cases h

/-- Every access of a round's word is one of the plan's. -/
theorem round_acc {b : Access Loc Empty .thread} {k1 : Nat} (h : H.ev e = .own t (t, i) k1 (.acc b)) (hl : Loc.cround L n ∈ b.fp) :
    (∃ s v, b = ⟨[.cround L n], .rmw s .rendezvousArrive none v⟩) ∨ ∃ s v, b = ⟨[.cround L n], .read s (.wait (.reached 512)) v⟩ := by
  rcases W.evo h with ⟨x, r, j, hs, hj, ha⟩ | ⟨-, -, h⟩ | ⟨_, -, -, _, h⟩
  · have hf := ha.word hl (fun c o h => by rw [sm_eq] at h; cases h) nofun
    obtain ⟨fp, op⟩ := b
    simp only at hf
    subst hf
    obtain ⟨-, -, ⟨o, p, v, hx, ho⟩ | ⟨p, v, hx, ho⟩⟩ := ha.at_round rfl <;> simp only at ho <;> subst ho
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr ⟨_, _, rfl⟩
  · rcases (h _ hl).kinds with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · subst h; cases List.mem_singleton.1 hl

theorem round_counted (L n : Nat) : H.Counted (.cround L n) := by
  refine ⟨fun w hw hl => ?_, fun e hl hi => ?_⟩
  · obtain ⟨l', v, hw⟩ := hw
    simp only [Exec.In, Exec.fp, hw, List.mem_singleton] at hl
    subst hl
    simp [Exec.wv, hw, W.he.initial_value hw, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  · cases hev : H.ev e with
    | init l v => exact absurd ⟨l, v, hev⟩ hi
    | own t r k1 y =>
      obtain ⟨i, _, _, rfl, -, -⟩ := W.he.own_at hev
      have hl' : Loc.cround L n ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
      cases y with
      | acc b =>
        rcases W.round_acc hev hl' with ⟨s, v, rfl⟩ | ⟨s, v, rfl⟩
        · exact .inl ⟨t, _, k1, s, v, hev⟩
        · exact .inr (.inr ⟨t, _, k1, s, 512, v, rfl⟩)
      | meet l o ins =>
        exfalso
        simp only [Ev.fp, List.mem_singleton] at hl'
        subst hl'
        obtain ⟨r, j, hr, hj, h⟩ := W.own hev
        rcases h with h | rfl | ⟨rfl, x, F, h1, h2, h3, h4⟩
        · rcases W.on_path h with ⟨-, hq⟩ | ⟨x, hs⟩
          · exact hq.no_meet hj
          · obtain ⟨st, a1, a2⟩ := Option.bind_eq_some_iff.1 hj
            have := (hs.is.meets (List.mem_of_getElem? a1) (List.mem_of_getElem? a2)).1; cases this
        · simp [Warp.fail_at] at hj
        · rcases h4 with h4 | ⟨_, _, h4⟩ | ⟨_, h4⟩ <;> cases h4
      | _ => simp [Ev.fp] at hl'
    | unit i0 b =>
      exfalso
      have hl' : Loc.cround L n ∈ b.fp := by simpa [Exec.In, Exec.fp, hev] using hl
      rcases W.evu hev with ⟨t, i, x, r, u, j, c, b0, hw⟩ | ⟨t, r, q, v, h, -⟩
      · rw [hw.fp] at hl'
        rcases hw.acc.place hl' with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩
        · rw [sm_eq] at h; cases h
        · cases h
        · cases h
      · rw [h] at hl'; cases List.mem_singleton.1 hl'

/-- A stage with one event has one. -/
theorem only (hs : Seen k d runs P ts t i x r) {y y1 y2 : Ev Loc} {k1 : Nat} (h : r.own[k1]? = some [y]) (h1 : H.ev e = .own t (t, i) k1 y1) (h2 : H.ev e' = .own t (t, i) k1 y2) : e = e' := by
  obtain ⟨name, inj, -, hn, -⟩ := W.he
  obtain ⟨n, j, a, b, c⟩ := Prog.own_name hn h1
  obtain ⟨n', j', a', b', c'⟩ := Prog.own_name hn h2
  cases a; cases a'
  simp only [ownAt, W.in_runs hs.rec_, Option.bind_some, h] at c c'
  rcases j with _ | j <;> rcases j' with _ | j' <;> simp at c c'
  exact inj (b.trans b'.symm)

/-- **At a returned wait of a round, every thread of the pair has come to it.** -/
theorem round_all {b : E} {k1 : Nat} {s : Strength Rd} {v : Val} {r1 : Thread k × Nat} (hb : H.ev b = .own t r1 k1 (.acc ⟨[.cround L n], .read s (.wait (.reached 512)) v⟩)) (hu : ld u.1 = L) :
    ∃ (a : E) (i' : Nat) (v' : Val) (x : Entry) (r : Rec) (o : Wr) (p : Nat), H.ev a = .own u (u, i') 2 (.acc ⟨[.cround L n], .rmw (.strong (.relaxed, o) .cluster) .rendezvousArrive none v'⟩) ∧ Seen k d runs P ts u i' x r ∧ x.act = .clu (some o) p n ∧ H.Before a b ∧
      (H.rel a → H.acq b → H.MorallyStrong a b → H.Sync a b) := by
  classical
  have hC := W.round_counted L n
  let A := (Exec.Counted.finite W.he (.cround L n)).toFinset
  have hA : ∀ a, a ∈ A ↔ H.Arrival (.cround L n) a := by simp [A]
  obtain ⟨z, hz, hrf, hans⟩ := hC.source W.ha hA (by decide) hb
  -- the arrivals up to the one that is read, by their threads
  let S := insert z (A.filter (H.co · z))
  have hz0 : z ∉ A.filter (H.co · z) := fun h => W.ha.wf.co_irrefl z (Finset.mem_filter.1 h).2
  have hS : 512 ≤ S.card := by unfold S; rwa [Finset.card_insert_of_notMem hz0]
  have hco : ∀ a ∈ S, a ∈ A ∧ (a = z ∨ H.co a z) := fun a ha => by
    rcases Finset.mem_insert.1 ha with rfl | h
    · exact ⟨hz, .inl rfl⟩
    · exact ⟨(Finset.mem_filter.1 h).1, .inr (Finset.mem_filter.1 h).2⟩
  have what : ∀ a ∈ S, ∃ (u : Thread k) (i' : Nat) (v' : Val) (x : Entry) (r : Rec) (o : Wr) (p : Nat), ld u.1 = L ∧ H.ev a = .own u (u, i') 2 (.acc ⟨[.cround L n], .rmw (.strong (.relaxed, o) .cluster) .rendezvousArrive none v'⟩) ∧ Seen k d runs P ts u i' x r ∧ x.act = .clu (some o) p n := fun a ha => by
    obtain ⟨u, r1, k2, s', v', he⟩ := (hA a).1 (hco a ha).1
    obtain ⟨i', _, _, rfl, -, -⟩ := W.he.own_at he
    obtain ⟨h1, x, r, o, p, h2, h3, rfl, rfl⟩ := W.round_arr he
    exact ⟨u, i', v', x, r, o, p, h1, he, h2, h3⟩
  let code (u : Thread k) : Fin 512 := ⟨u.1.val % 2 * 256 + u.2.val, by have := u.2.isLt; have := W.set.nthreads; omega⟩
  let R : Fin 512 → Prop := fun q => ∃ a ∈ S, ∃ u i' k2 y, ld u.1 = L ∧ H.ev a = .own u (u, i') k2 y ∧ code u = q
  have cinj {u u' : Thread k} (h1 : ld u.1 = L) (h2 : ld u'.1 = L) (h : code u = code u') : u = u' := by
    have h3 := congrArg Fin.val h
    have := u.2.isLt; have := u'.2.isLt; have := W.set.nthreads
    simp only [code] at h3
    unfold ld at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hR : 512 ≤ (Finset.univ.filter R).card := by
    refine hS.trans ?_
    refine Finset.card_le_card_of_forall_subsingleton (fun a q => ∃ u i' k2 y, ld u.1 = L ∧ H.ev a = .own u (u, i') k2 y ∧ code u = q) ?_ ?_
    · intro a ha
      obtain ⟨u, i', v', x, r, o, p, h1, h2, -⟩ := what a ha
      exact ⟨code u, Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ha, u, i', _, _, h1, h2, rfl⟩, u, i', _, _, h1, h2, rfl⟩
    · rintro q - a ⟨ha, u, _, _, _, hu, he, hq⟩ a' ⟨ha', u', _, _, _, hu', he', hq'⟩
      obtain rfl := cinj hu hu' (hq.trans hq'.symm)
      obtain ⟨u1, i1, v1, x1, r1, o1, p1, -, h2, h3, h4⟩ := what a ha
      obtain ⟨u2, i2, v2, x2, r2, o2, p2, -, h2', h3', h4'⟩ := what a' ha'
      rw [he] at h2; cases h2
      rw [he'] at h2'; cases h2'
      have c1 := clu_at _ _ _ _ h3.mem
      have c2 := clu_at _ _ _ _ h3'.mem
      unfold Cl at c1 c2
      rw [h4] at c1; rw [h4'] at c2
      simp only at c1 c2
      obtain ⟨rfl, rfl, rfl⟩ := W.once h3 h3' (by unfold Entry.key; rcases c1 with h | h | h <;> rcases c2 with h' | h' | h' <;> first | omega | (rw [h.2.1, h'.2.1, h.2.2.1, h'.2.2.1]) | (rw [h.2.1, h'.2.1, h.2.2, h'.2.2]))
      have h5 := h3.is
      unfold Is at h5; rw [h4] at h5
      cases h5
      exact W.only h3 rfl he he'
  have hall : R (code u) := by
    have h := Finset.eq_univ_of_card (Finset.univ.filter R) (le_antisymm (Finset.card_le_univ _) ((Fintype.card_fin 512).le.trans hR))
    have : code u ∈ Finset.univ.filter R := by rw [h]; exact Finset.mem_univ _
    exact (Finset.mem_filter.1 this).2
  obtain ⟨a, haS, u', i', k2, y, hu', hev, hcode⟩ := hall
  obtain rfl := cinj hu' hu hcode
  obtain ⟨u2, i2, v2, x, r, o, p, -, h2, h3, h4⟩ := what a haS
  rw [h2] at hev; cases hev
  obtain ⟨h5, h6⟩ := Counted.hear W.ha hC hA hb ⟨_, _, _, _, _, h2⟩ ((hA z).1 hz) hrf (hco a haS).2
  exact ⟨a, _, v2, x, r, o, p, h2, h3, h4, h5, h6⟩
end Play
end Lachesis.MoeGemmSecond

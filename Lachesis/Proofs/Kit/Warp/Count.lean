import Proofs.Kit.Warp.Arrivals
import Proofs.Kit.Warp.Valid
import Proofs.Kit.Launch

/-! Each lane contributed an arrival to the history read by a returned rendezvous wait. -/

namespace Lachesis.Warp

open Lachesis.Front

variable {d : KDecoded} {ℓ : KLaunch} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

/-- Blocking rendezvous reads prior to an arrival in the same record belong to the execution. -/
def Covered (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) : Prop :=
  ∀ {a t i k l s u k' j' sem n v}, G.ev a = .own t (t, i) k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩) →
    k' < k → ownAt runs t i k' j' = some (.acc ⟨[l], .read sem (.wait (.reached n)) v⟩) →
    ∃ e, G.ev e = .own t (t, i) k' (.acc ⟨[l], .read sem (.wait (.reached n)) v⟩)

theorem covered (hx : (ℓ.prog d).Executes runs G) : Covered runs G :=
  fun _ _ hw => hx.own_event hw

theorem covered_restrict (hx : (ℓ.prog d).Executes runs G) {D : E → Prop}
    (hD : ∀ a e, D e → G.po a e → D a)
    {H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) :
    Covered runs H := by
  classical
  intro a t i k l s u k' j' sem n v ha hlt hw
  obtain ⟨e, he⟩ := hx.own_event hw
  have he' := hp.own_iff.1 ha
  exact ⟨⟨e, hD e a.1 a.2 (hx.access_order he he' (.inr ⟨rfl, hlt⟩)).1⟩, hp.own he⟩

/-- An arrival in the same stage as its lane's meeting. -/
def Joined (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (l : Loc)
    (t : Fin ℓ.nctas × Fin ℓ.nthreads) (a : E) : Prop :=
  ∃ i k s u, G.ev a = .own t (t, i) k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩) ∧
    ∃ j o y, ownAt runs t i k j = some (.meet l o y)

theorem peers (hw : ℓ.nthreads % 32 = 0) (t : Fin ℓ.nctas × Fin ℓ.nthreads) :
    ((ℓ.prog d).env t).peers full = 32 := by
  have ht := t.2.isLt
  change (ℓ.env d t.1 t.2).peers full = 32
  simp only [Env.peers_full, KLaunch.env_lanes]
  rw [List.filter_eq_self.2 fun k hk => decide_eq_true (by have := List.mem_range.1 hk; omega)]
  decide

open Classical in
/-- **A rendezvous wait's count is its lanes'**: where the arrivals at a meeting word (`A`) coherence-before an arrival
`w'`, with it, number at least `n`, at most the word's participants (`hpe`, `Env.peers`), at least `n` threads arrive there. A lane arrives once at its meeting
(`syncEvs`); a `tcgen05.alloc`'s leading lane arrives again at the same word (`Instr.step`'s `alloc` arm, `tcStep`), but
only after its own rendezvous wait has counted the participants' first arrivals. -/
theorem wait_lanes (hd : Apart ℓ d)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (hcov : Covered runs G)
    (hadm : G.Admitted) {c w μ m : Nat} {A : Finset E} (hA : ∀ a, a ∈ A ↔ G.Arrival (.meet c w μ m) a) {w' : E}
    (hwA : w' ∈ A) {n : Nat} (hn : n ≤ (A.filter (G.co · w')).card + 1)
    (hpe : ∀ t : Fin ℓ.nctas × Fin ℓ.nthreads, (t.1 : Nat) = c → (t.2 : Nat) / 32 = w → n ≤ ((ℓ.prog d).env t).peers μ) :
    n ≤ (Finset.univ.filter fun th : Fin ℓ.nctas × Fin ℓ.nthreads => ∃ a,
      Joined runs G (.meet c w μ m) th a ∧ (a = w' ∨ G.co a w')).card := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact Nat.zero_le _
  have hC := meet_counted hd hL hx c w μ m
  obtain ⟨name, hinj, -, hn', hro, -⟩ := id hx
  have hinA : ∀ b ∈ A, G.In b (.meet c w μ m) := fun b hb => by
    obtain ⟨t, r, k, s, u, he⟩ := (hA b).1 hb
    simp [Exec.In, Exec.fp, he, Ev.fp]
  have hnot : ∀ a, a ∉ A.filter (G.co · a) := fun a h => hadm.wf.co_irrefl a (Finset.mem_filter.1 h).2
  -- An early arrival: beside its record's meeting at the word (`arrive_stage`'s first case).
  let Early : E → Prop := fun a => ∃ th, Joined runs G (.meet c w μ m) th a
  let S := insert w' (A.filter (G.co · w'))
  have hsub : S ⊆ A := Finset.insert_subset hwA (Finset.filter_subset _ _)
  have hcoS : ∀ a ∈ S, a = w' ∨ G.co a w' := by
    intro a ha
    rcases Finset.mem_insert.1 ha with he | hm
    · exact .inl he
    · exact .inr (Finset.mem_filter.1 hm).2
  have hdown : ∀ a ∈ A, ∀ b ∈ S, G.co a b → a ∈ S := by
    intro a ha b hb hab
    refine Finset.mem_insert.2 (.inr (Finset.mem_filter.2 ⟨ha, ?_⟩))
    rcases hcoS b hb with rfl | hbw
    · exact hab
    · exact hadm.wf.co_trans a b _ hab hbw ⟨_, hinA a ha, hinA _ hwA⟩
  -- Early arrivals of distinct events are of distinct threads (`arrive_once`; events are named by position).
  suffices h : ∃ B : Finset E, B ⊆ S ∧ (∀ a ∈ B, Early a) ∧ n ≤ B.card by
    obtain ⟨B, hB, hS, hnS⟩ := h
    refine hnS.trans ((Finset.card_le_card_of_injOn G.thOf
      (t := (Finset.univ.filter fun th : Fin ℓ.nctas × Fin ℓ.nthreads => ∃ a,
        Joined runs G (.meet c w μ m) th a ∧ (a = w' ∨ G.co a w')).map
        ⟨some, Option.some_injective _⟩) ?_ ?_).trans (Finset.card_map _).le)
    · intro a ha
      obtain ⟨th, i, k, s, u, he, hm⟩ := hS a ha
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨th, ⟨a, ⟨_, _, _, _, he, hm⟩, hcoS a (hB ha)⟩, by simp [Exec.thOf, he]⟩
    · intro a ha a' ha' heq
      obtain ⟨th, i, k, s, u, he, j1, o, y, hm⟩ := hS a ha
      obtain ⟨th', i', k', s', u', he', j1', o', y', hm'⟩ := hS a' ha'
      obtain rfl : th = th' := by simpa [Exec.thOf, he, he'] using heq
      obtain ⟨i0, j, h0, hna, hown⟩ := Prog.own_name hn' he
      obtain ⟨i0', j', h0', hna', hown'⟩ := Prog.own_name hn' he'
      simp only [Prod.mk.injEq, true_and] at h0 h0'
      subst h0 h0'
      obtain ⟨rfl, rfl, rfl⟩ := arrive_once hd hL hown hm hown' hm'
      exact hinj (hna.trans hna'.symm)
  -- Every arrival early: those up to `w'` are of as many threads.
  by_cases hall : ∀ a ∈ S, Early a
  · exact ⟨S, Finset.Subset.refl _, hall, by unfold S; rwa [Finset.card_insert_of_notMem (hnot w')]⟩
  -- Else a coherence-first late arrival `a2`, after its record's rendezvous wait (`arrive_stage`), which counted the
  -- participants' arrivals, all coherence-before `a2`, so early.
  push Not at hall
  obtain ⟨a2, ha2, hmin⟩ := Finset.exists_min_image (S.filter (¬Early ·)) (fun a => (A.filter (G.co · a)).card)
    (let ⟨a, ha, hne⟩ := hall; ⟨a, Finset.mem_filter.2 ⟨ha, hne⟩⟩)
  obtain ⟨ha2S, ha2e⟩ := Finset.mem_filter.1 ha2
  have ha2A := hsub ha2S
  have hearly : ∀ b ∈ A, G.co b a2 → Early b := fun b hb hba => by
    by_contra hne
    refine absurd (hmin b (Finset.mem_filter.2 ⟨hdown b hb a2 ha2S hba, hne⟩)) (not_le.2 (Finset.card_lt_card ?_))
    refine (Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨b, Finset.mem_filter.2 ⟨hb, hba⟩, hnot b⟩
    obtain ⟨hxA, hxb⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hxA, hadm.wf.co_trans x b a2 hxb hba ⟨_, hinA x hxA, hinA a2 ha2A⟩⟩
  obtain ⟨th, r, k, s, u, he2⟩ := (hA a2).1 ha2A
  obtain ⟨i, j, rfl, -, hown⟩ := Prog.own_name hn' he2
  obtain ⟨k', hk', j', sem, v, hwait⟩ := (arrive_stage hd hL hown).resolve_left fun h => ha2e ⟨th, i, k, s, u, he2, h⟩
  have hpe := hpe th (arrive_meets hd hL hx he2).1 (arrive_meets hd hL hx he2).2.1
  obtain ⟨ew, hew⟩ := hcov he2 hk' hwait
  obtain ⟨w0, hw0A, hrf, hans⟩ := hC.source hadm hA (hpos.trans_le hpe) hew
  obtain ⟨hww, -, hlw, -⟩ := hadm.wf.rf_wf w0 _ ew hrf
  -- The wait precedes `a2` in time (`Enables`), so it reads no write coherence-after `a2` (`arrive_before`,
  -- `Admitted.time`).
  have hwa2 : G.Writes a2 := by simp [Exec.Writes, Exec.acc?, he2, Op.writes]
  have hen : G.Before ew a2 := Relation.TransGen.single (.inl (.inl ⟨.inl (by
    simp [Exec.blocks, Exec.acc?, hew, Op.blocks]), Prog.po_own hro hew he2 (.inr ⟨rfl, hk'⟩),
    .inr ⟨.inl hwa2, .inr (.inl fun h => h.2 (by simp [Exec.Reads, Exec.acc?, he2, Op.reads]))⟩⟩))
  have hco : G.co w0 a2 := by
    refine (hadm.wf.co_total w0 a2 hww hwa2 ⟨_, hlw, hinA a2 ha2A⟩ ?_).resolve_right fun h => ?_
    · rintro rfl; exact hadm.time.2 _ _ _ hrf hen
    · exact hadm.time.2 _ _ _ hrf (Relation.TransGen.trans hen (arrive_before hadm hC hA a2 ha2A w0 hw0A h))
  have hw0S := hdown _ hw0A _ ha2S hco
  refine ⟨insert w0 (A.filter (G.co · w0)), Finset.insert_subset hw0S (fun b hb =>
    hdown _ (Finset.mem_filter.1 hb).1 _ hw0S (Finset.mem_filter.1 hb).2),
    fun b hb => ?_, by rw [Finset.card_insert_of_notMem (hnot w0)]; omega⟩
  rcases Finset.mem_insert.1 hb with rfl | hb'
  · exact hearly _ hw0A hco
  · obtain ⟨hbA, hbw⟩ := Finset.mem_filter.1 hb'
    exact hearly b hbA (hadm.wf.co_trans b w0 a2 hbw hco ⟨_, hinA b hbA, hinA a2 ha2A⟩)

end Lachesis.Warp

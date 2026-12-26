import Kernels.MegaMoe.Trap
import Proofs.Exist.Decoded
import Proofs.Exist.Theorem

/-! # Safety gives a run

The library makes a complete run from safety (`Exist.realizable_of_safe`) where no line reads a tensor's map in memory. Which map a line names comes from a task, so that is known of threads after an admitted execution only: `World.longer` puts a thread's next record behind what the others did, and there the tile's map is one that the launch places. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {N : Nat → Nat}

theorem run_issues {env : Env Nat Loc} {z : State} : ∀ {rs : List Rec} {s : State}, Run env s rs z → Issues env s rs z
  | [], _, h => h
  | _ :: _, _, ⟨u, h1, h2⟩ => ⟨u, .inl h1, run_issues h2⟩

/-- An admitted execution, and one record more of one thread, none of which has happened. -/
theorem World.longer (h : Setup k d C) {runs : Thread k → List Rec} (hr : (k.prog d).Runs runs) {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} (he : (k.prog d).Executes runs G) (ha : G.Admitted)
    (hf : ∀ {e t r j}, G.ev e ≠ .own t r j .fail) {t0 : Thread k} {s z : State} {r : Rec} (hs : Run (env k d t0) (env k d t0).start (runs t0) s) (hv : Valid (env k d t0) s r z) (hm : ∀ st ∈ r.own, ∀ l x o, Ev.meet l x o ∉ st) :
    ∃ W : World k d C, (runs t0).length < (W.runs t0).length ∧ W.st t0 (runs t0).length = s ∧ W.Past t0 (runs t0).length := by
  let W0 := World.of h ⟨hr.later, hr.2⟩ he ha
  obtain ⟨st1, ρ1, T1⟩ := h.taped t0 (run_issues hs)
  obtain ⟨st2, ρ2, T2, e2⟩ := T1.snoc (h.codeEq t0) (h.win_lt t0) (.inl hv)
  obtain ⟨runs', hruns⟩ : ∃ runs' : Thread k → List Rec, runs' = fun u => if u = t0 then runs u ++ [r] else runs u := ⟨_, rfl⟩
  have r0 : runs' t0 = runs t0 ++ [r] := by rw [hruns]; exact ite_eq_left rfl
  have r1 : ∀ u, u ≠ t0 → runs' u = runs u := fun u hu => by rw [hruns]; exact ite_eq_right hu
  have old : ∀ (u : Thread k) (i : Nat), i < (runs u).length → (runs' u)[i]? = (runs u)[i]? := fun u i hi => by
    by_cases hu : u = t0
    · subst hu; rw [r0, List.getElem?_append_left hi]
    · rw [r1 u hu]
  have oldO : ∀ (u : Thread k) (i k' j : Nat), i < (runs u).length → ownAt runs' u i k' j = ownAt runs u i k' j := fun u i k' j hi => by simp only [ownAt, old u i hi]
  have lo : ∀ {u : Thread k} {i k' j : Nat} {x : Ev Loc}, ownAt runs u i k' j = some x → i < (runs u).length := fun hx => by
    simp only [ownAt, Option.bind_eq_some_iff] at hx
    obtain ⟨_, hx, -⟩ := hx; exact (List.getElem?_eq_some_iff.1 hx).1
  have up : ∀ {u : Thread k} {i k' j : Nat} {x : Ev Loc}, ownAt runs u i k' j = some x → ownAt runs' u i k' j = some x := fun hx => (oldO _ _ _ _ (lo hx)).trans hx
  have new : ∀ {u : Thread k} {i k' j : Nat} {l : Loc} {x : Offer} {o : Offers}, ownAt runs' u i k' j = some (.meet l x o) → ownAt runs u i k' j = some (.meet l x o) := by
    intro u i k' j l x o hx
    by_cases hi : i < (runs u).length
    · rwa [oldO _ _ _ _ hi] at hx
    exfalso
    simp only [ownAt, Option.bind_eq_some_iff] at hx
    obtain ⟨rc, h1, st, h2, h3⟩ := hx
    by_cases hu : u = t0
    · subst hu
      rw [r0] at h1
      have hl := (List.getElem?_eq_some_iff.1 h1).1
      simp only [List.length_append, List.length_singleton] at hl
      obtain rfl : i = (runs u).length := by omega
      rw [List.getElem?_append_right le_rfl, Nat.sub_self] at h1
      cases h1
      exact hm st (List.mem_of_getElem? h2) l x o (List.mem_of_getElem? h3)
    · rw [r1 u hu] at h1; exact hi (List.getElem?_eq_some_iff.1 h1).1
  have tp : ∀ u, ∃ (z : State) (st : Nat → State) (ρ : Nat → Valuation), Tape (env k d u) (runs' u) z st ρ ∧ (u = t0 → st (runs t0).length = s) := fun u => by
    by_cases hu : u = t0
    · subst hu; rw [r0]; exact ⟨_, st2, ρ2, T2, fun _ => e2⟩
    · obtain ⟨z, hz⟩ := hr.later u
      obtain ⟨st, ρ, T⟩ := h.taped u hz
      rw [r1 u hu]; exact ⟨z, st, ρ, T, fun he => absurd he hu⟩
  choose zs sts ρs T hT using tp
  obtain ⟨name, n1, n2, n3, n4⟩ := he.upTo
  have le : ∀ {e : E} {u : Thread k} {i j : Nat} {y : Ev Loc}, G.ev e = .own u (u, i) j y → i < (runs u).length := fun hy => by
    obtain ⟨n, j, h1, -, h2⟩ := Prog.own_name n3 hy
    cases h1; exact lo h2
  refine ⟨{ runs := runs', E, H := G, last := zs, st := sts, ρ := ρs, set := h, tape := T, met := ?_, he := ⟨name, n1, ?_, ?_, n4⟩, ha, back := ?_, units := ?_, whole := .inr hf }, ?_, hT t0 rfl, ?_⟩
  · intro t i k' j l x ins hx q o
    refine (hr.2.1 t i k' j l x ins (new hx) q o).trans ⟨?_, ?_⟩
    · rintro ⟨a, b, c, e, y, g1, g2⟩; exact ⟨a, b, c, e, y, up g1, g2⟩
    · rintro ⟨a, b, c, e, y, g1, g2⟩; exact ⟨a, b, c, e, y, new g1, g2⟩
  · intro e t i k' j hn i' k'' j' fp a hlt hx
    have h3 := n3 e
    rw [hn] at h3
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 h3
    have := lo hy
    exact n2 e t i k' j hn i' k'' j' fp a hlt ((oldO t i' k'' j' (by omega)).symm.trans hx)
  · intro e
    have h3 := n3 e
    rw [← h3]
    cases hn : name e with
    | init l => rfl
    | own t i k' j =>
      rw [hn] at h3
      obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 h3
      simp only [Prog.evAt, oldO t i k' j (lo hy)]
    | unit t i u j =>
      rw [hn] at h3
      obtain ⟨rc, hrc, -⟩ := Option.bind_eq_some_iff.1 h3
      simp only [Prog.evAt, old t i (List.getElem?_eq_some_iff.1 hrc).1]
  · intro e t i k' y hy i' k'' j z hlt hx
    have := le hy
    exact W0.back hy hlt ((oldO t i' k'' j (by omega)).symm.trans hx)
  · intro e t n j y hy rc u j' b0 x h1 h2 h3
    have := le hy
    exact W0.units hy ((old t n this).symm.trans h1) h2 ((oldO t n 0 u this).symm.trans h3)
  · change _ < (runs' t0).length
    rw [r0]; simp
  · intro m hm k' j z hx
    exact he.own_event ((oldO t0 m k' j hm).symm.trans hx)

/-- A copy is of bytes or of a tile, and none is of a map. -/
theorem copy_forms : ((List.range len).all fun p => match (line p).2 with | .cpBulk _ _ _ _ sz _ _ _ => (match sz with | .bytes _ | .tile _ => true | _ => false) | .cpFenceProxy .. => false | _ => true) = true := by decide +kernel

/-- No line fails, so no event of an execution says so. -/
theorem World.no_fail {W : World k d C} (TN : Totals W N) (hx : (k.prog d).Executes W.runs W.H) {e : W.E} {t : Thread k} {r : Thread k × Nat} {j : Nat} : W.H.ev e ≠ .own t r j .fail := fun he => by
  obtain ⟨i, n, rc, rfl, hr, hm⟩ := own_pos he
  have := W.fine_all TN hr (W.done_of hx t i)
  rw [StepOut.fails, List.any_eq_false] at this
  obtain ⟨st, h3, h4⟩ := Option.bind_eq_some_iff.1 hm
  exact this st (List.mem_of_getElem? h3) (List.any_eq_true.2 ⟨_, List.mem_of_getElem? h4, rfl⟩)

variable (R : ∀ W : World k d C, ∃ N, Totals W N)
include R

/-- **Every map that a line names is one that the launch places.** -/
theorem maps_placed (h : Setup k d C) : Exist.PlacedMaps (k.prog d) := by
  have form : ∀ {t : Thread k} {p : Nat} {g : Guard Nat} {i : Instr Nat}, (env k d t).code[p]? = some (g, i) → p < len ∧ line p = (g, i) := fun {t p g i} hc => by
    rw [h.codeEq t] at hc
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hc
    rw [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range] at h2
    exact ⟨h1, h2⟩
  refine fun runs hr E G he ha t s hs => ⟨fun g a b hp => ?_, fun r z hv u hu => Realizable.unit_no_map hv (fun g dw sw dst src sz mb cm gg hc => ?_) hu⟩
  · obtain ⟨h1, h2⟩ := form (t := t) hp
    have := List.all_eq_true.1 copy_forms _ (List.mem_range.2 h1)
    rw [h2] at this; cases this
  · obtain ⟨h1, h2⟩ := form (t := t) hc
    have h3 := List.all_eq_true.1 copy_forms _ (List.mem_range.2 h1)
    rw [h2] at h3
    cases sz with
    | bytes x => exact .inl rfl
    | im2col _ => cases h3
    | tile bs =>
      refine .inr fun n hn => ?_
      let W0 := World.of h ⟨hr.later, hr.2⟩ he ha
      obtain ⟨N0, T0⟩ := R W0
      have hm : ∀ st ∈ r.own, ∀ l x o, Ev.meet l x o ∉ st := by
        have hv' := hv
        unfold Valid at hv'
        rw [show ((k.prog d).env t).code[s.pc]? = _ from hc] at hv'
        rcases post_of_step hv' with ⟨-, told, pick, hst⟩ | ⟨-, rfl, -⟩
        · obtain ⟨⟨rest, h4, h5⟩, -⟩ := cpBulk_own hst
          intro st hst l x o hmem
          rw [h4] at hst
          rcases List.mem_cons.1 hst with rfl | hst
          · obtain ⟨_, -, h6⟩ := List.mem_map.1 hmem; cases h6
          · rw [h5 st hst] at hmem; simp at hmem
        · intro st hst; cases hst
      obtain ⟨W, w1, w2, w3⟩ := World.longer h hr he ha (fun {e t r j} => W0.no_fail T0 he) hs hv hm
      obtain ⟨N, TN⟩ := R W
      have := tile_map w1 (named_ok TN.toLanes (sums_given TN) w1 w3) (show line (W.st t _).pc = _ by rw [w2]; exact h2)
      rw [w2, TState.num_of_val hn] at this
      exact this

omit R
/-- Every barrier of a block is a wait or an arrival, for a number that the text fixes. -/
theorem bar_counts : ((List.range len).all fun p => match (line p).2 with | .bar _ x f => (match f with | .sync | .arrive => true | _ => false) && (rd (bankAt p) x).any (fun t => match strip t with | .lit _ => true | _ => false) | _ => true) = true := by decide +kernel

theorem Setup.reads (h : Setup k d C) {t : Thread k} {rs : List Rec} {s : State} (hr : Run (env k d t) (env k d t).start rs s) (hp : s.pc < len) {x : Src Nat} {tm : Term} (hx : rd (bankAt s.pc) x = some tm) : ∃ ρ : Valuation, s.val (env k d t) x = some (tm.eval ρ) := by
  obtain ⟨st, ρ, T⟩ := h.taped t (run_issues hr)
  obtain ⟨h1, h2, -⟩ := T.inv le_rfl
  rw [T.last] at h1
  rcases h1 with h1 | ⟨-, h1⟩
  · omega
  · exact ⟨_, rd_ok h2 (h.win_lt t) h1 hx⟩

theorem counts (h : Setup k d C) : Exist.Counts (k.prog d) := by
  intro t u j g b x f _ hc s z rs us _ hj hz hs hu _ _ a a' ha ha'
  rw [show ((k.prog d).env t).code = _ from h.codeEq t] at hc
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hc
  rw [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range] at h2
  have h3 := List.all_eq_true.1 bar_counts j (List.mem_range.2 h1)
  rw [h2] at h3
  simp only [Bool.and_eq_true] at h3
  obtain ⟨tm, h4, h5⟩ := (Option.any_eq_true _ _).1 h3.2
  split at h5
  swap
  · cases h5
  rename_i n hn
  obtain ⟨ρ, g1⟩ := h.reads hs (by omega) (x := x) (tm := tm) (by rw [hj]; exact h4)
  obtain ⟨ρ', g2⟩ := h.reads hu (by omega) (x := x) (tm := tm) (by rw [← hz, hj]; exact h4)
  rw [← strip_eval, hn] at g1 g2
  rw [show s.val ((k.prog d).env t) x = _ from g1] at ha
  rw [show z.val ((k.prog d).env u) x = _ from g2] at ha'
  cases ha; cases ha'; rfl

theorem syncs (h : Setup k d C) : Exist.Syncs (k.prog d) := by
  intro t g b n f hm
  rw [show ((k.prog d).env t).code = _ from h.codeEq t] at hm
  obtain ⟨p, hp, he⟩ := List.mem_map.1 hm
  have h3 := List.all_eq_true.1 bar_counts p hp
  rw [he] at h3
  cases f <;> first | exact .inl rfl | exact .inr rfl | (simp at h3)

include R in
/-- **A safe launch of the kernel has a complete run.** -/
theorem runs_of_safe (h : Setup k d C) (hd : decodeKernelText text = .ok d) (hs : (k.prog d).Safe) : Realizable (k.prog d) := by
  refine Exist.realizable_of_safe (Exist.fit_of_tiled hd h.admits.tiles h.admits.even (counts h) (syncs h) (fun p hp a ha => ?_) (maps_placed R h)) hs
  rcases (placed_ok h (h.host.maps.mem_iff.1 hp)).2 a ha with h | h <;> rw [h] <;> decide
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.runs_of_safe

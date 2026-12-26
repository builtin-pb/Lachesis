import Kernels.Llama4RoutingNext.Safe
import Kernels.Llama4RoutingNext.Outputs
import Proofs.Kit.Param
import Proofs.Kit.Protocol.Prefix
import Proofs.Kit.Value.Observe

/-! # What a complete run leaves -/

namespace Lachesis.Llama4RoutingNext
open Front

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E}
  {A : Thread k → Nat → List Nat} {ts : Thread k → List Tag} {F' : Thread k → List Entry}

/-- The entry of a token's places. -/
theorem free_in {t : Thread k} {it q : Nat} (h : Setup k d) (B : Nat → List Nat) (hb : blk k t.1 it < blocks (active k)) (hq : q < 8) (hk : tk k t it q < (active k)) :
    ∃ m, (⟨base it + 26 + 2 * q, Z t.1 it + 3, m, .free (TokenRegion k (tk k t it q) (if Local k (got k (active k) t.2 B it (blk k t.1 it) q).1 then some (placed k (active k) t.2 B it (blk k t.1 it) q) else none)) noWords⟩ : Entry) ∈ trace k (active k) t B := by
  obtain ⟨m, hm⟩ := body_in h B hb
  refine ⟨m + 3, hm _ ?_⟩
  simp only [bodyE, List.mem_append, List.mem_flatMap, List.mem_range]
  refine .inr ⟨q, hq, ?_⟩
  rw [seekE, ite_eq_left hk]
  split <;> simp

theorem bytesAt_word (h : Setup k d) {x : Arr} {i : Nat} (h0 : x.addr k ≠ 0) (hi : i < x.len k) : bytesAt k (x.addr k + 4 * i) 4 = some (word k x i) := by
  obtain ⟨f, hf, hl⟩ := word_spec h h0 hi
  rw [hf, bytesAt]; exact mapM_some fun j hj => hl j (List.mem_range.1 hj)

namespace World
variable (W : World k d runs G A ts F') {t t' : Thread k} {i i' it it' c e q q' p z j n v : Nat} {s : Spot} {fp : Fp} {o : Op Empty .thread} {l : Loc} {x : Arr} {y : Entry}
include W

/-- **A word ends as its last write leaves it.** -/
theorem final_of (h0 : x.addr k ≠ 0) (hi : i < x.len k) {w : E} {r} {j : Nat} (hw : G.ev w = .own t r j (.acc ⟨word k x i, o⟩)) (hwr : G.Writes w) (hv : G.wv w = .num v) (hlt : v < 2 ^ 32)
    (last : ∀ e, G.Writes e → G.Overlap e w → e ≠ w → G.co e w) : Final k G x i v := by
  have hb := bytesAt_word W.set h0 hi
  have hf : G.fp w = word k x i := by simp [Exec.fp, hw, Ev.fp]
  have source (e : E) (l : Loc) : (l ∈ word k x i ∧ G.Writes e ∧ G.In e l ∧ ∀ e', G.Writes e' → G.In e' l → ¬G.co e e') ↔ e = w ∧ l ∈ word k x i := by
    constructor
    · rintro ⟨hl, he, hel, hco⟩
      have hu : G.In w l := by rwa [Exec.In, hf]
      exact ⟨Classical.byContradiction fun hne => hco w hwr hu (last e he ⟨l, hel, hu⟩ hne), hl⟩
    · rintro ⟨rfl, hl⟩
      have hu : G.In e l := by rwa [Exec.In, hf]
      refine ⟨hl, hwr, hu, fun z hz hzl hco => ?_⟩
      by_cases heq : z = e
      · exact W.ha.wf.co_irrefl _ (heq ▸ hco)
      · exact W.ha.co_cycle hco (last z hz ⟨l, hzl, hu⟩ heq)
  obtain ⟨f, hfw, hl⟩ := word_spec W.set h0 hi
  have loc {j : Nat} {l : Loc} (hj : (word k x i)[j]? = some l) : k.allocLoc 1 (x.addr k + 4 * i + j) = some l := by
    rw [hfw, List.getElem?_map] at hj
    obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.1 hj
    obtain ⟨hj4, rfl⟩ := List.getElem?_eq_some_iff.1 hj'
    simp only [List.length_range] at hj4
    rw [List.getElem_range]; exact hl _ hj4
  obtain ⟨h, hu⟩ := Exec.returns_slice source hv (y := v) (by rw [hfw]; simpa using hlt) (fun l hl => W.bits (s := .gl x i) l ⟨h0, hi, hl⟩) (by
    intro j l hj
    rw [hf]
    refine ⟨⟨_, hj⟩, fun p hp => ?_⟩
    rw [Nat.add_left_cancel (KLaunch.allocLoc_inj (loc hp) (loc hj))])
  exact ⟨_, hb, fun u => ⟨hu u, fun e => e ▸ h⟩⟩

/-- **A word ends as the number that is stored there**, where all that store there store it. -/
theorem final (h0 : x.addr k ≠ 0) (hi : i < x.len k) (hlt : v < 2 ^ 32) (some : ∃ (e : E) (t : Thread k) (j : Nat), G.ev e = .own t (t, j) 0 (.acc ⟨word k x i, .write .weak v⟩))
    (all : ∀ (t : Thread k) (j : Nat) fp o, Use k runs A ts t j (.gl x i) fp o → o.writes = true → o = .write .weak v) : Final k G x i v := by
  obtain ⟨S, hS⟩ := W.fin_of (Q := fun e => ∃ (t : Thread k) (j : Nat), G.ev e = .own t (t, j) 0 (.acc ⟨word k x i, .write .weak v⟩)) fun a ⟨t, j, h⟩ => ⟨t, _, _, _, h⟩
  obtain ⟨f, hf, -⟩ := word_spec W.set h0 hi
  have hl0 : f 0 ∈ word k x i := by rw [hf]; exact List.mem_map.2 ⟨0, by simp, rfl⟩
  have facts {a} (ha : a ∈ S) : G.Writes a ∧ G.In a (f 0) := by
    obtain ⟨t, j, h⟩ := (hS a).1 ha
    exact ⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes], by simpa [Exec.In, Exec.fp, h, Ev.fp] using hl0⟩
  obtain ⟨e0, t0, j0, h0'⟩ := some
  obtain ⟨p, hp, last⟩ := last_write W.ha ⟨e0, (hS e0).2 ⟨t0, j0, h0'⟩⟩ fun a ha => facts ha
  obtain ⟨t, j, hev⟩ := (hS p).1 hp
  refine W.final_of h0 hi hev (facts hp).1 (by simp [Exec.wv, hev, Exec.acc?]) hlt fun e he ⟨l, hle, hlp⟩ hne => ?_
  have hlw : l ∈ word k x i := by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hlp
  by_cases hin : G.IsInit e
  · exact W.ha.wf.co_init e p hin (facts hp).1 ⟨l, hle, hlp⟩ hne
  obtain ⟨t', j', fp', o', hev', -, -, hu⟩ := W.use_at (s := .gl x i) ⟨h0, hi, hlw⟩ hin he hle
  have hw' : o'.writes = true := by simpa [Exec.Writes, Exec.acc?, hev'] using he
  obtain rfl := all _ _ _ _ hu hw'
  rcases hu.fp_eq with ⟨h, -⟩ | ⟨_, -, h⟩ | h
  · cases h
  · cases h
  · subst h; exact last e ((hS e).2 ⟨t', j', hev'⟩) hne

/-- **A word that no thread stores to ends as the number that it held before.** -/
theorem final_init (h0 : x.addr k ≠ 0) (hi : i < x.len k) (hlt : v < 2 ^ 32) (hv : k.Holds (x.addr k + 4 * i) 4 v)
    (none : ∀ (t : Thread k) (j : Nat) fp o, Use k runs A ts t j (.gl x i) fp o → o.writes = true → False) : Final k G x i v := by
  obtain ⟨f, hf, hl⟩ := word_spec W.set h0 hi
  have has {l : Loc} (h : l ∈ word k x i) : (Spot.gl x i).Has k l := ⟨h0, hi, h⟩
  have loc {j : Nat} {l : Loc} (hj : (word k x i)[j]? = some l) : j < 4 ∧ k.allocLoc 1 (x.addr k + 4 * i + j) = some l := by
    rw [hf, List.getElem?_map] at hj
    obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.1 hj
    obtain ⟨hj4, rfl⟩ := List.getElem?_eq_some_iff.1 hj'
    simp only [List.length_range] at hj4
    rw [List.getElem_range]; exact ⟨hj4, hl _ hj4⟩
  have bits (l : Loc) (h : l ∈ word k x i) : (G.space l).bits = 8 := W.bits (s := .gl x i) l (has h)
  -- a byte's one write is its initial value
  have source {e : E} {l : Loc} (h : l ∈ word k x i ∧ G.Writes e ∧ G.In e l ∧ ∀ e', G.Writes e' → G.In e' l → ¬G.co e e') : ∃ j : Nat, (word k x i)[j]? = some l ∧ G.ev e = .init l (.num (v / 256 ^ j % 256)) := by
    obtain ⟨hl, he, hel, -⟩ := h
    by_cases hin : G.IsInit e
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
      obtain ⟨l', v', hev⟩ := hin
      obtain rfl : l = l' := by simpa [Exec.In, Exec.fp, hev] using hel
      refine ⟨j, hj, ?_⟩
      rw [hev, W.he.initial_value hev]
      exact congrArg _ (KLaunch.Holds.init W.set.admits hv (loc hj).1 (loc hj).2)
    · obtain ⟨t, j, fp, o, hev, -, -, hu⟩ := W.use_at (has hl) hin he hel
      exact (none _ _ _ _ hu (by simpa [Exec.Writes, Exec.acc?, hev] using he)).elim
  refine ⟨_, bytesAt_word W.set h0 hi, fun w => ⟨fun h => ?_, ?_⟩⟩
  · rcases h with ⟨h, -⟩ | ⟨⟨n, hn, hlt'⟩, hb⟩
    · cases h
    cases hn
    have hlen : (word k x i).length = 4 := by rw [hf]; simp
    rw [width_sum bits, hlen] at hlt'
    have key : w % 256 ^ 4 = v := mod_of_bytes w v 4 (fun j hj => ?_) |>.trans (Nat.mod_eq_of_lt (by simpa using hlt))
    · rw [← key]; exact (Nat.mod_eq_of_lt (by simpa using hlt')).symm
    obtain ⟨l, hj'⟩ : ∃ l, (word k x i)[j]? = some l := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hl' := List.mem_of_getElem? hj'
    obtain ⟨e, he⟩ := W.he.initial l
    have hin : G.In e l := by simp [Exec.In, Exec.fp, he]
    have hw : G.Writes e := by simp [Exec.Writes, he]
    have src : l ∈ word k x i ∧ G.Writes e ∧ G.In e l ∧ ∀ e', G.Writes e' → G.In e' l → ¬G.co e e' := ⟨hl', hw, hin, fun e' hw' hl2 hco => by
      by_cases hi' : G.IsInit e'
      · obtain ⟨l2, v2, h2⟩ := id hi'
        obtain rfl : l = l2 := by simpa [Exec.In, Exec.fp, h2] using hl2
        obtain rfl := W.he.upTo.init_unique he h2
        exact W.ha.wf.co_irrefl _ hco
      · obtain ⟨t, j, fp, o, hev, -, -, hu⟩ := W.use_at (has hl') hi' hw' hl2
        exact none _ _ _ _ hu (by simpa [Exec.Writes, Exec.acc?, hev] using hw')⟩
    obtain ⟨j', hj2, hev⟩ := source src
    obtain rfl : j = j' := by have := KLaunch.allocLoc_inj (loc hj').2 (loc hj2).2; omega
    have := (hb e l src).2 j 0 (v / 256 ^ j % 256) hj' (by simp [Exec.fp, hev]) (by rw [bits l hl']; simp [Exec.wv, hev, part_eight, Exec.acc?])
    rw [bits l hl', part_eight] at this
    exact Option.some.inj this
  · rintro rfl
    exact returns_inits (fun e l h => source h) (fun j j' l h h' => by have := KLaunch.allocLoc_inj (loc h).2 (loc h').2; omega) (by rw [hf]; simpa using hlt) bits

/-! ## Nothing is left out -/

section
variable (hF : ∀ t, F' t = [])
include hF

theorem did_all (hy : y ∈ trace k (active k) t (A t)) {a as} (hi : y.item = .act a as) : ∃ i : Nat, (ts t)[i]? = some (.did y.label) := (W.path t).all (hF t) (W.fine t) hy hi

theorem wrote_all (hy : y ∈ trace k (active k) t (A t)) {R} (hi : y.item = .free R noWords) {f : Fp} (hf : R f n) :
    ∃ (i : Nat) (e : E), (ts t)[i]? = some (.free y.label) ∧ G.ev e = .own t (t, i) 0 (.acc ⟨f, .write .weak n⟩) := by
  rcases (W.path t).wrote trace_up hy hi (.inl ⟨hF t, W.fine t⟩) hf with h | ⟨i, r, h1, h2, j, h3⟩
  · exact h.elim
  · obtain ⟨e, he⟩ := W.ev_of h2 h3; exact ⟨i, e, h1, he⟩

/-! ## The tokens -/

omit hF in
theorem token_at (hi : i < (active k)) : ∃ (t : Thread k) (it q : Nat), blk k t.1 it < blocks (active k) ∧ q < 8 ∧ tk k t it q = i := by
  have hg := W.grid_pos
  have hB := W.set.host.blocks_le (active k)
  have hc : i / 1024 % k.grid.1 < k.nctas := by rw [W.set.nctas]; exact Nat.mod_lt _ hg
  have hu : i % 128 < k.nthreads := by rw [W.set.nthreads]; exact Nat.mod_lt _ (by norm_num)
  have e : blk k (i / 1024 % k.grid.1) (i / 1024 / k.grid.1) = i / 1024 := by unfold blk; rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  refine ⟨(⟨_, hc⟩, ⟨_, hu⟩), i / 1024 / k.grid.1, i / 128 % 8, by simp only [e]; omega, by omega, ?_⟩
  simp only [tk, e, tok]; omega

theorem ex_at (hb : blk k t.1 it < blocks (active k)) (hq : q < 8) (hk : tk k t it q < (active k)) :
    (Local k (ex k A t it q) ↔ Local k (id_ k (tk k t it q))) ∧ (Local k (id_ k (tk k t it q)) → ex k A t it q = id_ k (tk k t it q)) := by
  obtain ⟨m, hx⟩ := half_in W.set (A t) hb hq hk
  obtain ⟨i, hi⟩ := W.did_all hF hx rfl
  exact W.ex_eq hb hq hk hi

/-- A local token's place, reckoned. -/
theorem puts_at (hb : blk k t.1 it < blocks (active k)) (hq : q < 8) (hk : tk k t it q < (active k)) (hL : Local k (id_ k (tk k t it q))) : Puts k A ts t (pl k A t it q) (tk k t it q) := by
  have hL' := (W.ex_at hF hb hq hk).1.2 hL
  obtain ⟨m, hx⟩ := seek_in W.set (A t) hb hq hk hL'
  obtain ⟨i, hi⟩ := W.did_all hF hx rfl
  exact ⟨it, q, hb, hq, hk, hL', ⟨i, .inl hi⟩, rfl, rfl⟩

omit W hF in
/-- The division that the run chose. -/
noncomputable def _root_.Lachesis.Llama4RoutingNext.placeOf_ (k : KLaunch) (A : Thread k → Nat → List Nat) (i : Nat) : Nat := by
  classical exact if h : ∃ (z : Thread k × Nat × Nat), blk k z.1.1 z.2.1 < blocks (active k) ∧ z.2.2 < 8 ∧ tk k z.1 z.2.1 z.2.2 = i then pl k A h.choose.1 h.choose.2.1 h.choose.2.2 else 0

omit hF in
theorem place_tk (hb : blk k t.1 it < blocks (active k)) (hq : q < 8) : placeOf_ k A (tk k t it q) = pl k A t it q := by
  have h : ∃ (z : Thread k × Nat × Nat), blk k z.1.1 z.2.1 < blocks (active k) ∧ z.2.2 < 8 ∧ tk k z.1 z.2.1 z.2.2 = tk k t it q := ⟨(t, it, q), hb, hq, rfl⟩
  unfold placeOf_
  rw [dite_eq_left h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  obtain ⟨e1, e2, e3⟩ := W.tk_inj h2 hq h3
  rw [e1, e2, e3]

/-- Each local token's place is its thread's. -/
theorem place_puts (hi : i < (active k)) (hL : Local k (id_ k i)) : ∃ t, Puts k A ts t (placeOf_ k A i) i := by
  obtain ⟨t, it, q, hb, hq, rfl⟩ := W.token_at hi
  exact ⟨t, by rw [W.place_tk hb hq]; exact W.puts_at hF hb hq hi hL⟩

/-- A place's token is of the expert whose tile it is in. -/
theorem puts_expert (h : Puts k A ts t p n) (hL : Local k (id_ k n)) : Llama4RoutingNext.first k (id_ k n) ≤ p ∧ p < stop k (id_ k n) := by
  obtain ⟨it, q, hb, hq, hk, hL', hg, rfl, rfl⟩ := h
  obtain ⟨i, hg⟩ := W.seek_did hb hq hk hL' hg
  have he := (W.ex_at hF hb hq hk).2 hL
  obtain ⟨S', hS'⟩ := W.fin_of (Q := IsAdd runs G A ts (ex k A t it q)) fun a ⟨t, i, it, _, _, _, _, _, v, h, _⟩ => ⟨t, _, _, _, h⟩
  classical
  obtain ⟨a, -, S, -, -, -, b, -, -, h1, h2, h3⟩ := W.place_eq hS' hb hq hk rfl hL' hg
  rw [← he, h3]; unfold stop Llama4RoutingNext.first; omega

theorem own_ (e : Nat) (he : Local k e) : Set.BijOn (placeOf_ k A) {i | i < (active k) ∧ id_ k i = e} (Set.Ico (Llama4RoutingNext.first k e) (stop k e)) := by
  classical
  have maps : ∀ i, i < (active k) → id_ k i = e → Llama4RoutingNext.first k e ≤ placeOf_ k A i ∧ placeOf_ k A i < stop k e := fun i hi hie => by
    subst hie
    obtain ⟨t, h⟩ := W.place_puts hF hi he
    exact W.puts_expert hF h he
  have inj : ∀ i j, i < (active k) → id_ k i = e → j < (active k) → id_ k j = e → placeOf_ k A i = placeOf_ k A j → i = j := fun i j hi hie hj hje h => by
    obtain ⟨t, h1⟩ := W.place_puts hF hi (hie ▸ he)
    obtain ⟨t', h2⟩ := W.place_puts hF hj (hje ▸ he)
    rw [h] at h1
    exact (W.puts_inj h1 h2).2
  refine ⟨fun i hi => maps i hi.1 hi.2, fun i hi j hj h => inj i j hi.1 hi.2 hj.1 hj.2 h, fun p hp => ?_⟩
  obtain ⟨i, hi, h⟩ := Finset.surj_on_of_inj_on_of_card_le (s := (Finset.range ((active k))).filter fun i => id_ k i = e) (t := Finset.Ico (Llama4RoutingNext.first k e) (stop k e)) (fun i _ => placeOf_ k A i)
    (fun i hi => by simp only [Finset.mem_filter, Finset.mem_range] at hi; exact Finset.mem_Ico.2 (maps i hi.1 hi.2))
    (fun i j hi hj h => by simp only [Finset.mem_filter, Finset.mem_range] at hi hj; exact inj i j hi.1 hi.2 hj.1 hj.2 h)
    (by rw [card_tokens he, Nat.card_Ico]; unfold stop; omega) p (Finset.mem_Ico.2 hp)
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  exact ⟨i, hi, h.symm⟩

omit hF in
theorem places_in (h : Puts k A ts t p n) : p < places k := by
  obtain ⟨e, r, -, hr, rfl⟩ := W.puts_one h
  have := W.set.host.tiles_hold e
  have := W.set.host.upTo_places (e + 1)
  omega

/-- What a token's thread stores of it. -/
theorem stored_token (hb : blk k t.1 it < blocks (active k)) (hq : q < 8) (hk : tk k t it q < (active k)) {f : Fp}
    (hf : TokenRegion k (tk k t it q) (if Local k (ex k A t it q) then some (pl k A t it q) else none) f n) : ∃ (i : Nat) (e : E), G.ev e = .own t (t, i) 0 (.acc ⟨f, .write .weak n⟩) := by
  obtain ⟨m, hx⟩ := free_in W.set (A t) hb hq hk
  obtain ⟨i, e, -, he⟩ := W.wrote_all hF hx rfl hf
  exact ⟨i, e, he⟩

theorem final_placeOf (h0 : Arr.placeOf.addr k ≠ 0) (hi : i < (active k)) : Final k G .placeOf i (if Local k (id_ k i) then placeOf_ k A i else 2 ^ 32 - 1) := by
  obtain ⟨t, it, q, hb, hq, rfl⟩ := W.token_at hi
  rw [W.place_tk hb hq]
  have hL := (W.ex_at hF hb hq hi).1
  have hlt : (if Local k (id_ k (tk k t it q)) then pl k A t it q else 2 ^ 32 - 1) < 2 ^ 32 := by
    split
    · exact Nat.mod_lt _ (by norm_num)
    · norm_num
  refine W.final h0 (hi.trans_le (active_le k)) hlt ?_ fun t' j fp o hu _ => ?_
  · obtain ⟨j, e, he⟩ := W.stored_token hF hb hq hi (f := word k .placeOf (tk k t it q)) (n := if Local k (id_ k (tk k t it q)) then pl k A t it q else 2 ^ 32 - 1)
      (.inl ⟨⟨h0, rfl⟩, by simp only [hL]; split <;> rfl⟩)
    exact ⟨e, t, j, he⟩
  · obtain ⟨it', q', hb', hq', hk', -, h, rfl⟩ := at_placeOf hu
    obtain ⟨rfl, rfl, rfl⟩ := W.tk_inj hq hq' h
    simp only [hL]

theorem final_map (hx : x = .tokenAt ∨ x = .indexAt) (h0 : x.addr k ≠ 0) (hi : i < (active k)) (hL : Local k (id_ k i)) : Final k G x (placeOf_ k A i) i := by
  obtain ⟨t0, hp⟩ := W.place_puts hF hi hL
  have hpl := W.places_in hp
  have hN := W.set.host.active_lt
  have hlen : x.len k = places k := by rcases hx with rfl | rfl <;> rfl
  refine W.final h0 (by rw [hlen]; exact hpl) (by omega) ?_ fun t' j fp o hu _ => ?_
  · obtain ⟨t, it, q, hb, hq, rfl⟩ := W.token_at hi
    have hL' := (W.ex_at hF hb hq hi).1.2 hL
    rw [W.place_tk hb hq] at hpl ⊢
    obtain ⟨j, e, he⟩ := W.stored_token hF hb hq hi (f := word k x (pl k A t it q)) (n := tk k t it q)
      (.inr ⟨_, by rw [ite_eq_left hL'], hpl, by rcases hx with rfl | rfl <;> simp [Word, h0], rfl⟩)
    exact ⟨e, t, j, he⟩
  · rcases hx with rfl | rfl
    · rcases at_tokenAt hu with ⟨n, h, rfl⟩ | ⟨z, h1, h2, h3, -⟩
      · rw [(W.puts_inj h hp).2]
      · exact (W.apart hp h1 h2 h3).elim
    · obtain ⟨n, h, rfl⟩ := at_indexAt hu
      rw [(W.puts_inj h hp).2]

/-! ## The tiles -/

/-- Each tile of an expert is one that a thread comes to. -/
theorem tile_at (he : e < experts k) (hj : j < tilesOf k e) : ∃ (t : Thread k) (b m : Nat), t.2.val = e ∧ Tile k t.1 (cnt k t.2 (A t)) (off k t.2 (A t)) b (upTo k e + j) ∧
    (⟨14, 2, m, .free (TileRegion k t.1 t.2 (cnt k t.2 (A t)) (off k t.2 (A t))) noWords⟩ : Entry) ∈ trace k (active k) t (A t) := by
  have hE := W.set.host.experts_
  have hg := W.grid_pos
  have hc : j % k.grid.1 < k.nctas := by rw [W.set.nctas]; exact Nat.mod_lt _ hg
  obtain ⟨t, h1, rfl⟩ : ∃ t : Thread k, t.1.val = j % k.grid.1 ∧ t.2.val = e := ⟨(⟨_, hc⟩, ⟨e, by rw [W.set.nthreads]; omega⟩), rfl, rfl⟩
  have hx : (⟨9, 1, 7, .act (.ld 4 [sh tempVar t.1 0, sh tempVar t.1 1, sh tempVar t.1 2, sh tempVar t.1 3]) (A t 9)⟩ : Entry) ∈ trace k (active k) t (A t) := trace_head (by simp [headE])
  obtain ⟨i, hi⟩ := W.did_all hF hx rfl
  have ho := W.off_eq hi
  have hn := W.cnt_eq (t := t) (W.heard_past hi (s := 5) (by simp) le_rfl).1
  have l2 := W.set.host.upTo_lt (t.2 + 1)
  have l3 := W.set.host.upTo_le (t.2 + 1)
  have c1 : k.grid.1 ≤ 1024 := by rw [W.set.host.grid1]; omega
  have ej : t.1.val + j / k.grid.1 * k.grid.1 = j := by rw [h1, Nat.mul_comm]; exact Nat.mod_add_div _ _
  rw [upTo_succ] at l2 l3
  refine ⟨t, j / k.grid.1, _, rfl, ⟨by rw [ej]; omega, by rw [ej, ho]; omega, by omega, fun b hb => ?_, ?_⟩, trace_head (by simp [headE, he]; rfl)⟩
  · have := Nat.mul_le_mul_right k.grid.1 hb
    rw [hn, W.set.host.up_tokensOf, toInt_small (by omega), toInt_small (by omega)]
    omega
  · rw [ho]
    have := W.set.cta t
    omega

theorem stored_tile (he : e < experts k) (hj : j < tilesOf k e) : ∃ (t : Thread k) (i : Nat), t.2.val = e ∧ Mine k A ts t i (upTo k e + j) ∧
    ∀ f n, TileWords k t.2 (cnt k t.2 (A t)) (off k t.2 (A t)) (upTo k e + j) (padFrom k (cnt k t.2 (A t)) (off k t.2 (A t)) (upTo k e + j)) f n → ∃ (i : Nat) (e : E), G.ev e = .own t (t, i) 0 (.acc ⟨f, .write .weak n⟩) := by
  obtain ⟨t, b, m, rfl, hm, hx⟩ := W.tile_at hF he hj
  have hb : Arr.batch.addr k ≠ 0 := fun e => by have := W.set.host.given _ e; simp at this
  obtain ⟨i, e, h1, -⟩ := W.wrote_all hF hx rfl ⟨b, _, hm, .inl ⟨⟨hb, rfl⟩, rfl⟩⟩
  exact ⟨t, i, rfl, ⟨he, h1, b, hm⟩, fun f n hf => let ⟨i, e, _, h⟩ := W.wrote_all hF hx rfl ⟨b, _, hm, hf⟩; ⟨i, e, h⟩⟩

omit hF in
theorem tile_lt (he : e < experts k) (hj : j < tilesOf k e) : upTo k e + j < upTo k (experts k) ∧ upTo k (experts k) ≤ tilesMost k := by
  have := upTo_mono (k := k) (show e + 1 ≤ experts k from he)
  rw [upTo_succ] at this
  exact ⟨by omega, W.set.host.upTo_le _⟩

theorem final_batch (he : e < experts k) (hj : j < tilesOf k e) : Final k G .batch (upTo k e + j) (e - start k) := by
  have hb : Arr.batch.addr k ≠ 0 := fun e => by have := W.set.host.given _ e; simp at this
  obtain ⟨h1, h2⟩ := W.tile_lt he hj
  obtain ⟨t, i, rfl, hm, hw⟩ := W.stored_tile hF he hj
  have hL : Local k t.2 := by
    by_contra hn
    have h0 : tokensOf k t.2 = 0 := ite_eq_right hn
    have hT : 0 < tile k := W.set.host.tile_pos
    rw [tilesOf, h0, Nat.div_eq_of_lt (by omega)] at hj; omega
  have hE := W.set.host.experts_
  have hv : batchOf k t.2 = t.2 - start k := by have := hL.1; unfold batchOf ofInt; omega
  rw [← hv]
  refine W.final hb (by change _ < tilesMost k; omega) batchOf_lt ?_ fun t' j' fp o hu _ => ?_
  · obtain ⟨i, e, h⟩ := hw _ _ (.inl ⟨⟨hb, rfl⟩, rfl⟩); exact ⟨e, t, i, h⟩
  · obtain ⟨h, rfl⟩ := at_batch hu
    rw [W.mine_inj h hm]

theorem final_limit (he : e < experts k) (hj : j < tilesOf k e) : Final k G .limit (upTo k e + j) (min ((upTo k e + j + 1) * tile k) (stop k e)) := by
  have hb : Arr.limit.addr k ≠ 0 := fun e => by have := W.set.host.given _ e; simp at this
  obtain ⟨h1, h2⟩ := W.tile_lt he hj
  obtain ⟨t, i, rfl, hm, hw⟩ := W.stored_tile hF he hj
  rw [← (W.mine_limit hm).1]
  refine W.final hb (by change _ < tilesMost k; omega) limitOf_lt ?_ fun t' j' fp o hu _ => ?_
  · obtain ⟨i, e, h⟩ := hw _ _ (.inr (.inl ⟨⟨hb, rfl⟩, rfl⟩)); exact ⟨e, t, i, h⟩
  · obtain ⟨h, rfl⟩ := at_limit hu
    obtain rfl := W.mine_inj h hm; rfl

theorem final_unused (h0 : Arr.tokenAt.addr k ≠ 0) (he : e < experts k) (h1 : stop k e ≤ p) (h2 : p < Llama4RoutingNext.first k (e + 1)) : Final k G .tokenAt p (2 ^ 32 - 1) := by
  have hT : 0 < tile k := W.set.host.tile_pos
  have hpl := W.set.host.upTo_places (e + 1)
  unfold stop Llama4RoutingNext.first at h1; unfold Llama4RoutingNext.first at h2
  have hz1 := Nat.div_add_mod p (tile k)
  have hz2 := Nat.mod_lt p hT
  rw [Nat.mul_comm] at hz1
  have hz3 : p / tile k < upTo k (e + 1) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)
  have hz4 : upTo k e ≤ p / tile k := (Nat.le_div_iff_mul_le hT).2 (by omega)
  rw [upTo_succ] at hz3
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hz4
  obtain ⟨t, i, rfl, hm, hw⟩ := W.stored_tile hF (j := j) he (by omega)
  have hs : (upTo k t.2 + j + 1) * tile k = (upTo k t.2 + j) * tile k + tile k := Nat.succ_mul _ _
  rw [hj] at hz1
  have h3 : p < (upTo k t.2 + j + 1) * tile k := by omega
  have h4 : padFrom k (cnt k t.2 (A t)) (off k t.2 (A t)) (upTo k t.2 + j) ≤ p := by
    rw [(W.mine_limit hm).2]; unfold stop Llama4RoutingNext.first; omega
  refine W.final h0 (by change _ < places k; omega) (by norm_num) ?_ fun t' j' fp o hu _ => ?_
  · obtain ⟨i, e, h⟩ := hw _ _ (.inr (.inr ⟨p, h4, h3, ⟨h0, rfl⟩, rfl⟩)); exact ⟨e, t, i, h⟩
  · rcases at_tokenAt hu with ⟨n, h, -⟩ | ⟨z, -, -, -, rfl⟩
    · exact (W.apart h hm h4 h3).elim
    · rfl

/-! ## The totals -/

omit hF in
theorem tot_eq (hg : (ts t)[i]? = some (.did 9)) : tot (A t) = upTo k (experts k) := by
  have h0 := W.temp_told hg (j := 0) (by omega)
  have h1 := W.temp_told hg (j := 1) (by omega)
  have h2 := W.temp_told hg (j := 2) (by omega)
  have h3 := W.temp_told hg (j := 3) (by omega)
  have m0 := upTo_mono (k := k) (show 0 ≤ 32 by omega)
  have m1 := upTo_mono (k := k) (show 32 ≤ 64 by omega)
  have m2 := upTo_mono (k := k) (show 64 ≤ 96 by omega)
  have m3 := upTo_mono (k := k) (show 96 ≤ 128 by omega)
  have l3 := W.set.host.upTo_lt 128
  have e0 : upTo k 0 = 0 := rfl
  rw [← W.set.host.upTo_top W.set.host.experts_]
  unfold tot total
  rw [h0, h1, h2, h3]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd] at *
  omega

/-- A thread is chosen for the totals. -/
theorem someone : ∃ (t : Thread k) (m : Nat), (⟨13, 2, m, .free (SizeRegion k (tot (A t))) noWords⟩ : Entry) ∈ trace k (active k) t (A t) := by
  have hc : 0 < k.nctas := by rw [W.set.nctas]; exact W.grid_pos
  have at_ {u : Nat} (hu : u < 128) : ∃ t : Thread k, t.1.val = 0 ∧ t.2.val = u := ⟨(⟨0, hc⟩, ⟨u, by rw [W.set.nthreads]; exact hu⟩), rfl, rfl⟩
  obtain ⟨t, h1, h2⟩ := at_ (u := 96 + k.leader 0 3 full % 32) (by omega)
  have hw : t.2.val / 32 = 3 := by omega
  obtain ⟨i, hi⟩ := W.did_all hF (t := t) (y := ⟨0, 0, 0, .act (.shfl 3 (t.2.val / 32) 0) (A t 0)⟩) List.mem_cons_self rfl
  have told : ans (A t) 0 = 3 := by rw [ans, W.told t i hi, List.headD_cons, hw]
  have led : k.leader 0 3 full % 32 = t.2.val % 32 := by omega
  exact ⟨t, 9, trace_head (by simp [headE, h1, hw, told, led])⟩

theorem final_totals : Final k G .size 0 (Llama4RoutingNext.first k (experts k)) ∧ Final k G .tiles 0 (upTo k (experts k)) := by
  have hs : Arr.size.addr k ≠ 0 := fun e => by have := W.set.host.given _ e; simp at this
  have hz : Arr.tiles.addr k ≠ 0 := fun e => by have := W.set.host.given _ e; simp at this
  have e (t : Thread k) : tot (A t) = upTo k (experts k) := by
    obtain ⟨i, hi⟩ := W.did_all hF (t := t) (y := ⟨9, 1, 7, .act (.ld 4 [sh tempVar t.1 0, sh tempVar t.1 1, sh tempVar t.1 2, sh tempVar t.1 3]) (A t 9)⟩) (trace_head (by simp [headE])) rfl
    exact W.tot_eq hi
  have p1 := W.set.host.upTo_places (experts k)
  have p2 := W.set.host.places_lt
  have p3 := W.set.host.upTo_lt (experts k)
  have ef (t : Thread k) : tot (A t) * tile k % 2 ^ 32 = Llama4RoutingNext.first k (experts k) := by rw [e, Llama4RoutingNext.first]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨t, m, hx⟩ := W.someone hF
  constructor
  · refine W.final hs Nat.one_pos (by unfold Llama4RoutingNext.first; omega) ?_ fun t' j fp o hu _ => ?_
    · obtain ⟨i, e', -, h⟩ := W.wrote_all hF hx rfl (.inl ⟨⟨hs, rfl⟩, rfl⟩)
      rw [ef] at h; exact ⟨e', t, i, h⟩
    · rw [(at_size hu).2.2, ef]
  · refine W.final hz Nat.one_pos (by omega) ?_ fun t' j fp o hu _ => ?_
    · obtain ⟨i, e', -, h⟩ := W.wrote_all hF hx rfl (.inr ⟨⟨hz, rfl⟩, rfl⟩)
      rw [e] at h; exact ⟨e', t, i, h⟩
    · rw [(at_tiles hu).2.2, e]

open Classical in
theorem final_counts (he : e < experts k) : Final k G .counts (experts k + e) (tokensOf k e) := by
  have h0 := given_counts W.set.host
  have hi : experts k + e < Arr.counts.len k := by change _ < 2 * _; omega
  have hE := W.set.host.experts_
  obtain ⟨S, hS⟩ := W.fin_of (Q := IsAdd runs G A ts e) fun a ⟨t, i, it, _, _, _, _, _, v, h, _⟩ => ⟨t, _, _, _, h⟩
  have T := W.add_tally hS he
  -- no active token, and no block: nobody adds
  rcases Nat.eq_zero_or_pos (active k) with ha0 | ha0
  · have hb0 : blocks (active k) = 0 := by rw [ha0]; rfl
    rw [show tokensOf k e = 0 by unfold tokensOf; rw [ha0]; split <;> rfl]
    refine W.final_init h0 hi (by norm_num) (W.set.host.counts e he).2 fun t j fp o hu ho => ?_
    rcases at_counts hu with ⟨h1, h2, -⟩ | ⟨it, v, hb, -⟩ <;> omega
  -- a block's addition
  have block (b : Nat) (hb : b < blocks (active k)) : ∃ a ∈ S, blockOf G ts a = b := by
    have hg := W.grid_pos
    have hc : b % k.grid.1 < k.nctas := by rw [W.set.nctas]; exact Nat.mod_lt _ hg
    obtain ⟨t, h1, rfl⟩ : ∃ t : Thread k, t.1.val = b % k.grid.1 ∧ t.2.val = e := ⟨(⟨_, hc⟩, ⟨e, by rw [W.set.nthreads]; omega⟩), rfl, rfl⟩
    have hbl : blk k t.1 (b / k.grid.1) = b := by unfold blk; rw [h1, Nat.mul_comm]; exact Nat.mod_add_div _ _
    obtain ⟨m, -, hx, -⟩ := tally_in (t := t) (it := b / k.grid.1) W.set (A t) (by rw [hbl]; exact hb) he
    obtain ⟨i, hi⟩ := W.did_all hF hx rfl
    obtain ⟨a, v, ha, hv, hacc⟩ := W.ran_atom hx rfl hi
    refine ⟨a, (hS a).2 ⟨t, i, _, rfl, he, by rw [hbl]; exact hb, hi, W.round_of hx (.inl hi), v, ha, hacc⟩, ?_⟩
    simp only [blockOf, ha, labelOf, hi]
    rw [show (base (b / k.grid.1) + 21 - 41) / 100 = b / k.grid.1 by unfold base; omega, hbl]
  obtain ⟨a0, ha0, -⟩ := block 0 (by unfold blocks; omega)
  obtain ⟨p, hp, last⟩ := T.last W.ha ⟨a0, ha0⟩
  have hsum : ∑ a ∈ S, amount G a = tokensOf k e := by
    by_cases hL : Local k e
    · rw [← card_tokens hL, Finset.card_eq_sum_card_fiberwise (f := (· / 1024)) (t := Finset.range (blocks (active k))) (fun i hi => ?_)]
      · refine Finset.sum_bij (fun a _ => blockOf G ts a) (fun a ha => ?_) (fun a ha b hb h => W.add_inj hS hL ha hb h) (fun b hb => ?_) (fun a ha => ?_)
        · obtain ⟨t, i, it, v, -, h, -, -, h2, -⟩ := W.fact_add ((hS a).1 ha) hL
          rw [h2]; exact Finset.mem_range.2 h
        · obtain ⟨a, ha, h⟩ := block b (Finset.mem_range.1 hb); exact ⟨a, ha, h⟩
        · obtain ⟨t, i, it, v, -, -, -, -, h2, h3⟩ := W.fact_add ((hS a).1 ha) hL
          rw [h3, h2]
          unfold inBlock
          rw [Finset.filter_filter]
          congr 1; ext i; simp only [Finset.mem_filter]; tauto
      · have := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1
        have h := W.set.host.blocks_le (active k)
        simp only [Finset.coe_range, Set.mem_Iio]; omega
    · rw [show tokensOf k e = 0 from ite_eq_right hL]
      refine Finset.sum_eq_zero fun a ha => ?_
      obtain ⟨t, i, it, rfl, -, hb, hg, hr, v, hev, -⟩ := (hS a).1 ha
      obtain ⟨S', hS'⟩ := W.fin_of (Q := IsTick runs G A ts t.1 it t.2) fun a ⟨t, i, q, _, _, _, _, _, _, _, v, h, _⟩ => ⟨t, _, _, _, h⟩
      have hS0 : S' = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => by
        obtain ⟨_, _, _, -, -, -, h, -⟩ := (hS' a).1 ha; exact hL h
      obtain ⟨m, hx, -⟩ := tally_in (t := t) W.set (A t) hb he
      obtain ⟨j, hj⟩ := W.did_all hF hx rfl
      have h1 := W.sum_told hS' hb rfl rfl he hj
      rw [hS0, Finset.card_empty] at h1
      have : amount G a = ans (A t) (base it + 20) % 2 ^ 32 := by simp [amount, hev, plusOp]
      rw [this, h1]; norm_num
  have hlt : tokensOf k e < 2 ^ 32 := (tokensOf_le e).trans_lt (W.set.host.active_lt.trans (by norm_num))
  have hw := T.written W.ha hp last
  rw [hsum, Nat.zero_add, Nat.mod_eq_of_lt hlt] at hw
  obtain ⟨t, i, it, -, -, -, -, -, v, hev, -⟩ := (hS p).1 hp
  have ho := own_writes hev
  refine W.final_of h0 hi hev ho.1 hw hlt fun a ha ⟨l, hla, hlp⟩ hne => ?_
  by_cases hin : G.IsInit a
  · exact W.ha.wf.co_init a p hin ho.1 ⟨l, hla, hlp⟩ hne
  obtain ⟨t', j', fp', o', hev', -, hacc', hu⟩ := W.use_at (s := .gl .counts (experts k + e)) ⟨h0, hi, (ho.2.2.2 l).1 hlp⟩ hin ha hla
  rcases at_counts hu with ⟨h1, h2, -⟩ | ⟨it2, v2, hb2, h1, h2, h3, h4, -, h5, h6⟩
  · omega
  · obtain rfl : e = t'.2.val := by omega
    subst h5 h6
    exact last a ((hS a).2 ⟨t', j', it2, rfl, he, hb2, h4, h3, v2, hev', hacc'⟩) hne

theorem result : Result k G (placeOf_ k A) where
  own := W.own_ hF
  placeOf h0 i hi := W.final_placeOf hF h0 hi
  tokenAt h0 i hi hL := W.final_map hF (.inl rfl) h0 hi hL
  unused h0 e he p h1 h2 := W.final_unused hF h0 he h1 h2
  indexAt h0 i hi hL := W.final_map hF (.inr rfl) h0 hi hL
  batch e he j hj := W.final_batch hF he hj
  limit e he j hj := W.final_limit hF he hj
  tiles := (W.final_totals hF).2
  size := (W.final_totals hF).1
  counts e he := W.final_counts hF he
end

/-- **Nothing else is written.** -/
theorem confined : Confined k G := by
  intro e l hw hi hl hb
  obtain ⟨t, i, s, fp, o, hev, hf, hs, -, hu⟩ := W.use hi (.inr hw) hl (.inr hw) hb
  have ho : o.writes = true := by simpa [Exec.Writes, Exec.acc?, hev] using hw
  have hL := hs l hf
  have hT : 0 < tile k := W.set.host.tile_pos
  have up {e : Nat} (he : e < experts k) := upTo_mono (k := k) (show e + 1 ≤ experts k from he)
  have mine {i z : Nat} (h : Mine k A ts t i z) : z < upTo k (experts k) := by
    obtain ⟨x, h1, h2, -⟩ := W.mine_eq h
    have := up h.1
    rw [upTo_succ] at this; omega
  have loc {e : Nat} (h : Local k e) : e < experts k := by have := W.set.host.locals_; have := h.2; omega
  cases s with
  | par => rcases hu.fp_eq with ⟨-, h⟩ | ⟨_, h, -⟩ | h
           · rw [ho] at h; cases h
           · cases h
           · subst h; cases hf
  | sh v c j => obtain ⟨_, _, rfl⟩ := mem_sh.1 hL; cases hb
  | gl x j =>
    obtain ⟨h0, hj, hlw⟩ := hL
    refine ⟨x, j, h0, ?_, mem_gl hlw⟩
    cases x with
    | live => exact (at_live hu).elim
    | packed => rw [at_packed hu] at ho; cases ho
    | counts =>
      rcases at_counts hu with ⟨-, -, h⟩ | ⟨it, v, -, h1, h2, -⟩
      · rw [ho] at h; cases h
      · change experts k ≤ j ∧ j < 2 * experts k; omega
    | size => exact (at_size hu).1
    | tiles => exact (at_tiles hu).1
    | placeOf => obtain ⟨it, q, -, -, hk, -, rfl, -⟩ := at_placeOf hu; exact hk
    | batch => exact mine (at_batch hu).1
    | limit => exact mine (at_limit hu).1
    | indexAt =>
      obtain ⟨n, h, -⟩ := at_indexAt hu
      obtain ⟨e, r, -, hr, rfl⟩ := W.puts_one h
      exact ⟨e, by unfold Llama4RoutingNext.first; omega, by unfold stop Llama4RoutingNext.first; omega⟩
    | tokenAt =>
      change j < Llama4RoutingNext.first k (experts k)
      unfold Llama4RoutingNext.first
      rcases at_tokenAt hu with ⟨n, h, -⟩ | ⟨z, h1, -, h3, -⟩
      · obtain ⟨e, r, hL, hr, rfl⟩ := W.puts_one h
        have h1 := W.set.host.tiles_hold e
        have h2 := Nat.mul_le_mul_right (tile k) (up (loc hL))
        omega
      · have := Nat.mul_le_mul_right (tile k) (show z + 1 ≤ _ from mine h1)
        omega
end World

/-- **The bounds that `E-bound-store` added skip nothing**: every place that a run gives lies within the map, every expert's tile within the tiles' arrays, and a tile's tokens end no earlier than it begins. -/
theorem Result.in_bounds {k : KLaunch} {G : Exec (ids (Fin k.nctas × Fin k.nthreads) Nat Nat Loc) E} {place : Nat → Nat} (h : Contract k) (r : Result k G place) :
    (∀ i < active k, Local k (id_ k i) → place i < places k) ∧
      ∀ e < experts k, ∀ j < tilesOf k e, upTo k e + j < tilesMost k ∧ (upTo k e + j) * tile k ≤ min ((upTo k e + j + 1) * tile k) (stop k e) := by
  have hT : 0 < tile k := h.tile_pos
  refine ⟨fun i hi hL => ?_, fun e he j hj => ⟨?_, ?_⟩⟩
  · have h1 := ((r.own _ hL).mapsTo ⟨hi, rfl⟩).2
    have h2 := h.tiles_hold (id_ k i)
    have h3 := h.upTo_places (id_ k i + 1)
    unfold stop first at h1; omega
  · have h1 := h.upTo_le (e + 1)
    rw [upTo_succ] at h1; omega
  · have h1 : j * tile k ≤ tokensOf k e := by
      have h2 := Nat.div_mul_le_self (tokensOf k e + tile k - 1) (tile k)
      have h3 := Nat.mul_le_mul_right (tile k) (show j + 1 ≤ (tokensOf k e + tile k - 1) / tile k from hj)
      rw [Nat.succ_mul] at h3; omega
    refine le_min (Nat.mul_le_mul_right _ (Nat.le_succ _)) ?_
    unfold stop first; rw [Nat.add_mul]; omega

/-- **What the kernel computes.** -/
theorem results : Results := by
  intro k d hd hc hk runs hr E G he ha
  have h : Setup k d := ⟨hc, hk, Decoded.of hd⟩
  replace hr := hr.runs (defined h) he ha
  constructor
  · choose z hz using hr.1
    obtain ⟨A, ts, F', W, -⟩ := world h hr he ha z hz
    exact W.confined
  · intro hdone
    choose z hz hx using Prog.Complete.run hdone (Prog.Complete.not_cancels hdone (noCancel h))
    obtain ⟨A, ts, F', W, hb⟩ := world h hr he ha z hz
    exact ⟨_, W.result fun t => (hb t).2.elim (·.2) fun ⟨r, y, hv⟩ => (exited_noStep (hx t) hv).elim⟩
#print axioms results
end Lachesis.Llama4RoutingNext

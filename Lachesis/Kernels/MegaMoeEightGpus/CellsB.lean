import Kernels.MegaMoeEightGpus.CellsRec

/-! # Who is at the allocator's word and at the byte of the hand-over -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j c : Nat} {e : W.E} {l : Loc}

theorem AllocRest.one {rest : List (List (Ev Loc))} (h : AllocRest t l rest) {q : Nat} {st : List (Ev Loc)} (hq : rest[q]? = some st) : ∃ y, st = [.acc y] := by
  have h8 := List.mem_of_getElem? hq
  cases h with
  | lane v => simp only [List.mem_cons, List.not_mem_nil, or_false] at h8; exact ⟨_, h8⟩
  | odd => simp only [List.mem_cons, List.not_mem_nil, or_false] at h8; rcases h8 with h8 | h8 | h8 | h8 | h8 <;> exact ⟨_, h8⟩
  | even b v0 v2 v3 v4 v5 cs m _ _ _ _ _ hm =>
    rcases hm with rfl | ⟨v, rfl⟩ <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at h8
    · rcases h8 with (h8 | h8 | h8 | h8 | h8) | h8 | h8 <;> exact ⟨_, h8⟩
    · rcases h8 with ((h8 | h8 | h8 | h8 | h8) | h8) | h8 | h8 <;> exact ⟨_, h8⟩

/-- **An access of the allocation's line behind the warp's meeting**, `q` stages on: by whom, and what. -/
inductive AllocAcc (t : Thread k) (l : Loc) : Nat → Access Loc Empty .thread → Prop
  | want (v : Val) : ln t = 0 → rk t = 1 → AllocAcc t l 0 (handA k (ld t.1) .ne v)
  | col1 (v : Val) : ln t = 0 → rk t = 1 → AllocAcc t l 1 (colA k t.1 (v.loaded 1 0 - 1))
  | took : ln t = 0 → rk t = 1 → AllocAcc t l 2 (giveA k (ld t.1) 0)
  | grant (b : Nat) (v : Val) : ln t = 0 → rk t = 0 → ((Cond.room 16).eval v = some true → v.fits b 16) → AllocAcc t l 0 (grantA k (ld t.1) b v)
  | cells (b : Nat) (cs : List Loc) (v : Val) : ln t = 0 → rk t = 0 → (∀ l ∈ cs, ∃ c x y, l = k.own (.cell c x y)) → (b = 0 → ∀ l, l ∈ cs ↔ CellOf k (ld t.1) l ∨ CellOf k (ld t.1 + 1) l) → AllocAcc t l 1 ⟨cs, .rmw .weak (.alloc b 16) none v⟩
  | free (v : Val) : ln t = 0 → rk t = 0 → AllocAcc t l 2 (handA k (ld t.1) .eq v)
  | give (b : Nat) : ln t = 0 → rk t = 0 → AllocAcc t l 3 (giveA k (ld t.1) (b + 1))
  | col0 (b : Nat) : ln t = 0 → rk t = 0 → AllocAcc t l 4 (colA k t.1 b)
  | gone (v : Val) : ln t = 0 → rk t = 0 → AllocAcc t l 5 (handA k (ld t.1) .eq v)
  | last (q : Nat) (v : Val) : ln t = 0 → AllocAcc t l q (lastA l v)
  | all (q : Nat) (v : Val) : AllocAcc t l q (allA l v)

theorem AllocRest.acc {rest : List (List (Ev Loc))} (h : AllocRest t l rest) {q : Nat} {b : Access Loc Empty .thread} (hq : rest[q]? = some [.acc b]) : AllocAcc t l q b := by
  cases h with
  | lane v h0 =>
    match q, hq with
    | 0, hq => cases hq; exact .all _ _
    | q + 1, hq => simp at hq
  | odd v0 v1 v2 h0 h1 =>
    match q, hq with
    | 0, hq => cases hq; exact .want _ h0 h1
    | 1, hq => cases hq; exact .col1 _ h0 h1
    | 2, hq => cases hq; exact .took h0 h1
    | 3, hq => cases hq; exact .last _ _ h0
    | 4, hq => cases hq; exact .all _ _
    | q + 5, hq => simp at hq
  | even a v0 v2 v3 v4 v5 cs m h0 h1 hg hc hc2 hm =>
    match q with
    | 0 => cases hq; exact .grant _ _ h0 h1 hg
    | 1 => cases hq; exact .cells _ _ _ h0 h1 hc hc2
    | 2 => cases hq; exact .free _ h0 h1
    | 3 => cases hq; exact .give _ h0 h1
    | 4 => cases hq; exact .col0 _ h0 h1
    | q + 5 =>
      rcases hm with rfl | ⟨v, rfl⟩
      · match q, hq with
        | 0, hq => cases hq; exact .last _ _ h0
        | 1, hq => cases hq; exact .all _ _
        | q + 2, hq => simp at hq
      · match q, hq with
        | 0, hq => cases hq; exact .gone _ h0 h1
        | 1, hq => cases hq; exact .last _ _ h0
        | 2, hq => cases hq; exact .all _ _
        | q + 3, hq => simp at hq

namespace World
theorem in_runs {y : Ev Loc} (h : W.H.ev e = .own t (t, i) j y) : i < (W.runs t).length := by
  obtain ⟨_, _, _, h1, h2, -⟩ := own_pos h; cases h1; exact (List.getElem?_eq_some_iff.1 h2).1

/-- The allocation and the free start nothing. -/
theorem no_unit {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k t) (W.st t i) rc (W.st t (i + 1))) (hpc : W.pc t i = 146 ∨ W.pc t i = 5771) : rc.unit = [] := by
  rcases hpc with hpc | hpc
  · obtain ⟨g1, g2, g3⟩ := at146 hr hpc
    obtain ⟨_, _, _, _, _, h, -⟩ := alloc_rest W.set (W.nx hr) hv g1 g2 g3
    exact meet_unit h
  · obtain ⟨g1, g2, g3⟩ := at5771 hr hpc
    obtain ⟨_, _, _, _, _, h, -⟩ := dealloc_rest W.set (W.nx hr) hv g1 g2 g3
    exact meet_unit h

/-- **An event of the allocation's line**, elsewhere than at its warp's meeting. -/
theorem alloc_ev {b : Access Loc Empty .thread} (he : W.H.ev e = .own t (t, i) j (.acc b)) (hpc : W.pc t i = 146) (hb : ∀ c w m n, b.fp ≠ [k.own (.meet c w m n)]) :
    ∃ j', j = j' + 2 ∧ AllocAcc t (k.own (.meet t.1 (wp t) full (W.st t i).meets)) j' b := by
  obtain ⟨i', m, rc, h1, hr, hm⟩ := own_pos he
  cases h1
  obtain ⟨hl, ha, hn⟩ := at146 hr hpc
  obtain ⟨x, told, pick, rest, ok, h1, h2⟩ := alloc_rest W.set (W.nx hr) (valid_of_ev he (by simp) hr) hl ha hn
  rw [env_meet] at h2
  rcases meet_stages h1 hm with h3 | ⟨h3, h4⟩
  · rw [env_meet] at h3; exact absurd h3 (hb _ _ _ _)
  · obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
    obtain ⟨y, rfl⟩ := h2.one h5
    refine ⟨j - 2, by omega, h2.acc ?_⟩
    rw [h5]
    rcases m with _ | m
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h6; rw [h6]
    · simp at h6

/-- **An event of the free's line**, elsewhere than at its warp's meeting. -/
theorem free_ev {b : Access Loc Empty .thread} (he : W.H.ev e = .own t (t, i) j (.acc b)) (hpc : W.pc t i = 5771) (hb : ∀ c w m n, b.fp ≠ [k.own (.meet c w m n)]) :
    (∃ v, b = waitA k (ld t.1) (1 - rk t) v) ∨ ln t = 0 ∧ j = 2 ∧ ((∃ v, b = freeA k (ld t.1) (rk t) v) ∨ ∃ cs v, b = ⟨cs, .rmw .weak (.dealloc (rk t) 0 16) none v⟩ ∧ ∀ l, l ∈ cs ↔ CellOf k t.1 l) := by
  obtain ⟨i', m, rc, h1, hr, hm⟩ := own_pos he
  cases h1
  obtain ⟨hl, ha, hn⟩ := at5771 hr hpc
  obtain ⟨x, told, pick, rest, ok, h1, h2⟩ := dealloc_rest W.set (W.nx hr) (valid_of_ev he (by simp) hr) hl ha hn
  rcases meet_stages h1 hm with h3 | ⟨h3, h4⟩
  · rw [env_meet] at h3; exact absurd h3 (hb _ _ _ _)
  obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
  have h6 := List.mem_of_getElem? h6
  have wait : ∀ {m : List (List (Ev Loc))}, (m = [] ∨ ∃ v, m = [[.acc (waitA k (ld t.1) (1 - rk t) v)]]) → st ∈ m → ∃ v, b = waitA k (ld t.1) (1 - rk t) v := fun hm h => by
    rcases hm with rfl | ⟨v, rfl⟩
    · cases h
    · rw [List.mem_singleton.1 h, List.mem_singleton] at h6; cases h6; exact ⟨_, rfl⟩
  cases h2 with
  | lane _ _ hm => exact .inl (wait hm (List.mem_of_getElem? h5))
  | lead v0 v1 cs m h0 hcs hm =>
    cases hj : j - 2 with
    | zero =>
      rw [hj] at h5; cases h5
      simp only [List.mem_cons, Ev.acc.injEq, List.not_mem_nil, or_false] at h6
      refine .inr ⟨h0, by omega, ?_⟩
      rcases h6 with rfl | rfl
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, _, rfl, hcs⟩
    | succ q => rw [hj] at h5; exact .inl (wait hm (List.mem_of_getElem? (by simpa using h5)))

/-- Who is at a place that only the lines `Ls` touch is a thread's own event at one of them, if they start nothing. -/
theorem at_line {l : Front.Loc} (hh : ∀ i b, l ≠ .heap i b) {Ls : List Nat} (hL : ∀ p ∈ Ls, p = 146 ∨ p = 5771) {NB : Loc → Prop} (hnb : ¬NB (k.own l)) (foot : ∀ {t : Thread k} {i : Nat} {rc : Rec}, (W.runs t)[i]? = some rc → W.pc t i ∉ Ls → Valid (env k t) (W.st t i) rc (W.st t (i + 1)) → AllIn NB rc)
    (hl : W.H.In e (k.own l)) (hi : ¬W.H.IsInit e) (hm : ∀ c w m n, l ≠ .meet c w m n) : ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev e = .own t (t, i) j (.acc b) ∧ k.own l ∈ b.fp ∧ W.pc t i ∈ Ls := by
  rcases mine hl hh with ⟨v, h⟩ | ⟨t, -, ⟨i, j, y, h, hy⟩ | ⟨i0, b, n, x, h, hb, h0⟩⟩
  · exact absurd ⟨_, _, h⟩ hi
  · obtain ⟨i', n, rc, h1, hr, hx⟩ := own_pos h
    cases h1
    have hv := valid_of_ev h (by rintro rfl; cases hy) hr
    cases y with
    | acc b =>
      refine ⟨t, i, j, b, h, hy, by_contra fun hpc => ?_⟩
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
      exact hnb ((foot hr hpc hv).2 st (List.mem_of_getElem? h1) b (List.mem_of_getElem? h2) _ hy)
    | meet l' o x =>
      exfalso
      obtain ⟨-, h2, -⟩ := meets_at hr ⟨j, n, hx⟩
      have h3 : k.own l = l' := List.mem_singleton.1 hy
      rw [h2] at h3; exact hm _ _ _ _ (Prod.mk.inj h3).2
    | _ => cases hy
  · exfalso
    obtain ⟨t', n', u, q, rc, b0, x', hr, h1, h2, h3, h4, -⟩ := unit_pos h (.inl ⟨l, hb⟩)
    obtain ⟨un, h5, h6⟩ := Option.bind_eq_some_iff.1 h1
    have hv : Valid (env k t') (W.st t' n') rc (W.st t' (n' + 1)) := by
      rcases (W.nx hr).next with hv | hf
      · exact hv
      · rw [((W.nx hr).fails rfl hf).1] at h5; simp at h5
    by_cases hpc : W.pc t' n' ∈ Ls
    · rw [no_unit hr hv (hL _ hpc)] at h5; simp at h5
    · exact hnb ((foot hr hpc hv).1 un (List.mem_of_getElem? h5) b0 (List.mem_of_getElem? h6) _ (h4 ▸ hb))

/-- **Who is at the byte of the hand-over**: a first lane of warp 3 at the allocation. The second block's waits until it is full, and empties it; the first's waits until it is empty, puts the place and one there, and may wait until it is empty again. -/
theorem hand_use (hl : W.H.In e (k.own (.hand c))) (hi : ¬W.H.IsInit e) :
    ∃ (t : Thread k) (i j : Nat), W.pc t i = 146 ∧ ld t.1 = c ∧ ln t = 0 ∧ (rk t = 1 ∧ (j = 2 ∧ (∃ v, W.H.ev e = .own t (t, i) j (.acc (handA k c .ne v))) ∨ j = 4 ∧ W.H.ev e = .own t (t, i) j (.acc (giveA k c 0))) ∨
      rk t = 0 ∧ ((j = 4 ∨ j = 7) ∧ (∃ v, W.H.ev e = .own t (t, i) j (.acc (handA k c .eq v))) ∨ j = 5 ∧ ∃ b, W.H.ev e = .own t (t, i) j (.acc (giveA k c (b + 1))))) := by
  obtain ⟨t, i, j, b, he, hin, hpc⟩ := at_line (Ls := [146]) (NB := Hd.NB k) (by intro _ _ h; cases h) (by simp) (fun h => h c rfl) (fun {t i rc} hr hpc hv => Hd.footB W.set (by
    have := List.all_eq_true.1 alloc_lines.1 _ (List.mem_range.2 (W.nx hr).lt)
    generalize (line (W.st t i).pc).2 = q at this
    cases q <;> first | rfl | exact absurd (List.mem_singleton.2 (Nat.eq_of_beq_eq_true this)) hpc) hv) hl hi (by intro _ _ _ _ h; cases h)
  have hpc := List.mem_singleton.1 hpc
  obtain ⟨j', rfl, h⟩ := alloc_ev he hpc fun c w m n h => by rw [h] at hin; cases List.mem_singleton.1 hin
  refine ⟨t, i, j' + 2, hpc, ?_⟩
  have one : ∀ {c'}, k.own (.hand c) ∈ [k.own (.hand c')] → c' = c := fun h => by cases List.mem_singleton.1 h; rfl
  cases h with
  | want v h0 h1 => obtain rfl := one hin; exact ⟨rfl, h0, .inl ⟨h1, .inl ⟨rfl, _, he⟩⟩⟩
  | col1 v => obtain ⟨_, -, h⟩ := List.mem_map.1 hin; rw [sm_def] at h; cases h
  | took h0 h1 => obtain rfl := one hin; exact ⟨rfl, h0, .inl ⟨h1, .inr ⟨rfl, he⟩⟩⟩
  | grant => cases List.mem_singleton.1 hin
  | cells b cs v h0 h1 hcs => obtain ⟨_, _, _, h⟩ := hcs _ hin; cases h
  | free v h0 h1 => obtain rfl := one hin; exact ⟨rfl, h0, .inr ⟨h1, .inl ⟨.inl rfl, _, he⟩⟩⟩
  | give b h0 h1 => obtain rfl := one hin; exact ⟨rfl, h0, .inr ⟨h1, .inr ⟨rfl, _, he⟩⟩⟩
  | col0 v => obtain ⟨_, -, h⟩ := List.mem_map.1 hin; rw [sm_def] at h; cases h
  | gone v h0 h1 => obtain rfl := one hin; exact ⟨rfl, h0, .inr ⟨h1, .inl ⟨.inr rfl, _, he⟩⟩⟩
  | last => cases List.mem_singleton.1 hin
  | all => cases List.mem_singleton.1 hin

/-- **Who is at a pair's allocator**: the first block's grant, each block's free, or one who waits there for the other's. -/
theorem alloc_use (hl : W.H.In e (k.own (.alloc c 2))) (hi : ¬W.H.IsInit e) :
    ∃ (t : Thread k) (i j : Nat), ld t.1 = c ∧ (W.pc t i = 146 ∧ ln t = 0 ∧ rk t = 0 ∧ j = 2 ∧ (∃ b v, W.H.ev e = .own t (t, i) j (.acc (grantA k c b v)) ∧ ((Cond.room 16).eval v = some true → v.fits b 16)) ∨
      W.pc t i = 5771 ∧ (ln t = 0 ∧ j = 2 ∧ (∃ v, W.H.ev e = .own t (t, i) j (.acc (freeA k c (rk t) v))) ∨ ∃ v, W.H.ev e = .own t (t, i) j (.acc (waitA k c (1 - rk t) v)))) := by
  obtain ⟨t, i, j, b, he, hin, hpc⟩ := at_line (Ls := [146, 5771]) (NB := Al.NB k) (by intro _ _ h; cases h) (by simp) (fun h => h c 2 rfl) (fun {t i rc} hr hpc hv => Al.footB W.set (by
    have := List.all_eq_true.1 alloc_lines.1 _ (List.mem_range.2 (W.nx hr).lt)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hpc
    generalize (line (W.st t i).pc).2 = q at this
    cases q <;> first | rfl | exact absurd (Nat.eq_of_beq_eq_true this) hpc.1 | exact absurd (Nat.eq_of_beq_eq_true this) hpc.2 | cases this) hv) hl hi (by intro _ _ _ _ h; cases h)
  have hne : ∀ c w m n, b.fp ≠ [k.own (.meet c w m n)] := fun c w m n h => by rw [h] at hin; cases List.mem_singleton.1 hin
  have one : ∀ {c'}, k.own (.alloc c 2) ∈ [k.own (.alloc c' 2)] → c' = c := fun h => by cases List.mem_singleton.1 h; rfl
  refine ⟨t, i, j, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with hpc | hpc
  · obtain ⟨j', rfl, h⟩ := alloc_ev he hpc hne
    cases h with
    | grant b v h0 h1 hg => obtain rfl := one hin; exact ⟨rfl, .inl ⟨hpc, h0, h1, rfl, _, _, he, hg⟩⟩
    | col1 | col0 => obtain ⟨_, -, h⟩ := List.mem_map.1 hin; rw [sm_def] at h; cases h
    | cells b cs v h0 h1 hcs => obtain ⟨_, _, _, h⟩ := hcs _ hin; cases h
    | _ => cases List.mem_singleton.1 hin
  · rcases free_ev he hpc hne with ⟨v, rfl⟩ | ⟨h0, rfl, ⟨v, rfl⟩ | ⟨cs, v, rfl, hcs⟩⟩
    · obtain rfl := one hin; exact ⟨rfl, .inr ⟨hpc, .inr ⟨_, he⟩⟩⟩
    · obtain rfl := one hin; exact ⟨rfl, .inr ⟨hpc, .inl ⟨h0, rfl, _, he⟩⟩⟩
    · obtain ⟨_, -, _, -, h⟩ := (hcs _).1 hin; cases h
end World
end Lachesis.MegaMoeEightGpus

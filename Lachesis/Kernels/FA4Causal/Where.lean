import Kernels.FA4Causal.Events

/-! # Where a thread is on its plan

A record with an event is the plan's next one, or a quiet one; or it is behind something wrong, and then all that the plan has before that is behind the thread, too.
-/

namespace Lachesis.FA4Causal
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- The first `j` records of a thread are those of the entries `G`, and quiet ones. -/
structure Upto (k : KLaunch) (q : Call) (rs : List Rec) (u : Thread k) (G : List Item) (j : Nat) : Prop where
  done : ∀ y ∈ G, ∃ (i : Nat) (r : Rec), i < j ∧ rs[i]? = some r ∧ Is k q u y r
  tally : ∀ (A : Rec → Bool) (B : Act → Bool), (∀ r, Quiet r → A r = false) → (∀ y r, Is k q u y r → A r = B y.act) → (rs.take j).countP A = G.countP (B ·.act)

/-- Record `i` of thread `u` is entry `x`'s: it is done, or it is the next. -/
def Came (P : Thread k → List Rec) (ts : Thread k → List (Option Item)) (F' : Thread k → List Item) (u : Thread k) (i : Nat) (x : Item) : Prop := (ts u)[i]? = some (some x) ∨ i = (P u).length ∧ ∃ F, F' u = x :: F

/-- An event that is more than a meeting, or any of a record whose unit goes beyond Tensor Memory. -/
def Real (r : Rec) (y : Ev Loc) : Prop := (∃ a, y = .acc a ∧ ∃ l ∈ a.fp, ∀ c w m, l ≠ .meet c w full m) ∨ ∃ u ∈ r.unit, ∃ a ∈ u, ∃ l ∈ a.fp, ∀ c r p, l ≠ .cell c r p

section
variable (V : View k d q pre runs H) {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State} (L : Lanes d q pre runs P Q ts F' z)
  {t u : Thread k} {i j k' m c w N : Nat} {r : Rec} {x : Item} {e : E} {y : Ev Loc}
include V L

theorem in_runs (h : (P u)[i]? = some r) : (runs u)[i]? = some r := by
  obtain ⟨tl, he, -⟩ := (L u).tail
  have hl := (List.getElem?_eq_some_iff.1 h).1
  rw [he, (L u).eq, List.append_assoc, List.getElem?_append_left hl, h]

theorem upto (hj : j ≤ (P u).length) : Upto k q (runs u) u (((ts u).take j).filterMap id) j ∧ plan q runs u = ((ts u).take j).filterMap id ++ (((ts u).drop j).filterMap id ++ F' u) := by
  have hp := (L u).path
  refine ⟨?_, by rw [← List.append_assoc, ← List.filterMap_append, List.take_append_drop]; exact hp.split.1⟩
  induction j with
  | zero => exact ⟨by simp, by simp⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hl : j < (ts u).length := by rw [hp.split.2]; omega
    have hr := List.getElem?_eq_getElem (show j < (P u).length by omega)
    have hr' := in_runs V L hr
    have ht := List.getElem?_eq_getElem hl
    rw [List.take_succ_eq_append_getElem hl, List.filterMap_append]
    have htk : (runs u).take (j + 1) = (runs u).take j ++ [(P u)[j]] := by
      rw [List.take_add_one, hr']; rfl
    rcases hp.at hr with ⟨h3, hq, -⟩ | ⟨x, -, h3, hd, -⟩ <;> (rw [ht] at h3; replace h3 := Option.some.inj h3)
    · rw [h3]
      refine ⟨fun y hy => ?_, fun A B hA hB => ?_⟩
      · obtain ⟨i, r, hi, h⟩ := h1 y (by simpa using hy); exact ⟨i, r, by omega, h⟩
      · rw [htk, List.countP_append, h2 A B hA hB]; simp [hA _ hq]
    · rw [h3]
      refine ⟨fun y hy => ?_, fun A B hA hB => ?_⟩
      · rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨i, r, hi, h⟩ := h1 y hy; exact ⟨i, r, by omega, h⟩
        · obtain rfl : y = x := by simpa using hy
          exact ⟨j, _, by omega, hr', hd⟩
      · rw [htk, List.countP_append, List.countP_append, h2 A B hA hB]; simp [hB _ _ hd]

/-- A record of a thread with an event is quiet, or its plan's next, or behind something wrong that counts. -/
theorem where_ (hC : Clean runs P Q H F' c N) (hc : u.1.val = c) (hr : (runs u)[i]? = some r) (hev : H.ev e = .own u (u, i) k' y) (hy : Real r y) :
    Quiet r ∨ (∃ (G : List Item) (x : Item) (F : List Item), plan q runs u = G ++ x :: F ∧ Is k q u x r ∧ Upto k q (runs u) u G i ∧ i ≤ (P u).length ∧ Came P ts F' u i x) ∨
    ∃ (G : List Item) (x : Item) (F : List Item), plan q runs u = G ++ x :: F ∧ N ≤ clock (wp u) x.toEntry ∧ (P u).length ≤ i ∧ Upto k q (runs u) u G (P u).length ∧ (Tells x.act → (P u).length < i ∧ ∃ r', (runs u)[(P u).length]? = some r' ∧ Is k q u x r') := by
  by_cases h1 : i < (P u).length
  · have hr1 := List.getElem?_eq_getElem h1
    have hr2 := in_runs V L hr1
    rw [hr] at hr2; cases hr2
    rcases (L u).path.at hr1 with ⟨-, hq, -⟩ | ⟨x, -, h3, hd, -⟩
    · exact .inl hq
    · obtain ⟨hU, hs⟩ := upto V L (u := u) h1.le
      refine .inr (.inl ⟨_, x, ((ts u).drop (i + 1)).filterMap id ++ F' u, ?_, hd, hU, h1.le, .inl h3⟩)
      rw [hs]; congr 1
      rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.1 h3).1, (List.getElem?_eq_some_iff.1 h3).2]; rfl
  obtain ⟨hU, hs⟩ := upto V L (u := u) (j := (P u).length) le_rfl
  rw [List.drop_eq_nil_of_le (L u).path.split.2.le, List.filterMap_nil, List.nil_append] at hs
  obtain ⟨tl, he, ht⟩ := (L u).tail
  have e1 := (L u).eq
  have out : pre u = P u → tl = [] → False := fun h h' => by
    rw [he, h', List.append_nil, h] at hr
    exact h1 (List.getElem?_eq_some_iff.1 hr).1
  have hE := (L u).ends
  generalize hQ : Q u = q' at hE
  generalize hF : F' u = f at hE
  rw [hQ] at e1
  cases hE with
  | live hv =>
    rw [List.append_nil] at e1
    rcases (L u).clean e1 ht with ht | ⟨hn, -⟩
    · exact (out e1 ht).elim
    · obtain ⟨_, _, hv⟩ := hv; exact (hn.2 _ _ hv).elim
  | over hx =>
    rw [List.append_nil] at e1
    rcases (L u).clean e1 ht with ht | ⟨hn, -⟩
    · exact (out e1 ht).elim
    · exact (hn.1 hx).elim
  | @untold r0 rs _ hq ho' =>
    have hr0 : (pre u)[(P u).length]? = some r0 := by rw [e1]; simp
    have hr0' : (runs u)[(P u).length]? = some r0 := by rw [he, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hr0).1, hr0]
    by_cases hi : i = (P u).length
    · subst hi; rw [hr] at hr0'; cases hr0'; exact .inl hq
    refine (ho' fun st hst fp v hm hfix a hi' => ?_).elim
    obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 hst
    obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨e, hev⟩ := V.back hev (i' := (P u).length) (k'' := k1) (j := j1) (.inl (by omega)) (by simp [ownAt, hr0', hk, hj1]; rfl)
    exact V.heard hev hfix hi'
  | @wrong x r0 rs F'' hx ho' hb =>
    obtain ⟨hr0, hr0'⟩ := stop_rec V L hQ
    rw [hF] at hs
    rcases hx.parts ho' with ⟨hR, -, hsome, -⟩ | ⟨hT, -, hd⟩
    · refine .inr (.inr ⟨_, x, F'', hs, ?_, by omega, hU, fun hT => by rcases hT with ⟨_, h⟩ | h <;> rw [h] at hsome <;> cases hsome⟩)
      by_contra hlt
      refine hC u x r0 rs F'' hc hQ hF ho' (by omega) ?_
      by_cases hi : (P u).length < i
      · exact counts_of V L hQ hF ho' hi (.inl ⟨e, k', y, hev⟩)
      obtain rfl : i = (P u).length := by omega
      rw [hr] at hr0'; cases hr0'
      obtain ⟨_, r1, h3, h4, j1, h5⟩ := V.of_own hev
      cases h3; rw [hr] at h4; cases h4
      have cells {x' n : Nat} {u' : List (Access Loc Nat .unit)} (h : u'.flatMap (·.fp) = rowCells u.1 (wp u) (ln u) x' n) : (∃ v ∈ [u'], ∃ a ∈ v, ∃ l ∈ a.fp, ∀ c r p, l ≠ .cell c r p) → False := by
        rintro ⟨v, hv, a, ha, l, hl, hn⟩
        rw [List.mem_singleton.1 hv] at ha
        have : l ∈ rowCells u.1 (wp u) (ln u) x' n := by rw [← h]; exact List.mem_flatMap.2 ⟨a, ha, hl⟩
        unfold rowCells at this
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 this
        exact hn _ _ _ rfl
      have ne {r : Rec} {l : Loc} {o ins} (h : (∃ u ∈ r.unit, ∃ a ∈ u, ∃ l ∈ a.fp, ∀ c r p, l ≠ .cell c r p) → False) : ¬Real r (.meet l o ins) := by rintro (⟨_, h', -⟩ | h') <;> [cases h'; exact h h']
      have na {r : Rec} {op} (h : (∃ u ∈ r.unit, ∃ a ∈ u, ∃ l ∈ a.fp, ∀ c r p, l ≠ .cell c r p) → False) : ¬Real r (.acc ⟨[.meet u.1 (wp u) full x.m], op⟩) := by
        rintro (⟨_, h', l, hl, hn⟩ | h')
        · cases h'; exact hn _ _ _ (List.mem_singleton.1 hl)
        · exact h h'
      have nf {r : Rec} (h : (∃ u ∈ r.unit, ∃ a ∈ u, ∃ l ∈ a.fp, ∀ c r p, l ≠ .cell c r p) → False) : ¬Real r .fail := by rintro (⟨_, h', -⟩ | h') <;> [cases h'; exact h h']
      have ni {r : Rec} {op} (h : (∃ u ∈ r.unit, ∃ a ∈ u, ∃ l ∈ a.fp, ∀ c r p, l ≠ .cell c r p) → False) : ¬Real r (.issue op) := by rintro (⟨_, h', -⟩ | h') <;> [cases h'; exact h h']
      have nil {rs} : (∃ u ∈ (⟨rs, []⟩ : Rec).unit, ∃ a ∈ u, ∃ l ∈ a.fp, ∀ c r p, l ≠ .cell c r p) → False := by rintro ⟨_, h, -⟩; cases h
      cases hx with
      | plain hs' => rw [hs'] at hsome; cases hsome
      | bad => rcases k' with _ | _ | k' <;> rcases j1 with _ | j1 <;> simp at h5 <;> subst h5 <;> first | exact (ne nil hy).elim | exact (nf nil hy).elim
      | tcBad _ e' _ hu => rcases k' with _ | _ | _ | k' <;> rcases j1 with _ | j1 <;> simp at h5 <;> subst h5 <;> first | exact (ne (cells hu) hy).elim | exact (nf (cells hu) hy).elim | exact (ni (cells hu) hy).elim
      | tc _ e' hu => rcases k' with _ | _ | _ | k' <;> rcases j1 with _ | _ | j1 <;> simp [FA4Causal.met] at h5 <;> subst h5 <;> first | exact (ne (cells hu) hy).elim | exact (na (cells hu) hy).elim | exact (ni (cells hu) hy).elim
      | met hs' ha hn =>
        rcases k' with _ | _ | k'
        · rcases j1 with _ | _ | j1 <;> simp [FA4Causal.met] at h5 <;> subst h5 <;> first | exact (ne nil hy).elim | exact (na nil hy).elim
        · rcases j1 with _ | j1 <;> simp [FA4Causal.met] at h5; subst h5; exact (na nil hy).elim
        · obtain ⟨e', he'⟩ := V.back hev (i' := (P u).length) (k'' := 1) (j := 0) (.inr ⟨rfl, by omega⟩) (by simp [ownAt, hr, FA4Causal.met]; rfl)
          exact .inl ⟨hR, .inr ⟨e', 1, _, _, he'⟩⟩
    · by_cases hi : (P u).length < i
      · refine .inr (.inr ⟨_, x, F'', hs, ?_, by omega, hU, fun _ => ⟨hi, r0, hr0', hd⟩⟩)
        by_contra hlt
        exact hC u x r0 rs F'' hc hQ hF ho' (by omega) (counts_of V L hQ hF ho' hi (.inl ⟨e, k', y, hev⟩))
      · obtain rfl : i = (P u).length := by omega
        rw [hr] at hr0'; cases hr0'
        exact .inr (.inl ⟨_, x, F'', hs, hd, hU, le_rfl, .inr ⟨rfl, _, hF⟩⟩)
end
end Lachesis.FA4Causal

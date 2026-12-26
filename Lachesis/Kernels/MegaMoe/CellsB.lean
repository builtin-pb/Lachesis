import Kernels.MegaMoe.CellsA
import Kernels.MegaMoe.OthersD
import Kernels.MegaMoe.Parts

/-! # The words of the allocation: the allocators, the hand-over, and the word that says where the column is -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- An event of record `i` of thread `t` itself, an access. -/
structure OwnAcc (W : World k d C) (e : W.E) (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread) (rc : Rec) : Prop where
  ev : W.H.ev e = .own t (t, i) j (.acc b)
  rec_ : (W.runs t)[i]? = some rc
  val : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))
  mem : ∃ st ∈ rc.own, Ev.acc b ∈ st
/-- An access of a unit of that record. -/
structure UnitAcc (W : World k d C) (e i0 : W.E) (t : Thread k) (i u : Nat) (b : Access Loc W.E .unit) (b0 : Access Loc Nat .unit) (rc : Rec) : Prop where
  ev : W.H.ev e = .unit i0 b
  rec_ : (W.runs t)[i]? = some rc
  val : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))
  mem : ∃ un, rc.unit[u]? = some un ∧ b0 ∈ un
  issue : ∃ x, W.H.ev i0 = .own t (t, i) 0 x ∧ (rc.own[0]?).bind (·[u]?) = some x
  fp : b.fp = b0.fp
  read : ∀ s o v, b0.op = .read s o v ↔ b.op = .read s o v
  write : ∀ s v, b0.op = .write s v ↔ b.op = .write s v
  rmw : ∀ s q w v, b.op = .rmw s q w v → b0.op = .rmw s q w v
  writes : b.op.writes = b0.op.writes

theorem OwnAcc.lt {e : W.E} {t : Thread k} {i j : Nat} {b : Access Loc Empty .thread} {rc : Rec} (h : W.OwnAcc e t i j b rc) : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 h.rec_).1
theorem UnitAcc.lt {e i0 : W.E} {t : Thread k} {i u : Nat} {b : Access Loc W.E .unit} {b0 : Access Loc Nat .unit} {rc : Rec} (h : W.UnitAcc e i0 t i u b b0 rc) : i < (W.runs t).length := (List.getElem?_eq_some_iff.1 h.rec_).1

/-- Whoever is at a place other than a meeting's word is an access of a thread's own or of a unit. -/
theorem who {e : W.E} {l : Loc} (hl : W.H.In e l) (hi : ¬W.H.IsInit e) (hm : ∀ c w μ n, l ≠ .meet c w μ n) :
    (∃ t i j b rc, W.OwnAcc e t i j b rc ∧ l ∈ b.fp) ∨ ∃ i0 t i u b b0 rc, W.UnitAcc e i0 t i u b b0 rc ∧ l ∈ b0.fp := by
  cases hev : W.H.ev e with
  | init l' v => exact absurd ⟨_, _, hev⟩ hi
  | own t r j x =>
    obtain ⟨i, n, rc, rfl, hr, hx⟩ := own_pos hev
    simp only [Exec.In, Exec.fp, hev] at hl
    have hxf : x ≠ .fail := by rintro rfl; cases hl
    have hv := valid_of_ev hev hxf hr
    cases x with
    | acc b =>
      obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
      exact .inl ⟨t, i, j, b, rc, ⟨hev, hr, hv, st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩, hl⟩
    | meet l' o y =>
      exfalso
      obtain ⟨-, rfl, -⟩ := meets_at hr ⟨j, n, hx⟩
      exact hm _ _ _ _ (List.mem_singleton.1 hl)
    | _ => cases hl
  | unit i0 b =>
    obtain ⟨t, n, u, j, rc, b0, x, hr, h1, h2, h3, h4, -, h10, h5, h6, h7⟩ := unit_pos hev
    obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h1
    have N := W.nx hr
    have hv : Valid (env k d t) (W.st t n) rc (W.st t (n + 1)) := by
      rcases N.next with hv | hf
      · exact hv
      · rw [(N.fails rfl hf).1] at h8; simp at h8
    exact .inr ⟨i0, t, n, u, b, b0, rc, ⟨hev, hr, hv, ⟨un, h8, List.mem_of_getElem? h9⟩, ⟨x, h2, h3⟩, h4, h6, h7, h10, h5⟩, by simp only [Exec.In, Exec.fp, hev] at hl; rw [← h4]; exact hl⟩

/-- The allocation and the free start nothing. -/
theorem no_unit {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) (hpc : W.pc t i = 146 ∨ W.pc t i = 5399) : rc.unit = [] := by
  rcases hpc with hpc | hpc
  · exact alloc_unit hr hv hpc
  · obtain ⟨g1, g2, g3⟩ := at5399 hr hpc
    obtain ⟨_, _, _, _, _, _, _, h, -⟩ := dealloc_rest W.set (W.nx hr) hv g1 g2 g3
    exact meet_unit h

/-- Whoever is at a place that only some lines touch is at one of them, if these start nothing. -/
theorem who_line {P : Loc → Prop} {S : Nat → Prop} {e : W.E} {l : Loc} (hl : W.H.In e l) (hi : ¬W.H.IsInit e) (hm : ∀ c w μ n, l ≠ .meet c w μ n) (hP : ¬P l) (nu : ∀ {t : Thread k} {i : Nat} {rc : Rec}, (W.runs t)[i]? = some rc → Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) → S (W.pc t i) → rc.unit = [])
    (foot : ∀ {t : Thread k} {i : Nat} {rc : Rec}, (W.runs t)[i]? = some rc → Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) → ¬S (W.pc t i) → ∃ μ, Lies (env k d t) (W.st t i) μ P rc) : ∃ t i j b rc, W.OwnAcc e t i j b rc ∧ l ∈ b.fp ∧ S (W.pc t i) := by
  rcases who hl hi hm with ⟨t, i, j, b, rc, h, hin⟩ | ⟨i0, t, i, u, b, b0, rc, h, hin⟩ <;> by_cases hpc : S (W.pc t i)
  · exact ⟨t, i, j, b, rc, h, hin, hpc⟩
  · obtain ⟨_, -, h2⟩ := foot h.rec_ h.val hpc
    obtain ⟨st, h3, h4⟩ := h.mem
    rcases h2 st h3 b h4 with h5 | h5
    · rw [h5] at hin; exact (hm _ _ _ _ (List.mem_singleton.1 hin)).elim
    · exact (hP (h5 _ hin)).elim
  · obtain ⟨un, h1, -⟩ := h.mem
    rw [nu h.rec_ h.val hpc] at h1; simp at h1
  · obtain ⟨un, h1, h2⟩ := h.mem
    obtain ⟨_, h3, -⟩ := foot h.rec_ h.val hpc
    exact (hP (h3 un (List.mem_of_getElem? h1) b0 h2 _ hin)).elim

/-- Whoever is at the byte of the hand-over is at the allocation. -/
theorem hand_line {e : W.E} {c : Nat} (hl : W.H.In e (.hand c)) (hi : ¬W.H.IsInit e) : ∃ t i j b rc, W.OwnAcc e t i j b rc ∧ Loc.hand c ∈ b.fp ∧ W.pc t i = 146 :=
  who_line (P := Hd.NB) (S := fun p => p = 146) hl hi nofun (fun h => h c rfl) (fun hr hv h => no_unit hr hv (.inl h)) fun {t i rc} hr hv hpc => by
    have hb : grants (line (W.st t i).pc).2 = false := by
      have := List.all_eq_true.1 alloc_lines.1 _ (List.mem_range.2 (W.nx hr).lt)
      cases h : (line (W.st t i).pc).2 <;> first | rfl | (exfalso; rw [h, Nat.beq_eq] at this; exact hpc this)
    exact ⟨_, Hd.footB W.set rfl hb hv⟩

theorem alloc_line {e : W.E} {c n : Nat} (hl : W.H.In e (.alloc c n)) (hi : ¬W.H.IsInit e) : ∃ t i j b rc, W.OwnAcc e t i j b rc ∧ Loc.alloc c n ∈ b.fp ∧ (W.pc t i = 146 ∨ W.pc t i = 5399) :=
  who_line (P := Al.NB) (S := fun p => p = 146 ∨ p = 5399) hl hi nofun (fun h => h c n rfl) (fun hr hv h => no_unit hr hv h) fun {t i rc} hr hv hpc => by
    have hb : takes (line (W.st t i).pc).2 = false := by
      have := List.all_eq_true.1 tm_lines.1 _ (List.mem_range.2 (W.nx hr).lt)
      cases h : (line (W.st t i).pc).2 <;> first | rfl | (exfalso; rw [h] at this; first | (cases this; done) | (rw [Nat.beq_eq] at this; exact hpc (.inl this)) | (rw [Nat.beq_eq] at this; exact hpc (.inr this)))
    exact ⟨_, Al.footB W.set rfl hb hv⟩

/-- **Who is at the byte of the hand-over**: a first lane at the allocation, waiting there or writing. -/
theorem hand_use {e : W.E} {c : Nat} (hl : W.H.In e (.hand c)) (hi : ¬W.H.IsInit e) :
    ∃ (t : Thread k) (i j : Nat), W.pc t i = 146 ∧ ld t.1 = c ∧ ((∃ o v, W.H.ev e = .own t (t, i) j (.acc (handA c o v))) ∨ ∃ x, W.H.ev e = .own t (t, i) j (.acc (giveA c x))) := by
  obtain ⟨t, i, j, b, rc, h, hin, hpc⟩ := hand_line hl hi
  have he := h.ev
  obtain ⟨rest, j', h1, rfl, h2, -⟩ := alloc_ev he hpc fun c w μ m h => by rw [h] at hin; cases List.mem_singleton.1 hin
  refine ⟨t, i, j' + 2, hpc, ?_⟩
  cases h1 with
  | lane v hn =>
    exfalso
    match j', h2 with
    | 0, h2 => simp at h2; subst h2; simp at hin
    | q + 1, h2 => simp at h2
  | odd v0 v1 v2 fp h0 hr hfp =>
    rcases odd_at h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl : c = ld t.1 := by simpa using hin
      exact ⟨rfl, .inl ⟨_, _, he⟩⟩
    · exact absurd hin (hfp c 0).1
    · obtain rfl : c = ld t.1 := by simpa using hin
      exact ⟨rfl, .inr ⟨_, he⟩⟩
    · simp at hin
    · simp at hin
  | even b' v0 v2 v3 v4 v5 fp cs m h0 hr hfp hcs hb hm =>
    rcases even_at hm h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, v, rfl⟩ | ⟨-, rfl | ⟨-, rfl, -⟩⟩
    · simp at hin
    · exact absurd hin (hcs c 0).1
    · obtain rfl : c = ld t.1 := by simpa using hin
      exact ⟨rfl, .inl ⟨_, _, he⟩⟩
    · obtain rfl : c = ld t.1 := by simpa using hin
      exact ⟨rfl, .inr ⟨_, he⟩⟩
    · exact absurd hin (hfp c 0).1
    · obtain rfl : c = ld t.1 := by simpa using hin
      exact ⟨rfl, .inl ⟨_, _, he⟩⟩
    · simp at hin
    · simp at hin

/-- **Who is at the word of a pair's allocators**: its grant, of unit 0; a block's free; or a lane that waits at its free for the other block's. -/
theorem alloc_use {e : W.E} {c n : Nat} (hl : W.H.In e (.alloc c n)) (hi : ¬W.H.IsInit e) :
    n = 2 ∧ ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev e = .own t (t, i) j (.acc b) ∧ ld t.1 = c ∧
      (W.pc t i = 146 ∧ rk t = 0 ∧ ln t = 0 ∧ j = 2 ∧ (∃ v, b = grantA c 0 v) ∨ W.pc t i = 5399 ∧ (ln t = 0 ∧ j = 2 ∧ (∃ v, b = freeA c (rk t) v) ∨ ∃ v, b = freedA c (1 - rk t) v)) := by
  obtain ⟨t, i, j, b, rc, h, hin, hpc⟩ := alloc_line hl hi
  have he := h.ev
  have hne : ∀ c w μ m, b.fp ≠ [.meet c w μ m] := fun c w μ m h => by rw [h] at hin; cases List.mem_singleton.1 hin
  rcases hpc with hpc | hpc
  · obtain ⟨rest, j', h1, rfl, h2, -⟩ := alloc_ev he hpc hne
    cases h1 with
    | lane v hn =>
      exfalso
      match j', h2 with
      | 0, h2 => simp at h2; subst h2; simp at hin
      | q + 1, h2 => simp at h2
    | odd v0 v1 v2 fp h0 hr hfp =>
      exfalso
      rcases odd_at h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp at hin
      · exact absurd hin (hfp c n).2
      · simp at hin
      · simp at hin
      · simp at hin
    | even b' v0 v2 v3 v4 v5 fp cs m h0 hr hfp hcs hb hm =>
      rcases even_at hm h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, v, rfl⟩ | ⟨-, rfl | ⟨-, rfl, -⟩⟩
      · obtain ⟨rfl, rfl⟩ : c = ld t.1 ∧ n = 2 := by simpa using hin
        obtain rfl := room_zero he hb
        exact ⟨rfl, t, i, _, _, he, rfl, .inl ⟨hpc, hr, h0, rfl, _, rfl⟩⟩
      · exact absurd hin (hcs c n).2.1
      · simp at hin
      · simp at hin
      · exact absurd hin (hfp c n).2
      · simp at hin
      · simp at hin
      · simp at hin
  · obtain ⟨i', m0, rc', h1, hr, hm0⟩ := own_pos he
    cases h1
    obtain ⟨hl', ha, hn⟩ := at5399 hr hpc
    obtain ⟨x, told, pick, m, v2, rest, ok, h1, hm, h2⟩ := dealloc_rest W.set (W.nx hr) (valid_of_ev he (by simp) hr) hl' ha hn
    rcases meet_stages h1 hm0 with h3 | ⟨h3, h4⟩
    · exact absurd h3 (hne _ _ _ _)
    obtain ⟨st, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
    have h6 := List.mem_of_getElem? h6
    have wait : st ∈ m → n = 2 ∧ ld t.1 = c ∧ ∃ v, b = freedA c (1 - rk t) v := fun h7 => by
      rcases hm with rfl | rfl
      · cases h7
      · rw [List.mem_singleton.1 h7] at h6
        simp only [List.mem_singleton, Ev.acc.injEq] at h6; subst h6
        obtain ⟨rfl, rfl⟩ : c = ld t.1 ∧ n = 2 := by simpa using hin
        exact ⟨rfl, rfl, _, rfl⟩
    rcases h2 with ⟨-, rfl⟩ | ⟨h0, v0, v1, cs, hcs, rfl⟩
    · obtain ⟨h8, h9, h10⟩ := wait (List.mem_of_getElem? h5)
      exact ⟨h8, t, i, j, b, he, h9, .inr ⟨hpc, .inr h10⟩⟩
    · cases hj : j - 2 with
      | zero =>
        rw [hj] at h5
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h5; subst h5
        simp only [List.mem_cons, Ev.acc.injEq, List.not_mem_nil, or_false] at h6
        rcases h6 with rfl | rfl
        · obtain ⟨rfl, rfl⟩ : c = ld t.1 ∧ n = 2 := by simpa using hin
          exact ⟨rfl, t, i, j, _, he, rfl, .inr ⟨hpc, .inl ⟨h0, by omega, _, rfl⟩⟩⟩
        · exact absurd hin (hcs c n).2
      | succ q =>
        rw [hj] at h5
        obtain ⟨h8, h9, h10⟩ := wait (List.mem_of_getElem? (by simpa using h5))
        exact ⟨h8, t, i, j, b, he, h9, .inr ⟨hpc, .inr h10⟩⟩
end World
end Lachesis.MegaMoe

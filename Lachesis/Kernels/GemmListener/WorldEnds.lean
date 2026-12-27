import Kernels.GemmListener.WorldRight
import Proofs.Kit.Warp.Idle

/-! # Every admitted execution is a `World`'s, and so is what is done in a stall -/

namespace Lachesis.GemmListener
open Front Flow Exec Ans

variable {k : KLaunch} {d : KDecoded}

/-! ## A thread's last record -/

/-- A line goes on to a line, but for the last, which ends the thread. -/
noncomputable def onward (p : Nat) : Bool := match text.line p with
  | (_, .bra t) => Nat.blt t 1952 && Nat.blt (p + 1) 1952
  | (_, .brx ..) => false
  | (g, .exit) => g == none
  | _ => Nat.blt (p + 1) 1952
theorem all_onward : ∀ p < 1952, onward p = true := by
  have : (List.range 1952).all onward = true := by decide +kernel
  exact fun p hp => List.all_eq_true.1 this p (List.mem_range.2 hp)

theorem last_exit (h : Setup k d) {t : Thread k} {rs : List Rec} {z : State} (hr : Run (env k d t) (env k d t).start rs z) (hx : Exited (env k d t) z) (hq : ∀ r ∈ rs, r.fails = false) : ∃ i, i + 1 = rs.length ∧ rs[i]? = some ⟨[[.exit]], []⟩ := by
  rcases List.eq_nil_or_concat rs with rfl | ⟨rs', r, rfl⟩
  · obtain rfl : z = (env k d t).start := hr
    have := h.code t (i := 0) rfl
    unfold Exited at hx
    have h0 : (env k d t).start.pc = 0 := rfl
    rw [h0, this] at hx; cases hx
  · refine ⟨rs'.length, by simp, ?_⟩
    have hf := hq r (by simp)
    clear hq
    obtain ⟨s, hs, hv⟩ : ∃ s, Run (env k d t) (env k d t).start rs' s ∧ Valid (env k d t) s r z := by
      rw [List.concat_eq_append] at hr
      revert hr; generalize (env k d t).start = s0
      induction rs' generalizing s0 with
      | nil => rintro ⟨u, hv, rfl⟩; exact ⟨s0, rfl, hv⟩
      | cons a rs' ih => rintro ⟨u, hv, hr⟩; obtain ⟨s, h1, h2⟩ := ih u hr; exact ⟨s, ⟨u, hv, h1⟩, h2⟩
    obtain ⟨g, i, hc, hF⟩ := Warp.stepFacts hv
    have hl : s.pc < 1952 := by have := (List.getElem?_eq_some_iff.1 hc).1; rwa [h.length t] at this
    have hln : text.line s.pc = (g, i) := Option.some.inj ((h.code t (Nat.ble_eq_true_of_le hl)).symm.trans hc)
    have hst := all_onward s.pc hl
    have hpc := hF.pc hf
    have hz : ¬z.pc < 1952 := fun hlt => by
      have := h.code t (Nat.ble_eq_true_of_le hlt)
      unfold Exited at hx; rw [this] at hx; cases hx
    unfold onward at hst; rw [hln] at hst
    have key : (g, i) = (none, .exit) := by
      cases i with
      | exit => simp only [beq_iff_eq] at hst; rw [hst]
      | bra q =>
        exfalso
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hst
        have h1 := Nat.le_of_ble_eq_true h1
        have h2 := Nat.le_of_ble_eq_true h2
        unfold Warp.nextPc at hpc
        split at hpc <;> simp_all <;> omega
      | brx => simp at hst
      | _ =>
        exfalso
        have hst := Nat.le_of_ble_eq_true hst
        rcases Warp.nextPc_plain rfl hpc with h1 | h1
        · omega
        · unfold Warp.nextPc at hpc
          split at hpc <;> simp_all <;> omega
    cases key
    rw [(valid_exit hc hv).1]; simp

/-- No entry's record is an exit. -/
theorem Did.stay {c w l p m m' : Nat} {x : Act} {q q' : St} (h : Did k d c w l p m x q ⟨[[.exit]], []⟩ m' q') : False := by
  have mem : Ev.exit ∈ (⟨[[.exit]], []⟩ : Rec).own.flatten := .head _
  generalize (⟨[[.exit]], []⟩ : Rec) = r at h mem
  cases h
  case loose =>
    have hL := ‹Loose k _ _ _ _›
    obtain ⟨st, h1, h2⟩ := List.mem_flatten.1 mem
    rcases hL.1 st h1 _ h2 with ⟨_, e, -⟩ | ⟨_, _, e⟩ | e | e | ⟨_, _, _, e⟩ <;> cases e
  case allocEven blk _ _ _ => cases blk <;> simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at mem
  case relinquish blk => cases blk <;> by_cases hl : l = 0 <;> simp [met, hl] at mem
  case dealloc blk _ => cases blk <;> by_cases hl : l = 0 <;> simp [met, hl] at mem
  all_goals simp [met, allocLast, allocAgain, handWait, handPut, ptrPut] at mem

variable {runs : Thread k → List Rec} {st : Thread k → Nat → State} {E : Type}

section
variable {H : Exec (ids (Thread k) Nat Nat Loc) E} {ans : Nat → Nat → Nat} {sq : Nat → Nat}
  {T : Track k d runs st (fun t => ans (World.clu t)) fun t => sq (World.clu t)} (V : View k d runs st H) (C : Common runs st H ans) (hv : ∀ L, Visits (ans L) (sq L)) {t : Thread k} {x : Entry} {r : Rec}
include V C

/-- A cluster's answers come to an end. -/
theorem ends_at (L : Nat) : ∃ n, Visits (ans L) n := by
  refine visits _ (Finset.univ.sup (fun t : Thread k => (loads t.1 0 (runs t)).length) + 1) fun v hn => ?_
  by_contra h
  obtain ⟨t, i, -, -, -, rfl, -⟩ := C.made (Bool.not_eq_false _ ▸ h)
  have h1 : turn runs t i ≤ (loads t.1 0 (runs t)).length := List.length_filter_le _ _
  have h2 := Finset.le_sup (f := fun t : Thread k => (loads t.1 0 (runs t)).length) (Finset.mem_univ t)
  exact absurd (h1.trans h2) (by omega)

include hv
/-- A record that is over does not stop a list. -/
theorem no_halt {post : List Rec} (hQ : T.Q t = r :: post) (ev : ∀ {j n : Nat} {y : Ev Loc}, (r.own[j]?).bind (·[n]?) = some y → ∃ e, H.ev e = .own t (t, (T.P t).length) j y) : False := by
  have hr : (runs t)[(T.P t).length]? = some r := by rw [T.eq t, hQ]; simp
  rcases Track.halts V hQ with ⟨h, hn⟩ | ⟨y, hy, hy0, hys, hbg, arg, ins, hl, hn⟩ | ⟨v, s, w, h, hn, rfl⟩
  · exact hn (V.heard h ev)
  · refine not_over V C.told hy hy0 hys hr hl hn ?_
    rcases hl.waits with ⟨j, s, v, h⟩ | ⟨hf, -⟩
    · obtain ⟨e, he⟩ := ev h; exact .inl ⟨e, j, s, v, he⟩
    · obtain ⟨st0, h1, h2⟩ := StepOut.fails_iff.1 hf
      obtain ⟨j, h1⟩ := List.mem_iff_getElem?.1 h1
      obtain ⟨n, h2⟩ := List.mem_iff_getElem?.1 h2
      obtain ⟨e, he⟩ := ev (j := j) (n := n) (y := .fail) (by rw [h1]; exact h2)
      exact (no_fail V C hv T he).elim
  · obtain ⟨e, he⟩ := ev (j := 0) (n := 0) rfl
    exact hn (C.told h ⟨e, _, _, he⟩)

variable (hall : ∀ {i j n : Nat} {z : Ev Loc}, ownAt runs t i j n = some z → ∃ e, H.ev e = .own t (t, i) j z)
include hall

theorem all_path (T : Track k d runs st (fun t => ans (World.clu t)) fun t => sq (World.clu t)) : T.Q t = [] ∧ T.P t = runs t := by
  have hQ : T.Q t = [] := by
    cases hQ : T.Q t with
    | nil => rfl
    | cons r post =>
      have hr : (runs t)[(T.P t).length]? = some r := by rw [T.eq t, hQ]; simp
      exact (no_halt V C hv hQ fun h => hall (by simp only [ownAt, hr, Option.bind_some]; exact h)).elim
  exact ⟨hQ, by rw [T.eq t, hQ, List.append_nil]⟩

theorem all_fine : ∀ r ∈ runs t, r.fails = false := fun r hr => by
  obtain ⟨T, -⟩ := V.track (a := fun t => ans (World.clu t)) (N := fun t => sq (World.clu t)) fun t => hv _
  by_contra hf
  obtain ⟨st0, h1, h2⟩ := StepOut.fails_iff.1 (Bool.not_eq_false _ ▸ hf)
  obtain ⟨i, hr⟩ := List.mem_iff_getElem?.1 hr
  obtain ⟨j, h1⟩ := List.mem_iff_getElem?.1 h1
  obtain ⟨n, h2⟩ := List.mem_iff_getElem?.1 h2
  obtain ⟨e, he⟩ := hall (i := i) (j := j) (n := n) (z := .fail) (by simp only [ownAt, hr, h1, Option.bind_some]; exact h2)
  exact no_fail V C hv T he

/-- **A thread all of whose events are there, and that has no step left, has done its list, and left.** -/
theorem finished (hR : Run (env k d t) (env k d t).start (runs t) (st t (runs t).length)) (hs : ∀ r y, ¬Valid (env k d t) (st t (runs t).length) r y) :
    (∃ (e : E) (i : Nat), H.ev e = .own t (t, i) 0 .exit ∧ ∀ {e' : E} {i' j : Nat} {y : Ev Loc}, H.ev e' = .own t (t, i') j y → e' = e ∨ i' < i) ∧
      ∀ x ∈ (V.world T hv).prog t, Does t x → ∃ (i : Nat) (r : Rec), (V.world T hv).Over t i x r := by
  obtain ⟨hQ, hP⟩ := all_path V C hv hall T
  have hz := clean_gone V C (T := T) (t := t) (i := (T.P t).length) (fun _ _ => hall) le_rfl
  have hF : T.F t = [] ∧ Exited (env k d t) (st t (T.P t).length) := by
    rcases T.ends t with ⟨-, ⟨r, y, h⟩ | h | h⟩ | ⟨r, post, h, -⟩
    · rw [hP] at h; exact (hs _ _ h).elim
    · exfalso
      cases hF : T.F t with
      | nil => rw [hF] at h; exact h
      | cons x F' =>
        rw [hF] at h
        rcases h with h | ⟨h, h'⟩
        · exact h hz.1
        · exact real_glob V C hv ((T.path t).sub _ (by rw [hF]; exact .head _)) h h' T
    · exact h
    · rw [hQ] at h; cases h
  have fine := all_fine V C hv hall
  obtain ⟨i, hi, hre⟩ := last_exit V.set hR (hP ▸ hF.2) fine
  obtain ⟨ex, hex⟩ := hall (i := i) (j := 0) (n := 0) (z := .exit) (by simp [ownAt, hre])
  have near {i' : Nat} (h : i' ≤ i) : Nears runs H t i' := .inl ⟨ex, i, 0, _, h, hex⟩
  have ht : T.tag t i = none := by
    cases ht : T.tag t i with
    | none => rfl
    | some x =>
      obtain ⟨-, ⟨m, hd⟩, -⟩ := rec_did V C hv ht hre ((near le_rfl).gone V)
      exact hd.stay.elim
  have tag_lt {i' : Nat} {x : Entry} (h : T.tag t i' = some x) : i' < i := by
    have := Track.tag_lt_len h
    rcases Nat.lt_or_eq_of_le (show i' ≤ i by rw [hP] at this; omega) with h1 | rfl
    · exact h1
    · rw [ht] at h; cases h
  refine ⟨⟨ex, i, hex, fun {e' i' j y} he' => ?_⟩, fun x hx hd => ?_⟩
  · obtain ⟨i1, n, r, h1, hr, hy⟩ := V.he.own_at he'
    cases h1
    have := (List.getElem?_eq_some_iff.1 hr).1
    rcases Nat.lt_or_eq_of_le (show i' ≤ i by omega) with h1 | rfl
    · exact .inr h1
    · rw [hre] at hr; cases hr
      obtain rfl : j = 0 := by rcases j with _ | j <;> simp at hy ⊢
      exact .inl (V.only hre rfl he' hex)
  have h0 := Track.lt_all (a := fun t => ans (World.clu t)) (N := fun t => sq (World.clu t)) V t
  have nofail {z : Entry} {i1 : Nat} {r : Rec} (h : (T.P t)[i1]? = some r) (h' : r.fails = true) : False := by
    rw [fine r (hP ▸ List.mem_of_getElem? h)] at h'; cases h'
  obtain ⟨i', h1⟩ : ∃ i', T.tag t i' = some x := by
    rcases (T.path t).placed h0 hx with h | ⟨i', h1, h2, h3, h4⟩ | h | ⟨-, i1, z, r, -, h2, h3, -⟩
    · exact h
    · exfalso
      obtain ⟨i0, hi0⟩ : ∃ i0, T.tag t i0 = some elect0 := by
        rcases (T.path t).placed h0 elect0_mem with h | ⟨_, _, h, _⟩ | h | ⟨-, i1, z, r, -, h2, h3, -⟩
        · exact h
        · cases h
        · rw [hF.1] at h; cases h
        · exact (nofail (z := z) h2 h3).elim
      have hlt := (h4 hi0).2 (elect0_lt hx h2)
      have hlt' := tag_lt hi0
      obtain ⟨i2, h5, h6, h7⟩ : ∃ i2 ≤ i, i0 < i2 ∧ T.told t i2 = T.told t i' := by
        rw [hP] at h1
        rcases Nat.lt_or_eq_of_le (show i' ≤ i + 1 by omega) with h | rfl
        · exact ⟨i', by omega, hlt, rfl⟩
        · exact ⟨i, le_rfl, hlt', (toldAt_stay ht).symm⟩
      have := flag_at V C.told (same_all V C) hi0 h6 (by rw [hP]; omega) (near h5) fun _ _ _ _ => .inr trivial
      rw [h7, Track.told, h3] at this
      exact of_decide_eq_false this.symm (hd h2)
    · rw [hF.1] at h; cases h
    · exact (nofail (z := z) h2 h3).elim
  obtain ⟨r, hr⟩ := to_over V C hv (.inl h1) (near (tag_lt h1))
  exact ⟨i', r, hr⟩
end

/-- No thread of a cluster in which something was done was cancelled. -/
theorem not_cancelled {H : Exec (ids (Thread k) Nat Nat Loc) E} (V : View k d runs st H) {t u : Thread k} {e : E} {r : Thread k × Nat} {j : Nat} {y : Ev Loc} (hu : World.clu u = World.clu t) (hev : H.ev e = .own u r j y) : ¬∃ t' i, (k.prog d).Cancels runs t' i ((k.prog d).clu ((k.prog d).cta t)) := by
  rintro ⟨t', i, h⟩
  have := (V.sched.2.2 t' i _ h).2 u ((V.set.clu_eq u.1).trans (hu.trans (V.set.clu_eq t.1).symm))
  obtain ⟨i1, n, r', -, hr, -⟩ := V.he.own_at hev
  rw [this] at hr; simp at hr
end Lachesis.GemmListener

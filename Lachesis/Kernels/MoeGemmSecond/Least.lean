import Kernels.MoeGemmSecond.Stall
import Kernels.MoeGemmSecond.Admitted

/-! # The first wait that never ends has what it waits for -/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

/-- In which order the waits of one record come. -/
def sub (j : Nat) : Op Empty .thread → Nat
  | .read _ (.wait (.reached n)) _ => if n = 32 then 0 else 5
  | .read _ (.wait (.cmp .eq ..)) _ => if j = 4 then 2 else 4
  | .read _ (.wait (.cmp ..)) _ => 3
  | _ => 1
theorem sub_le (j : Nat) (op : Op Empty .thread) : sub j op ≤ 5 := by unfold sub; split <;> (try split) <;> omega

open Classical in
/-- The entry of a record. -/
noncomputable def entryAt (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (F' : Thread k → List Entry) (t : Thread k) (i : Nat) : Entry :=
  if h : ∃ x, Play.Came k d runs P ts F' t i x then h.choose else ⟨0, 0, 0, .ptr⟩

/-- When an event waits. -/
noncomputable def rk (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (F' : Thread k → List Entry) {E : Type} (G : Exec (ids (Thread k) Nat Nat Loc) E) (b : E) : Nat := match G.ev b with
  | .own t (_, i) j (.acc acc) => 8 * tau k t.1 (wp t) (entryAt k d runs P ts F' t i) + sub j acc.op
  | _ => 0

namespace Hang
variable {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {D : E → Prop} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
  (A : Hang k d runs G D P Q ts F' z) {H : Exec (ids (Thread k) Nat Nat Loc) {e // D e}} (hp : G.RestrictsTo D H) (hH : H.Admitted)
  {t u : Thread k} {i i' j j' m : Nat} {x x' y : Entry} {b e : E} {v : Ev Loc} {acc : Access Loc Empty .thread}
include A

theorem came_eq (h : Play.Came k d runs P ts F' t i x) (h' : Play.Came k d runs P ts F' t i x') : x = x' := by
  have hl := (A.L t).path.split.2
  have lt {x : Entry} {r : Rec} (h : Seen k d runs P ts t i x r) : i < (P t).length := (List.getElem?_eq_some_iff.1 h.rec_).1
  rcases h with ⟨_, h⟩ | ⟨h, F, h1⟩ <;> rcases h' with ⟨_, h'⟩ | ⟨h', F', h1'⟩
  · have := h.tag.symm.trans h'.tag; cases this; rfl
  · have := lt h; omega
  · have := lt h'; omega
  · rw [h1] at h1'; cases h1'; rfl

theorem rk_halt (h : Halt k d runs G D P ts F' t x i j acc b) : rk k d runs P ts F' G b = 8 * tau k t.1 (wp t) x + sub j acc.op := by
  unfold rk; rw [h.ev]
  have hx : ∃ x, Play.Came k d runs P ts F' t i x := ⟨x, h.came⟩
  simp only [entryAt, dite_eq_left hx, A.came_eq hx.choose_spec h.came]

theorem came_mem (h : Play.Came k d runs P ts F' t i x) : x ∈ plan t := by
  rcases h with ⟨_, h⟩ | ⟨-, F, h⟩
  · exact h.mem
  · rw [(A.L t).path.split.1, h]; simp

theorem wp8 (t : Thread k) : wp t < 8 := by have := t.2.isLt; have := A.set.nthreads; change t.2.val / 32 < 8; omega

include hp hH in
/-- **Who waits no sooner has come as far**: a thread is past an entry whose time is not after the first wait's, or waits there no sooner. -/
theorem reach (hb : G.WaitsAt D b) (hmin : ∀ b', G.WaitsAt D b' → rk k d runs P ts F' G b ≤ rk k d runs P ts F' G b') (hy : y ∈ plan u) (h : 8 * tau k u.1 (wp u) y ≤ rk k d runs P ts F' G b) :
    (∃ i r, Seen k d runs P ts u i y r ∧ ∀ e j v, G.ev e = .own u (u, i) j v → D e) ∨ ∃ i j acc b', Halt k d runs G D P ts F' u y i j acc b' ∧ rk k d runs P ts F' G b ≤ 8 * tau k u.1 (wp u) y + sub j acc.op := by
  have W := A.play hp hH
  have hro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨_, _, _, _, h, _⟩ := id A.he; exact h
  by_cases hall : ∀ e r j v, G.ev e = .own u r j v → D e
  · left
    have hx := A.over u hall
    have hE := (A.L u).ends
    have hF : F' u = [] := by
      generalize hQ : Q u = q at hE
      generalize hF : F' u = f at hE
      have T := truth W.V W.L
      have e1 := (A.L u).eq
      rw [hQ] at e1
      have ev {r' : Rec} {i' j' m' : Nat} {y : Ev Loc} (hr' : (runs u)[i']? = some r') (hy : (r'.own[j']?).bind (·[m']?) = some y) : ∃ e : {e // D e}, H.ev e = .own u (u, i') j' y := by
        obtain ⟨e, he⟩ := A.he.own_event (t := u) (i := i') (k := j') (j := m') (x := y) (by simp only [ownAt, hr', Option.bind_some]; exact hy)
        exact ⟨⟨e, hall _ _ _ _ he⟩, (ev_iff hp _).2 he⟩
      cases hE with
      | live hv => obtain ⟨r, y, hv⟩ := hv; exact (hx r y hv).elim
      | over => rfl
      | @untold r0 rs _ hq0 ho' =>
        exfalso
        have hr0 : (runs u)[(P u).length]? = some r0 := by rw [e1]; simp
        refine ho' fun st hst fp v hm hfix a hi => ?_
        obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 hst
        obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 hm
        obtain ⟨e, he⟩ := ev hr0 (j' := k1) (m' := j1) (y := .acc ⟨fp, .read .weak .ret v⟩) (by simp [hk, hj1])
        exact W.V.heard he hfix hi
      | @wrong x r0 rs F'' hx' ho' hbad =>
        exfalso
        have hr0 : (runs u)[(P u).length]? = some r0 := by rw [e1]; simp
        have hT := T _ u x r0 rs F'' hQ hF ho' rfl
        obtain ⟨⟨i9, j9, o9, ins9, hm9⟩, hs, hc⟩ := hx'.parts ho'
        rcases hc with hb' | ⟨i1, j2, sem, v, h⟩
        · -- a record that failed says so, and nothing done does
          obtain ⟨st, h1, h2⟩ := StepOut.fails_iff.1 (hbad hb')
          obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 h1
          obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 h2
          obtain ⟨e, he⟩ := ev hr0 (j' := k1) (m' := j1) (y := .fail) (by simp [hk, hj1])
          exact A.calm e.1 _ _ _ e.2 ((ev_iff hp e).1 he)
        · obtain ⟨e, he⟩ := ev hr0 h
          exact hT (.inr ⟨e, i1, sem, v, he⟩)
      | doomed ht hd =>
        exfalso
        obtain ⟨i, x, r, h1, h2, h3, h4⟩ := hd
        rcases W.on_path h3 with ⟨h, -⟩ | ⟨x', hs⟩
        · rw [h1] at h; cases h
        · have := h1.symm.trans hs.tag; cases this
          refine h4 (W.ptr_zero hs h2 fun h => ?_)
          obtain ⟨e, he⟩ := ev (A.in_runs hs.rec_) h
          exact ⟨e, ⟨_, hs⟩, he⟩
    have hf := (A.L u).path.split
    rw [hF, List.append_nil] at hf
    have hy' := hy
    rw [hf.1] at hy
    obtain ⟨o, ho, rfl⟩ := List.mem_filterMap.1 hy
    obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 ho
    have hl : i' < (P u).length := by rw [← hf.2]; exact (List.getElem?_eq_some_iff.1 hi').1
    rcases (A.L u).path.at (List.getElem?_eq_getElem hl) with ⟨h1, -⟩ | ⟨y, -, h2, h3, h4⟩
    · rw [hi'] at h1; cases h1
    · rw [hi'] at h2; cases h2
      exact ⟨i', _, ⟨hi', List.getElem?_eq_getElem hl, h3, h4, hy'⟩, fun e j v he => hall _ _ _ _ he⟩
  · push Not at hall
    obtain ⟨e, r, j0, v0, he, hne⟩ := hall
    obtain ⟨b', hb', hpo⟩ := A.hh.held e ⟨_, _, _, _, he⟩ hne
    obtain ⟨t', x', i', j', acc', hs⟩ := A.halt hp hH hb'
    obtain rfl : t' = u := by
      rcases hpo with rfl | hpo
      · have := he.symm.trans hs.ev; cases this; rfl
      · obtain ⟨u1, r1, r2, k1, k2, y1, y2, h1, h2, -⟩ := hpo
        rw [hs.ev] at h1; rw [he] at h2; cases h1; cases h2; rfl
    have hr := hmin b' hb'
    rw [A.rk_halt hs] at hr
    have hs5 := sub_le j' acc'.op
    have hx' := A.came_mem hs.came
    rcases Nat.lt_trichotomy (y.at_ k t'.1) (x'.at_ k t'.1) with hlt | heq | hlt
    · left
      obtain ⟨i2, r2, h1, h2⟩ := W.came_past hs.came hy hlt
      exact ⟨i2, r2, h2, fun e j v he => A.done_before hb' hs.ev he (.inl h1)⟩
    · right
      have hxy : x' = y := by
        have hsp := (spanProg k t'.1 (wp t') (ln t' = Elected k t'.1 (wp t')) (A.wp8 t')).1
        obtain ⟨n1, h1⟩ := List.mem_iff_getElem?.1 hx'
        obtain ⟨n2, h2⟩ := List.mem_iff_getElem?.1 hy
        rcases Nat.lt_trichotomy n1 n2 with h | rfl | h
        · obtain ⟨g1, h1⟩ := List.getElem?_eq_some_iff.1 h1; obtain ⟨g2, h2⟩ := List.getElem?_eq_some_iff.1 h2
          have := List.pairwise_iff_getElem.1 hsp n1 n2 g1 g2 h
          rw [h1, h2] at this; unfold Entry.at_ at heq; omega
        · rw [h1] at h2; cases h2; rfl
        · obtain ⟨g1, h1⟩ := List.getElem?_eq_some_iff.1 h1; obtain ⟨g2, h2⟩ := List.getElem?_eq_some_iff.1 h2
          have := List.pairwise_iff_getElem.1 hsp n2 n1 g2 g1 h
          rw [h1, h2] at this; unfold Entry.at_ at heq; omega
      subst hxy
      exact ⟨i', j', acc', b', hs, hr⟩
    · exfalso
      have := tau_lt hx' hy (A.wp8 t') hlt
      omega

/-- A thread is past an entry whose time is before the first wait's. -/
theorem past_ (hb : G.WaitsAt D b) (hmin : ∀ b', G.WaitsAt D b' → rk k d runs P ts F' G b ≤ rk k d runs P ts F' G b') (hp : G.RestrictsTo D H) (hH : H.Admitted) (hy : y ∈ plan u) (h : 8 * tau k u.1 (wp u) y + 5 < rk k d runs P ts F' G b) :
    ∃ i r, Seen k d runs P ts u i y r ∧ ∀ e j v, G.ev e = .own u (u, i) j v → D e := by
  rcases A.reach hp hH hb hmin hy (by omega) with h | ⟨i, j, acc, b', -, h'⟩
  · exact h
  · have := sub_le j acc.op; omega
end Hang
end Lachesis.MoeGemmSecond

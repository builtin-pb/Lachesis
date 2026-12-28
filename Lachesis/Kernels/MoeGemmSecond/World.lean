import Kernels.MoeGemmSecond.Rounds
import Proofs.Kit.Warp.Lanes

/-! # A whole execution: every record as planned, and each thread's last -/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

/-- A line goes on to a line, but for the last, which ends the thread. -/
noncomputable def stays (p : Nat) : Bool := match line p with
  | (_, .bra t) => Nat.blt t 1750 && Nat.blt (p + 1) 1750
  | (_, .brx ..) => false
  | (g, .exit) => g == none
  | _ => Nat.blt (p + 1) 1750
theorem all_stay : ∀ p < 1750, stays p = true := by
  have : (List.range 1750).all stays = true := by decide +kernel
  exact fun p hp => List.all_eq_true.1 this p (List.mem_range.2 hp)

variable {k : KLaunch} {d : KDecoded}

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
    have hl : s.pc < 1750 := by have := (List.getElem?_eq_some_iff.1 hc).1; rwa [h.length t] at this
    have hln : line s.pc = (g, i) := Option.some.inj ((h.code t (Nat.ble_eq_true_of_le hl)).symm.trans hc)
    have hst := all_stay s.pc hl
    have hpc := hF.pc hf
    have hz : ¬z.pc < 1750 := fun hlt => by
      have := h.code t (Nat.ble_eq_true_of_le hlt)
      unfold Exited at hx; rw [this] at hx; cases hx
    unfold stays at hst; rw [hln] at hst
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

namespace Play
variable {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g : Nat} {x x' : Entry} {r r' : Nat} {e e' a b q f i0 i1 : E} {y y' : Ev Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- In an execution of all the runs nothing was heard wrong. -/
theorem whole (hX : (k.prog d).Executes runs H) (t : Thread k) : Q t = [] ∧ P t = pre t := by
  have e1 := (W.L t).eq
  suffices h : Q t = [] by exact ⟨h, by rw [e1, h, List.append_nil]⟩
  have T := truth W.V W.L
  have ev {r : Rec} {i j : Nat} {y : Ev Loc} (hr : (pre t)[(P t).length]? = some r) (hy : (r.own[i]?).bind (·[j]?) = some y) : ∃ e, H.ev e = .own t (t, (P t).length) i y :=
    hX.own_event (by
      obtain ⟨tl, he, -⟩ := (W.L t).tail
      simp only [ownAt, he, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hr).1, hr, Option.bind_some]; exact hy)
  have hE := (W.L t).ends
  generalize hQ : Q t = q at hE
  generalize hF : F' t = f at hE
  rw [hQ] at e1
  cases hE with
  | live | over | doomed => rfl
  | @untold r0 rs _ hq ho' =>
    exfalso
    have hr0 : (pre t)[(P t).length]? = some r0 := by rw [e1]; simp
    refine ho' fun st hst fp v hm hfix a hi => ?_
    obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 hst
    obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨e, he⟩ := ev hr0 (i := k1) (j := j1) (y := .acc ⟨fp, .read .weak .ret v⟩) (by simp [hk, hj1])
    exact W.V.heard he hfix hi
  | @wrong x r0 rs F'' hx ho' hb =>
    exfalso
    have hr0 : (pre t)[(P t).length]? = some r0 := by rw [e1]; simp
    refine T _ t x r0 rs F'' hQ hF ho' rfl ?_
    obtain ⟨-, hs, hb' | ⟨i1, j2, sem, v, h⟩⟩ := hx.parts ho'
    · exact .inl ⟨hb', fun h => hX.own_event h⟩
    · obtain ⟨e, he⟩ := ev hr0 h
      exact .inr ⟨e, i1, sem, v, he⟩

/-- Every thread has come to its end. -/
structure Done (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (F' : Thread k → List Entry) (z : Thread k → State) : Prop where
  left : ∀ t, F' t = []
  exited : ∀ t, Exited (env k d t) (z t)
  fine : ∀ t, ∀ r ∈ runs t, r.fails = false
  run : ∀ t, Run (env k d t) (env k d t).start (runs t) (z t)

variable (hD : Done k d runs F' z) (hX : (k.prog d).Executes runs H)
include hD hX

theorem seen_all (hx : x ∈ plan t) : ∃ i r, Seen k d runs P ts t i x r := by
  have hf := (W.L t).path.split
  rw [hD.left t, List.append_nil] at hf
  have hx' := hx
  rw [hf.1] at hx
  obtain ⟨o, ho, rfl⟩ := List.mem_filterMap.1 hx
  obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 ho
  have hl : i' < (P t).length := by rw [← hf.2]; exact (List.getElem?_eq_some_iff.1 hi').1
  rcases (W.L t).path.at (List.getElem?_eq_getElem hl) with ⟨h1, -⟩ | ⟨y, -, h2, h3, h4⟩
  · rw [hi'] at h1; cases h1
  · rw [hi'] at h2; cases h2
    exact ⟨i', _, hi', List.getElem?_eq_getElem hl, h3, h4, hx'⟩

omit hD in
theorem do_ {rc : Rec} (hs : Seen k d runs P ts t i x rc) (h : (rc.own[j]?).bind (·[p]?) = some y) : ∃ e, Doo t x i j y e := by
  obtain ⟨e, he⟩ := hX.own_event (t := t) (i := i) (k := j) (j := p) (x := y) (by simp only [ownAt, W.in_runs hs.rec_, Option.bind_some]; exact h)
  exact ⟨e, ⟨_, hs⟩, he⟩

/-- Every thread waits for the last meeting, and exits after it. -/
theorem last_meet (t : Thread k) : ∃ yb ib w b, Doo t yb ib 2 (metW (ld t.1) 2 w) b ∧ ∃ ex, H.IsExit ex ∧ H.ctaOf ex = t.1.val ∧ H.BasePath b ex ∧ H.Before b ex := by
  obtain ⟨-, yb, hyb, ⟨q, hq⟩, -⟩ := has_round k t.1 (wp t) (ln t = Elected k t.1 (wp t)) 2 (.inr rfl)
  obtain ⟨ib, rb, hsb⟩ := W.seen_all hD hX hyb
  have hd := hsb.is
  unfold Is at hd; rw [hq] at hd
  obtain ⟨w, hw⟩ : ∃ v', (rb.own[2]?).bind (·[0]?) = some (metW (ld t.1) 2 v') := by cases hd; exact ⟨_, rfl⟩
  obtain ⟨b, Db⟩ := W.do_ hX hsb hw
  obtain ⟨i, hi, hre⟩ := last_exit W.set (hD.run t) (hD.exited t) (hD.fine t)
  obtain ⟨ex, hex⟩ := hX.own_event (t := t) (i := i) (k := 0) (j := 0) (x := .exit) (by simp [ownAt, hre])
  have hlt : ib < i := by
    have h1 := (List.getElem?_eq_some_iff.1 (W.in_runs hsb.rec_)).1
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (hi ▸ h1)) with h | h
    · exact h
    · subst h
      rw [W.in_runs hsb.rec_] at hre
      cases Option.some.inj hre; simp at hw
  exact ⟨yb, ib, w, b, Db, ex, ⟨_, _, _, hex⟩, W.cta_own hex, W.po_path Db.ev hex (.inl hlt) Db.tc (by simp [tcgen05, hex]),
    .single (.inl (.inl ⟨.inl (by simp [Exec.blocks, acc?, Db.ev, Op.blocks]), W.po Db.ev hex (.inl hlt), .inl (by simp [Exec.acq, acc?, Db.ev, Op.acq])⟩))⟩

/-- **An access of another block's memory is within its life**: it comes after the pair has met first, and before it has met last. -/
theorem life (hc : ld c = ld t.1) (hc' : c < 148) (D : Doo t x i j y e) (hx : 1 < x.at_ k t.1) (he : e' = e ∨ H.issueOf e' = some e) (hg : ∀ (u : Thread k) (x : Entry) (i : Nat) (w : Val) (b : E), u.1.val = c → Doo u x i 2 (metW (ld u.1) 2 w) b → H.BaseOrBefore e' b) : H.InLifetime c e' := by
  obtain ⟨u, hu, -⟩ := W.thread c 0 hc' (by decide)
  constructor
  · obtain ⟨yb, ib, w, b, hib, -, Db⟩ := W.meet_wait D (n := 0) (by decide) (by simpa [meetAt] using hx)
    obtain ⟨ya, ia, y2, a, Da, -, -, hbef, -⟩ := W.meet_all Db (by decide) (u := u) (by rw [hu, hc])
    have h1 : H.Before a e := hbef.trans (.single (.inl (.inl ⟨.inl (by simp [Exec.blocks, acc?, Db.ev, Op.blocks]), W.po Db.ev D.ev (.inl hib), .inl (by simp [Exec.acq, acc?, Db.ev, Op.acq])⟩)))
    refine ⟨a, ⟨_, _, _, _, Da.ev⟩, (W.cta_own Da.ev).trans hu, .inr ?_⟩
    rcases he with rfl | he
    · exact h1
    · exact h1.trans (.single (.inl (.inr (.inl he))))
  · obtain ⟨yb, ib, w, b, Db, ex, h1, h2, h3, h4⟩ := W.last_meet hD hX u
    exact ⟨ex, h1, h2.trans hu, (hg u yb ib w b hu Db).imp (·.path h3) (·.trans h4)⟩
end Play
end Lachesis.MoeGemmSecond

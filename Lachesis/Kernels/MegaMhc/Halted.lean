import Kernels.MegaMhc.Loops
import Kernels.MegaMhc.CellEnds
import Kernels.MegaMhc.Bars

/-! # Nobody stops at a line of its own

What a thread does at the lines that wait and are no mbarrier's: the allocation, the barriers, and the free. Where all that such a wait counts have arrived, it answers. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000

private theorem last_all : (Tag.all.all fun t => t.log.items.all fun it => !Nat.beq it.pc 4179 || !t.goes && t.log.items.all fun it' => !Nat.beq it'.pc 4179 || Nat.beq it'.o it.o) = true := by decide +kernel
private theorem last_next : (Tag.all.all fun t => !(t.log.items.any fun it => Nat.beq it.pc 4179) || Tag.all.all fun t' => !t.next t' || t' == .exit) = true := by decide +kernel
private theorem free_all : (Tag.all.all fun t => t.log.items.all fun it => !Nat.beq it.pc 4183 || it.on.isNone && it.args == [.var 4, .lit 256]) = true := by decide +kernel
private theorem line_53 : lines 53 = (none, .alloc (.disp 40 32 0) (.reg 41)) := by decide +kernel
private theorem line_4183 : ∃ a b, (lines 4183).2 = .dealloc a b := by
  have : (match (lines 4183).2 with | .dealloc .. => true | _ => false) = true := by decide +kernel
  split at this
  · exact ⟨_, _, by assumption⟩
  · cases this

/-- After a leg with the last barrier there is only the exit. -/
theorem Who.last_one {u : Who} (f : u.Fits) {j j' : Nat} {x x' : Tag × Spot} (h : u.sched j = some x) (h' : u.sched j' = some x') {it it' : Item} (hi : it ∈ x.1.log.items) (hi' : it' ∈ x'.1.log.items) (hp : it.pc = 4179) (hp' : it'.pc = 4179) : j = j' ∧ it.o = it'.o := by
  have ne : ∀ {t : Tag} {it : Item}, it ∈ t.log.items → it.pc = 4179 → t ≠ .exit := fun h1 h2 h3 => by
    have := Tag.out_item (.inr h3) h1 (by rw [h2]; decide +kernel)
    subst h3
    have h4 : (Tag.exit.log.items.all fun it => !Nat.beq it.pc 4179) = true := by decide +kernel
    have := List.all_eq_true.1 h4 _ h1
    rw [h2] at this; cases this
  have key : ∀ {j j' : Nat} {x x' : Tag × Spot}, u.sched j = some x → u.sched j' = some x' → ∀ {it it' : Item}, it ∈ x.1.log.items → it' ∈ x'.1.log.items → it.pc = 4179 → it'.pc = 4179 → ¬j < j' := by
    intro j j' x x' h h' it it' hi hi' hp hp' hlt
    have after : ∀ {y}, u.sched (j + 1) = some y → y.1 = .exit := fun {y} hy => by
      obtain ⟨z, h1, h2⟩ := linked f hy
      cases h.symm.trans h1
      have h3 := List.all_eq_true.1 last_next _ (Tag.mem_all _ (okay f h))
      rw [show (x.1.log.items.any fun it => Nat.beq it.pc 4179) = true from List.any_eq_true.2 ⟨it, hi, by rw [hp]; rfl⟩, Bool.not_true, Bool.false_or] at h3
      have := List.all_eq_true.1 h3 _ (Tag.mem_all _ (okay f hy))
      rw [h2.next] at this; simpa using this
    have down : ∀ n, ∀ {y}, u.sched (j + 2 + n) = some y → False := fun n => by
      induction n with
      | zero =>
        intro y hy
        obtain ⟨z, h1, h2⟩ := linked f hy
        have := h2.next
        rw [after h1] at this
        cases hy' : y.1 <;> rw [hy'] at this <;> cases this
      | succ n ih =>
        intro y hy
        obtain ⟨z, h1, -⟩ := linked f hy
        exact ih h1
    rcases Nat.lt_or_eq_of_le (show j + 1 ≤ j' from hlt) with h1 | rfl
    · exact down (j' - (j + 2)) (by rw [show j + 2 + (j' - (j + 2)) = j' by omega]; exact h')
    · exact ne hi' hp' (after h')
  obtain rfl : j = j' := Nat.le_antisymm (Nat.le_of_not_lt (key h' h hi' hi hp' hp)) (Nat.le_of_not_lt (key h h' hi hi' hp hp'))
  cases h.symm.trans h'
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 last_all _ (Tag.mem_all _ (okay f h))) it hi
  rw [hp, show Nat.beq 4179 4179 = true from rfl, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.2 it' hi'
  rw [hp'] at h2
  exact ⟨rfl, (Nat.eq_of_beq_eq_true (by simpa using h2)).symm⟩

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X) {κ : Fin S.launches.length} {u v : Threads S} {i j : Nat} {a : Access Loc Empty .thread}

/-- **A thread that has begun a step has done it, or halts there**, or that is its exit. -/
theorem on (st : X.Stops κ) (hv : v.1 = κ) {e : X.E} {k : Nat} {z : Ev Loc} (he : X.H.ev e = .own v (v, i) k z) (hne : (X.all v)[i]? ≠ some ⟨[[.exit]], []⟩) : X.Here v (i + 1) ∨ ∃ j a, X.Halts v i j a := by
  rcases st.stands v hv with ⟨e', n, q, h⟩ | ⟨i', j, a, h⟩
  · obtain ⟨h1, -, h2⟩ := Run.all_there h
    have := Guide.lt_of he
    have : i ≠ n := by rintro rfl; exact hne h2
    exact .inl ((Run.here h).mono (by omega))
  · rcases h.last he with h1 | ⟨rfl, -⟩
    · exact .inl (h.here.mono h1)
    · exact .inr ⟨j, a, h⟩

/-- A halt where the warp does not meet, in the record of a line where it does. -/
theorem halts_rest (h : X.Halts u i j a) (hno : ¬W.AtMeet u i a) {s' : State} {x : Nat} {ord agree : Bool} {good : Offers → List (List (Ev Loc)) → Prop} (M : Meets ⟨S, u.1⟩ u.2 (W.st u i) s' x ord agree good ((X.all u)[i]'h.lt)) :
    ∃ ins b c, ∃ rest : List (List (Ev Loc)), ∃ j' m : Nat, (X.all u)[i]'h.lt = ⟨met ⟨S, u.1⟩ u.2 (W.st u i) x ord ins b c ++ rest, []⟩ ∧ good ins rest ∧ j = 2 + j' ∧ (rest[j']?).bind (·[m]?) = some (Ev.acc a) := by
  obtain ⟨-, -, -, -, -, -, -, -, m, hm⟩ := W.halts_step h
  have hb := h.blocks
  obtain ⟨-, ins, ⟨-, b, c, rest, hr, hg⟩ | ⟨-, hr⟩⟩ := M <;> rw [hr] at hm
  · rcases j with _ | _ | j
    · rcases m with _ | _ | m <;> simp [met] at hm
      subst hm; cases hb
    · rcases m with _ | m <;> simp [met] at hm
      exact (hno ⟨_, _, hm.symm⟩).elim
    · exact ⟨ins, b, c, rest, j, m, hr, hg, by omega, by simpa [met] using hm⟩
  · rcases j with _ | _ | j <;> rcases m with _ | m <;> simp [missed] at hm

/-- Nobody stops at the free. -/
theorem no_free (h : X.Halts u i j a) (hno : ¬W.AtMeet u i a) (hp : (W.st u i).pc = 4183) : False := by
  obtain ⟨l, x, it, h1, h2, h3, hI, -⟩ := W.halts_step h
  have h4 := List.all_eq_true.1 (List.all_eq_true.1 free_all _ (Tag.mem_all _ (W.tag_ok u h1))) it h2
  rw [← hI.pc, hp, show Nat.beq 4183 4183 = true from rfl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h4
  obtain ⟨b, c, h5⟩ := line_4183
  have A := hI.at_ (W.coded u) (W.next u h.lt) h4.1
  rw [← hI.pc, hp, h5, h4.2] at A
  have hB := W.based u
  have h6 : W.val u l 4 = (W.who u).base := W.val_low u h1 rfl
  obtain ⟨-, -, -, rest, j', m, -, hg, -, hm⟩ := W.halts_rest h hno (At.dealloc (b := (W.who u).base) (X.setup u.1) (by rw [← h6]; exact A) (by omega))
  have hb := h.blocks
  split at hg
  · obtain ⟨v, v', rfl⟩ := hg
    rcases j' with _ | j' <;> rcases m with _ | _ | m <;> simp at hm <;> subst hm <;> cases hb
  · subst hg; simp at hm

/-- **Who halts at a barrier** has arrived there. -/
theorem halts_bar (h : X.Halts u i j a) (hno : ¬W.AtMeet u i a) (hb : isBar (lines (W.st u i).pc).2 = true) : ∃ b n v v' e, ∃ h16 : b < 16, (lines (W.st u i).pc).2 = .bar (.imm b) (.imm n) .sync ∧
    X.H.ev e = .own u (u, i) 2 (bArr u.1.val u.2.1.val ⟨b, h16⟩ n v) ∧ a = ⟨[barOf u.1.val u.2.1.val ⟨b, h16⟩], .read (.strong .acquire .cta) (.wait (.past v.phase)) v'⟩ ∧ j = 3 := by
  obtain ⟨l, x, it, h1, h2, h3, hI, -⟩ := W.halts_step h
  rw [hI.pc] at hb ⊢
  obtain ⟨b, n, h16, h5, M⟩ := W.bar_rec h1 h2 hb h.lt hI
  obtain ⟨ins, p, q, rest, j', m, hr, ⟨v, v', rfl⟩, rfl, hm⟩ := W.halts_rest h hno M
  have hbl := h.blocks
  rcases j' with _ | _ | j' <;> rcases m with _ | m <;> simp at hm
  · subst hm; cases hbl
  · obtain ⟨e, he⟩ := h.before (j' := 2) (m := 0) (by omega) (by rw [Guide.own_rec h.lt, hr]; rfl)
    exact ⟨b, n, v, v', e, h16, h5, he, hm.symm, rfl⟩

/-- **At a barrier of the block** nobody halts once all of its threads have arrived. -/
theorem no_block (st : X.Stops κ) (h : X.Halts u i j a) (hno : ¬W.AtMeet u i a) (hp : meetsAll (W.st u i).pc = true)
    (all : ∀ v : Threads S, v.1 = u.1 → v.2.1.val = u.2.1.val → ∃ i' e y, crossed (W.st v) i' = crossed (W.st u) i ∧ X.H.ev e = .own v (v, i') 2 (Guide.comes v y)) : False := by
  have hbar : isBar (lines (W.st u i).pc).2 = true ∧ ∀ b n, (lines (W.st u i).pc).2 = .bar (.imm b) (.imm n) .sync → b = 0 ∧ n = 0 := by
    have hp : (W.st u i).pc = 462 ∨ (W.st u i).pc = 4179 := by simpa [meetsAll] using hp
    have h1 : ∀ p ∈ [462, 4179], (lines p).2 = .bar (.imm 0) (.imm 0) .sync := by decide +kernel
    have h1 := h1 (W.st u i).pc (by simpa using hp)
    rw [h1]; exact ⟨rfl, fun b n h => by cases h; exact ⟨rfl, rfl⟩⟩
  obtain ⟨b, n, v, v', e, h16, h1, he, rfl, -⟩ := W.halts_bar h hno hbar.1
  obtain ⟨rfl, rfl⟩ := hbar.2 b n h1
  have B := W.word u.1 u.2.1.val ((X.setup u.1).cta u.2)
  have lone : (sid S).Lone ((some u.1.val, .bar u.2.1.val 0) : Loc) := Launches.lone nofun
  have hph := B.phase X.ha (t := u) (a := e) ⟨_, _, _, he⟩
  rw [W.turn_own he, show X.H.rv e = v by simp [Exec.rv, Exec.acc?, he, Op.rv?]] at hph
  obtain ⟨w, hw⟩ := st.last_ ((some u.1.val, .bar u.2.1.val 0) : Loc)
  have hlt := B.last X.ha (p := crossed (W.st u) i) (t0 := u) (fun t ht => by
    rw [Guide.cta_of] at ht
    obtain ⟨h2, h3⟩ := Prod.mk.inj ht
    obtain ⟨i', e', y, h4, h5⟩ := all t (Fin.ext h2) h3
    have h6 : (⟨[((some t.1.val, .bar t.2.1.val 0) : Loc)], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 768 1) none y⟩ : Access Loc Empty .thread) = ⟨[((some u.1.val, .bar u.2.1.val 0) : Loc)], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 768 1) none y⟩ := by rw [h2, h3]
    exact ⟨e', ⟨_, _, _, h5.trans (by unfold Guide.comes; rw [h6])⟩, by rw [W.turn_own h5, h4]⟩) (Guide.cta_of u) hw.1 hw.2.1 hw.2.2
  obtain ⟨s, hs, -⟩ := B.wv_bar X.ha hw.1 hw.2.1
  have hf : ([((some u.1.val, .bar u.2.1.val 0) : Loc)]).map (sid S).byte = [((some u.1.val, .bar u.2.1.val 0) : Loc)] := by rw [List.map_cons, lone.byte]; rfl
  have := h.obj st (v0 := .bar s) rfl (l0 := (some u.1.val, .bar u.2.1.val 0)) (hf ▸ List.mem_singleton_self _ : ((some u.1.val, .bar u.2.1.val 0) : Loc) ∈ ([((some u.1.val, .bar u.2.1.val 0) : Loc)]).map (sid S).byte) fun w' l' h1 h2 => by
    have h1 : l' ∈ ([((some u.1.val, .bar u.2.1.val 0) : Loc)]).map (sid S).byte := h1
    rw [hf, List.mem_singleton] at h1; subst h1
    by_cases hc : w' = w
    · rw [hc, hs]
    · rcases X.ha.wf.co_total w' w h2.1 hw.1 ⟨_, h2.2.1, hw.2.1⟩ hc with h3 | h3
      · exact (h2.2.2 w hw.1 hw.2.1 h3).elim
      · exact (hw.2.2 w' h2.1 h2.2.1 h3).elim
  rw [hs] at hlt
  simp only [Val.phase] at hlt
  rw [hph] at this
  simp [Op.withVal, Op.answers, Cond.eval] at this
  omega
end Ways
end Lachesis.MegaMhc

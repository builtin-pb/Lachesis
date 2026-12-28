import Kernels.MegaMhc.Behind
import Kernels.MegaMhc.Clock

/-! # The lanes of a warp wait at the same mbarriers between the same meetings

Of a warp whose lanes all go through its loop, the elected one alone arrives at most words, yet each lane waits as it does (`Tag.pauses`). So where a lane waits, its mates wait too for as many phases, having met as often (`Ways.twin`); and between a wait and the arrival it is for (`back`) the warp meets (`Ways.apart_met`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec

set_option maxRecDepth 100000

namespace Tag
/-- A leg's waits at mbarriers, each with the meetings before it. -/
noncomputable def pauses (t : Tag) : List (Nat × Nat × Mk) := (t.marks.filter (·.k.hops)).map fun m => (t.met m.o, m.a, m.k)
def alone : Tag → Bool
  | res .. | fn _ => true
  | _ => false
/-- That the warp meets between a wait and any later arrival, but for the last of warp 12, and before any arrival. -/
noncomputable def parts (t : Tag) : Bool := t.alone || (t.marks.all fun m' => !m'.k.brings || (Nat.blt 0 (t.met m'.o) && t.marks.all fun m => !m.k.hops || Nat.ble m'.o m.o || Nat.blt (t.met m.o) (t.met m'.o) || (Nat.beq m.a 227600 && !Nat.beq m'.a 227600)))

theorem twins_all : (all.all fun t => decide (t.pauses = t.twin.pauses) && t.parts) = true := by decide +kernel
theorem pauses_twin {t t' : Tag} (h : t.ok = true) (h' : t'.ok = true) (e : t.twin = t'.twin) : t.pauses = t'.pauses := by
  have key : ∀ {t : Tag}, t.ok = true → t.pauses = t.twin.pauses := fun {t} h => by
    have := List.all_eq_true.1 twins_all t (mem_all t h)
    rw [Bool.and_eq_true] at this
    exact of_decide_eq_true this.1
  rw [key h, key h', e]
theorem parts_ok {t : Tag} (h : t.ok = true) (ha : t.alone = false) {m' : Mark} (hm' : m' ∈ t.marks) (hb : m'.k.brings = true) :
    0 < t.met m'.o ∧ ∀ m ∈ t.marks, m.k.hops = true → m.o < m'.o → (m.a = 227600 → m'.a = 227600) → t.met m.o < t.met m'.o := by
  have := List.all_eq_true.1 twins_all t (mem_all t h)
  rw [Bool.and_eq_true, parts, ha, Bool.false_or] at this
  have := List.all_eq_true.1 this.2 m' hm'
  rw [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.blt_eq] at this
  refine ⟨this.1, fun m hm hk ho he => ?_⟩
  have := List.all_eq_true.1 this.2 m hm
  simp only [hk, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at this
  rcases this with (h1 | h1) | ⟨h1, h2⟩
  · omega
  · exact h1
  · rw [he h1] at h2; cases h2
end Tag

/-! ## The count of waits -/
/-- What a wait does to the phases waited for. -/
def bump (x h : Nat) (p : Nat × Mk) : Nat := bif Nat.beq p.1 x then match p.2 with | .hop b => bif (Nat.beq (h % 2) 0) == b then h else h + 1 | _ => h else h
theorem Cnt.run_h (x : Nat) : ∀ (l : List Mark) (s : Cnt), (s.run x l).h = ((l.filter (·.k.hops)).map Mark.act).foldl (bump x) s.h
  | [], _ => rfl
  | m :: l, s => by
    change ((s.step x m).run x l).h = _
    rw [run_h x l]
    obtain ⟨o, a, k⟩ := m
    have : (s.step x ⟨o, a, k⟩).h = if k.hops then bump x s.h (a, k) else s.h := by
      unfold step bump
      cases Nat.beq a x <;> cases k <;> simp [Mk.hops]
      split <;> simp_all
    rw [this]
    cases hk : k.hops <;> simp [hk, Mark.act]

namespace Who
variable {u v : Who}

theorem pauses_alike (m : Mate u v) (hw : 2 ≤ u.w) (f : u.Fits) (f' : v.Fits) {j : Nat} {x y : Tag × Spot} (h : u.sched j = some x) (h' : v.sched j = some y) : x.1.pauses = y.1.pauses := by
  have := twin_alike m hw j
  rw [h, h'] at this
  exact Tag.pauses_twin (okay f h) (okay f' h') (Option.some.inj this)
theorem sched_alike (m : Mate u v) (hw : 2 ≤ u.w) {j : Nat} {x : Tag × Spot} (h : u.sched j = some x) : ∃ y, v.sched j = some y := by
  have := twin_alike m hw j
  rw [h] at this
  obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 this.symm
  exact ⟨y, hy⟩
theorem stands_alike (m : Mate u v) (hw : 2 ≤ u.w) (f : u.Fits) (f' : v.Fits) (x : Nat) : ∀ j, (u.stands x j).h = (v.stands x j).h
  | 0 => rfl
  | j + 1 => by
    change ((u.stands x j).run x (u.marksAt j)).h = ((v.stands x j).run x (v.marksAt j)).h
    rw [Cnt.run_h, Cnt.run_h, stands_alike m hw f f' x j]
    congr 1
    unfold marksAt
    cases h : u.sched j with
    | none =>
      cases h' : v.sched j with
      | none => rfl
      | some y => obtain ⟨_, h1⟩ := sched_alike m.symm (m.w ▸ hw) h'; rw [h] at h1; cases h1
    | some z =>
      obtain ⟨y, h'⟩ := sched_alike m hw h
      rw [h']
      have := congrArg (List.map Prod.snd) (pauses_alike m hw f f' h h')
      unfold Tag.pauses at this
      rw [List.map_map, List.map_map] at this
      exact this

/-- A leg in which something is done at a word, of a warp whose lanes all run it. -/
theorem not_alone (f : u.Fits) (hw : 2 ≤ u.w) {j : Nat} {x : Tag × Spot} (h : u.sched j = some x) {m : Mark} (hm : m ∈ x.1.marks) (hk : m.k.inits = false) : x.1.alone = false := by
  have hs : u.marksAt j = x.1.marks := by unfold marksAt; rw [h]; rfl
  rcases marks_when f (hs ▸ hm) hk with ⟨rfl, -⟩ | ⟨i, rfl, hi, h16, -⟩
  · cases h; change u.goes.alone = false
    have := u.goes_go
    cases hg : u.goes <;> rw [hg] at this <;> first | rfl | cases this
  · rw [sched_turn hi] at h; cases h
    rw [turn_tag hi h16]; unfold turnTag
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    (repeat' split) <;> rfl
end Who

theorem filter_split {α β : Type} {p : α → Bool} {f g : α → β} {l l' : List α} (h : (l.filter p).map f = (l'.filter p).map g) {l1 l2 : List α} {m : α} (hl : l = l1 ++ m :: l2) (hm : p m = true) :
    ∃ l1' m' l2', l' = l1' ++ m' :: l2' ∧ p m' = true ∧ f m = g m' ∧ (l1.filter p).map f = (l1'.filter p).map g := by
  rw [hl, List.filter_append, List.filter_cons_of_pos hm, List.map_append, List.map_cons] at h
  obtain ⟨a, b, h1, h2, h3⟩ := List.map_eq_append_iff.1 h.symm
  obtain ⟨m', c, rfl, h4, -⟩ := List.map_eq_cons_iff.1 h3
  obtain ⟨d, e, rfl, h5, h6⟩ := List.filter_eq_append_iff.1 h1
  obtain ⟨d', e', rfl, h7, h8, -⟩ := List.filter_eq_cons_iff.1 h6
  refine ⟨d ++ d', m', e', by simp, h8, h4.symm, ?_⟩
  rw [List.filter_append, List.filter_eq_nil_iff.2 h7, List.append_nil, h5, h2]

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X) {u v : Threads S}

theorem skip_same (m : Mate u v) : (W.who v).skip = (W.who u).skip := by unfold Who.skip; rw [(W.who_mate m).late]

/-- **Where a lane waits its mates wait too**, for as many phases, and between the same meetings. -/
theorem twin (m : Mate u v) (hw : 2 ≤ (W.who u).w) {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) {k : Mark} (hk : k ∈ x.1.marks) (hh : k.k.hops = true) :
    ∃ y k', W.tag v j = some y ∧ k' ∈ y.1.marks ∧ k'.a = k.a ∧ k'.k = k.k ∧ y.1.met k'.o = x.1.met k.o ∧ W.hops v k.a (W.base v j + k'.o + 1) = W.hops u k.a (W.base u j + k.o + 1) := by
  have M := W.who_mate m
  obtain ⟨y, hy⟩ := Who.sched_alike M hw h
  have hy' : W.tag v j = some y := by rw [Guide.tag, W.skip_same m]; exact hy
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem hk
  obtain ⟨l1', k', l2', hl', h1, h2, h3⟩ := filter_split (Who.pauses_alike M hw (W.fits u) (W.fits v) h hy) hl hh
  simp only [Prod.mk.injEq] at h2
  have hin : k' ∈ y.1.marks := by rw [hl']; simp
  refine ⟨y, k', hy', hin, h2.2.1.symm, h2.2.2.symm, h2.1.symm, ?_⟩
  have s := Tag.marks_sorted (W.tag_ok u h)
  have s' := Tag.marks_sorted (W.tag_ok v hy')
  rw [hl] at s; rw [hl'] at s'
  have e1 := congrArg Cnt.h (W.cnt_leg u k.a h (o := k.o + 1) (Tag.mark_in (W.tag_ok u h) hk).1)
  have e2 := congrArg Cnt.h (W.cnt_leg v k.a hy' (o := k'.o + 1) (Tag.mark_in (W.tag_ok v hy') hin).1)
  rw [hl, (upto_at s).2, Cnt.run_h] at e1
  rw [hl', (upto_at s').2, Cnt.run_h] at e2
  change W.hops v k.a (W.base v j + (k'.o + 1)) = W.hops u k.a (W.base u j + (k.o + 1))
  refine e2.trans (Eq.trans ?_ e1.symm)
  rw [W.skip_same m, ← Who.stands_alike M hw (W.fits u) (W.fits v)]
  congr 1
  have h3 := congrArg (List.map Prod.snd) h3
  rw [List.map_map, List.map_map] at h3
  rw [List.filter_append, List.filter_append, List.map_append, List.map_append, show [k'].filter (fun x => x.k.hops) = [k'] by simp [h1], show [k].filter (fun x => x.k.hops) = [k] by simp [hh]]
  exact congr (congrArg _ h3.symm) (by simp [Mark.act, h2.2.1, h2.2.2])

/-- **Between a wait of a lane and a later arrival of it the warp meets**, but for warp 12's wait at its own word. -/
theorem apart_met (hw : 2 ≤ (W.who u).w) {j j' : Nat} {x x' : Tag × Spot} (h : W.tag u j = some x) (h' : W.tag u j' = some x') {m m' : Mark} (hm : m ∈ x.1.marks) (hm' : m' ∈ x'.1.marks)
    (hk : m.k.hops = true) (hb : m'.k.brings = true) (hi : W.base u j + m.o < W.base u j' + m'.o) (he : m.a = 227600 → m'.a = 227600) :
    (W.who u).past (j + (W.who u).skip) + x.1.met m.o < (W.who u).past (j' + (W.who u).skip) + x'.1.met m'.o := by
  have h1 := Tag.parts_ok (W.tag_ok u h') (Who.not_alone (W.fits u) hw h' hm' (by cases e : m'.k <;> rw [e] at hb <;> first | rfl | cases hb)) hm' hb
  rcases Nat.lt_trichotomy j j' with hj | rfl | hj
  · have h2 := (W.who u).past_mono (show j + (W.who u).skip + 1 ≤ j' + (W.who u).skip by omega)
    have h3 : (W.who u).past (j + (W.who u).skip + 1) = (W.who u).past (j + (W.who u).skip) + x.1.sites.length := by
      change _ + _ = _; rw [show (W.who u).sched (j + (W.who u).skip) = some x from h]; rfl
    have h4 : x.1.met m.o ≤ x.1.sites.length := by
      rw [← (x.1.stops_eq (W.tag_ok u h)).1, List.length_map]; exact List.length_filter_le ..
    omega
  · cases h.symm.trans h'
    have := h1.2 m hm hk (by omega) he; omega
  · exfalso
    have := W.base_lt u h' hj
    have := (Tag.mark_in (W.tag_ok u h') hm').1; omega
end Ways
end Lachesis.MegaMhc

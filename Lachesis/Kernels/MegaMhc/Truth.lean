import Kernels.MegaMhc.Tolls
import Kernels.MegaMhc.Static
import Kernels.MegaMhc.Acts

/-! # What the threads hear is so

By induction on how often a warp has met: lanes that have kept to their routes so far come to one line, so their meeting goes well and tells them what their routes say. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

variable {S : Launches} {X : Run S}

/-- The word of a warp's `n`-th meeting. -/
abbrev meetOf (u : Threads S) (n : Nat) : Loc := (some u.1.val, .meet u.2.1.val (u.2.2.val / 32) full n)

/-- Two lanes of a warp. -/
structure Mate (u v : Threads S) : Prop where
  launch : v.1 = u.1
  cta : v.2.1.val = u.2.1.val
  warp : v.2.2.val / 32 = u.2.2.val / 32

def Tag.goes : Tag → Bool
  | go .. => true
  | _ => false

set_option maxRecDepth 100000 in
private theorem at_466 : (Tag.all.all fun t => t.log.items.all fun it => !Nat.beq it.pc 466 || t.goes && Nat.beq (t.met it.o) 1) = true := by decide +kernel
theorem Tag.base_item {t : Tag} (h : t.ok = true) {it : Item} (hi : it ∈ t.log.items) (hp : it.pc = 466) : t.goes = true ∧ t.met it.o = 1 := by
  have := List.all_eq_true.1 (List.all_eq_true.1 at_466 t (mem_all t h)) it hi
  rwa [hp, Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq] at this

theorem Who.goes_at {u : Who} {j : Nat} {x : Tag × Spot} (hx : u.sched j = some x) (hg : x.1.goes = true) : j = 6 := by
  unfold sched at hx
  split at hx
  · cases hx
    interval_cases j <;> first | rfl | cases hg
  split at hx
  · cases hx
    exfalso; revert hg
    unfold turn
    (repeat' split) <;> first | exact Bool.false_ne_true | (dsimp only; (repeat' split) <;> exact Bool.false_ne_true)
  · exfalso
    have : ∀ {n y}, u.gate n = some y → y.1.goes ≠ true := by
      intro n y hy
      cases n with
      | zero => cases hy; dsimp only; split <;> exact Bool.false_ne_true
      | succ n =>
        simp only [gate, round] at hy
        (repeat' split at hy) <;> cases hy <;> first | exact Bool.false_ne_true | (dsimp only; split <;> exact Bool.false_ne_true)
    unfold tail at hx
    split at hx
    · (repeat' split at hx) <;> cases hx <;> first | cases hg | (dsimp only at hg; split at hg <;> cases hg)
    split at hx
    · split at hx
      · cases hx; cases hg
      · exact this hx hg
    · exact this hx hg

private theorem line_466 : (lines 466).2 = .ld .weak (.sp .shared) 4 [369] (.disp 368 64 0) := by decide +kernel

namespace Guide
variable (W : Guide X) (u : Threads S)

theorem who_mate {u v : Threads S} (m : Mate u v) : (W.who u).Mate (W.who v) := by
  obtain ⟨κ, t⟩ := u
  obtain ⟨κ', t'⟩ := v
  obtain ⟨h1, h2, h3⟩ := m
  dsimp only at h1
  subst h1
  refine ⟨(W.isLate ⟨κ', t'⟩).trans (W.isLate ⟨κ', t⟩).symm, (W.isB _).trans (h2.trans (W.isB _).symm), (W.isW _).trans (h3.trans (W.isW _).symm), W.tks _ _ _ (Fin.ext h2) h3, ?_⟩
  funext v; exact (W.isPrm ⟨κ', t'⟩ v).trans (W.isPrm ⟨κ', t⟩ v).symm

/-- A step that meets is at a meeting of its leg. -/
theorem meets_in {i : Nat} (hi : i < (X.all u).length) (hp : W.Paid u i) {l : Loc} {o : Offer} {ins : Offers} (h : Warp.MeetR (X.all u)[i] l o ins) :
    ∃ j x, W.tag u j = some x ∧ ∃ it ∈ x.1.stops, i = W.base u j + it.o ∧ it.Is (S.prog.env u) (W.val u j) (lines it.pc) (W.st u i) ∧ l = meetOf u (W.st u i).meets ∧ o.site = it.pc ∧
      x.1.sites[x.1.met it.o]? = some it.pc ∧ (W.st u i).meets = (W.who u).past (j + (W.who u).skip) + x.1.met it.o := by
  have hn := W.next u hi
  obtain ⟨g, l0, l1, hl, hm, one⟩ := (meet_at hn).resolve_left fun h' => h' _ _ _ h
  obtain ⟨rfl, ho⟩ := one _ _ _ h
  obtain ⟨j, x, o', hx, ho', rfl⟩ := W.find u hi hp
  have K := W.leg u hx (m := o') (by omega) hp
  have hc := (W.coded u _ _ hl).1
  by_cases hq : ∃ it ∈ x.1.log.items, it.o = o'
  · obtain ⟨it, h1, rfl⟩ := hq
    have hI := K.item it h1 (Nat.le_refl _) hi
    rw [hI.pc] at hc
    have hs : it ∈ x.1.stops := List.mem_filter.2 ⟨h1, by rw [Item.stop, ← hc]; exact hm⟩
    have hct := W.count u hx (o := it.o) ho'.le hi.le hp
    have hM := (Item.meets_ok (X.setup u.1) ((x.1.stops_eq (W.tag_ok u hx)).2.2 it hs) hI (W.coded u) hn ((W.val_low u hx rfl).trans (W.isW u)) (fun _ => by rw [W.val_low u hx rfl]; exact W.based u)).2
    refine ⟨j, x, hx, it, hs, rfl, hI, ?_, ho.trans hI.pc, (x.1.site_at (W.tag_ok u hx) hs).1, hct⟩
    obtain ⟨x', ins', hM⟩ := hM
    exact (one _ _ _ hM).1.symm
  · have := K.quiet o' (Nat.zero_le _) ho' (Nat.le_refl _) hi fun it h1 h2 => hq ⟨it, h1, h2⟩
    rw [List.getElem?_eq_getElem hi] at this
    rw [Option.some.inj this] at h
    obtain ⟨k, j, h⟩ := h; simp at h

theorem mate_of {u v : Threads S} {i n : Nat} (hi : i < (X.all v).length) {o : Offer} {ins : Offers} (h : Warp.MeetR (X.all v)[i] (meetOf u n) o ins) : Mate u v ∧ (W.st v i).meets = n := by
  obtain ⟨μ, -, h⟩ := (Warp.next_meets (W.next v hi)).2 _ _ _ h
  have h := h.trans (env_meet (k := ⟨S, v.1⟩) (t := v.2) μ _)
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h3, h4, -, h5⟩ := Loc.meet.inj h2
  exact ⟨⟨(Fin.ext (Option.some.inj h1)).symm, h3.symm, h4.symm⟩, h5.symm⟩

/-- **Lanes that meet as often as each other are at one line.** -/
theorem one_line {u v : Threads S} (m : Mate u v) {i i' : Nat} (hi : i < (X.all u).length) (hi' : i' < (X.all v).length) (hp : W.Paid u i) (hp' : W.Paid v i') {l l' : Loc} {o o' : Offer} {ins ins' : Offers}
    (h : Warp.MeetR (X.all u)[i] l o ins) (h' : Warp.MeetR (X.all v)[i'] l' o' ins') (he : (W.st u i).meets = (W.st v i').meets) : o.site = o'.site ∧ l = l' := by
  obtain ⟨j, x, hx, it, h1, h2, h3, rfl, h5, h6, h7⟩ := W.meets_in u hi hp h
  obtain ⟨j', x', hx', it', h1', h2', h3', rfl, h5', h6', h7'⟩ := W.meets_in v hi' hp' h'
  refine ⟨?_, by rw [he]; exact Prod.ext (congrArg (fun κ => some κ.val) m.launch.symm) (by dsimp only [meetOf]; rw [m.cta, m.warp])⟩
  rw [h5, h5']
  exact Who.one_site (W.who_mate m) hx hx' h6 h6' (h7.symm.trans (he.trans h7'))

/-- Its lanes that meet as often as it at a step have kept to their routes so far, as far as the execution has them. -/
def Mates (i : Nat) : Prop := ∀ v, Mate u v → ∀ i' < (X.all v).length, X.Here v i' → (W.st v i').meets = (W.st u i).meets → W.Paid v i'

variable {W u}

theorem own_ev {i k j : Nat} {z : Ev Loc} (hh : X.Here u (i + 1)) (h : ownAt X.all u i k j = some z) : ∃ e, X.H.ev e = .own u (u, i) k z := hh i (Nat.lt_succ_self i) k j z h

theorem own_rec {i k j : Nat} (hi : i < (X.all u).length) : ownAt X.all u i k j = ((X.all u)[i].own[k]?).bind (·[j]?) := by
  unfold ownAt; rw [List.getElem?_eq_getElem hi]; rfl

/-- **A meeting goes well** if the lanes' operands agree where they must. -/
theorem goes_well {i : Nat} (hi : i < (X.all u).length) (hh : X.Here u (i + 1)) (hp : W.Paid u i) (hm : W.Mates u i) {x : Nat} {ord agree : Bool} {good : Offers → List (List (Ev Loc)) → Prop}
    (M : Meets ⟨S, u.1⟩ u.2 (W.st u i) (W.st u (i + 1)) x ord agree good (X.all u)[i])
    (hx : agree = true → ∀ v, Mate u v → ∀ i', (hi' : i' < (X.all v).length) → W.Paid v i' → (W.st v i').meets = (W.st u i).meets → ∀ l o ins, Warp.MeetR (X.all v)[i'] l o ins → o.arg = x) :
    ∃ ins a b rest, (X.all u)[i] = ⟨met ⟨S, u.1⟩ u.2 (W.st u i) x ord ins a b ++ rest, []⟩ ∧ good ins rest := by
  obtain ⟨-, ins, ⟨-, a, b, rest, h1, h2⟩ | ⟨hno, h1⟩⟩ := M
  · exact ⟨ins, a, b, rest, h1, h2⟩
  · exfalso
    have hf : ownAt X.all u i 1 0 = some (.fail : Ev Loc) := by rw [own_rec (X := X) hi, h1]; rfl
    have h0 : ownAt X.all u i 0 0 = some (.meet (meetOf u (W.st u i).meets) { site := (W.st u i).pc, arg := x } ins : Ev Loc) := by rw [own_rec (X := X) hi, h1]; rfl
    rcases X.whole with hw | hw
    · have all : ∀ (q : Fin 32) o, ins q = some o → o.site = (W.st u i).pc ∧ (agree = true → o.arg = x) := by
        intro q o ho
        obtain ⟨v, i', k', j', y, h2, -⟩ := (X.met u i 0 0 _ _ ins h0 q o).1 ho
        have hi' : i' < (X.all v).length := by
          by_contra h; rw [ownAt, List.getElem?_eq_none (by omega)] at h2; cases h2
        rw [own_rec hi'] at h2
        obtain ⟨m, he⟩ := W.mate_of hi' ⟨k', j', h2⟩
        have hp' := hm v m i' hi' (fun i'' _ k j z hz => hw v i'' hz) he
        have := W.one_line m hi hi' hp hp' ⟨0, 0, by rw [← own_rec (X := X) hi]; exact h0⟩ ⟨k', j', h2⟩ he.symm
        exact ⟨this.1.symm, fun ha => hx ha v m i' hi' hp' he _ _ _ ⟨k', j', h2⟩⟩
      refine hno ⟨List.all_eq_true.2 fun q _ => ?_, fun ha => List.all_eq_true.2 fun q _ => ?_⟩
      · cases h : ins q with
        | none => rfl
        | some o => simpa using (all q o h).1
      · cases h : ins q with
        | none => rfl
        | some o => simpa using (all q o h).2 ha
    · obtain ⟨e, he⟩ := own_ev hh hf
      exact hw he

/-- What a meeting's record has in the execution: the wait has returned. -/
theorem waited {i : Nat} (hi : i < (X.all u).length) (hh : X.Here u (i + 1)) {x : Nat} {ord : Bool} {ins : Offers} {a b : Val} {rest : List (List (Ev Loc))}
    (h : (X.all u)[i] = ⟨met ⟨S, u.1⟩ u.2 (W.st u i) x ord ins a b ++ rest, []⟩) (q : Fin 32) :
    ∃ o', ins q = some o' ∧ ∃ v, Mate u v ∧ v.2.2.val % 32 = q.val ∧ ∃ i', ∃ hi' : i' < (X.all v).length, X.Here v i' ∧ (W.st v i').meets = (W.st u i).meets ∧ ∃ y, Warp.MeetR (X.all v)[i'] (meetOf u (W.st u i).meets) o' y := by
  have h0 : ownAt X.all u i 0 0 = some (.meet (meetOf u (W.st u i).meets) { site := (W.st u i).pc, arg := x } ins : Ev Loc) := by rw [own_rec (X := X) hi, h]; rfl
  have h1 : ownAt X.all u i 1 0 = some (.acc ⟨[meetOf u (W.st u i).meets], .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached 32)) b⟩ : Ev Loc) := by rw [own_rec (X := X) hi, h]; rfl
  obtain ⟨e, he⟩ := own_ev hh h1
  obtain ⟨o', h2, t, h3, h4, h5, i', k, j, y, h6, e', z, h7⟩ := X.all_offered h0 he q
  have hi' : i' < (X.all ⟨u.1, t⟩).length := by
    by_contra h; rw [ownAt, List.getElem?_eq_none (by omega)] at h6; cases h6
  rw [own_rec hi'] at h6
  exact ⟨o', h2, ⟨u.1, t⟩, ⟨rfl, h3, h4⟩, h5, i', hi', Run.here h7, (W.mate_of hi' ⟨k, j, h6⟩).2, y, k, j, h6⟩

/-- A number that a step has written, by its register. -/
theorem val_told {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) {o k d n : Nat} (hk : k < 8) (hd : (lines (W.st u (W.base u j + o)).pc).2.dsts[k]? = some d) (hr : (W.st u (W.base u j + (o + 1))).regs d = some n) : W.val u j (1000 + 8 * o + k) = n := by
  change nums lines (W.st u) (W.base u j) _ _ = _
  unfold nums
  rw [ite_eq_right (by omega), show (1000 + 8 * o + k - 1000) / 8 = o by omega, show (1000 + 8 * o + k - 1000) % 8 = k by omega, hd, Option.bind_some, Nat.add_assoc, hr]; rfl

/-- **What a thread hears at a step is what its route says**, where its mates have kept to theirs so far, and the block's first column is what it finds at line 466. -/
theorem hears {j : Nat} {x : Tag × Spot} (h : W.tag u j = some x) {it : Item} (hit : it ∈ x.1.log.items) (hi : W.base u j + it.o < (X.all u).length) (hh : X.Here u (W.base u j + it.o + 1)) (hp : W.Paid u (W.base u j + it.o))
    (hm : (W.st u (W.base u j + it.o + 1)).meets = (W.st u (W.base u j + it.o)).meets + 1 → W.Mates u (W.base u j + it.o))
    (hT : 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n))
    (hB : it.pc = 466 → (W.st u (W.base u j + (it.o + 1))).regs 369 = some (W.who u).base) {w : Owe} (hw : it.tells x.1.el w = true) : w.holds (W.val u j) := by
  have K := W.leg u h (m := it.o) (by omega) hp
  have hI := K.item it hit (Nat.le_refl _) hi
  have hn := W.next u hi
  have hS := X.setup u.1
  unfold Item.tells at hw
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at hw
  obtain ⟨ho, hw⟩ := hw
  have A := hI.at_ (W.coded u) hn ho
  have told := fun k d n => W.val_told (u := u) h (o := it.o) (k := k) (d := d) (n := n)
  rw [hI.pc] at told
  generalize hl : (lines it.pc).2 = l at A hw told
  generalize ha : it.args = as at A hw
  split at hw
  · -- a word of the parameters
    rename_i n ds _ a _ v
    obtain ⟨k, hk, hw⟩ := List.any_eq_true.1 hw
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hw
    have hk := List.mem_range.1 hk
    obtain ⟨f, p, hr, hd⟩ := A.ld_param hS h7 h8 h5 h6
    have hev : ownAt X.all u (W.base u j + it.o) 0 k = some (.acc ⟨plw ⟨S, u.1⟩ (a + k * n) n, .read .weak .ret (f k)⟩ : Ev Loc) := by
      rw [own_rec (X := X) hi, hr]; simp [hk]; exact fun _ _ => rfl
    obtain ⟨e, he⟩ := own_ev hh hev
    obtain ⟨y, h11, h12⟩ := X.load_param (κ := u.1) (e := e) (by simp [Exec.Reads, Exec.acc?, he, Op.reads]) h9 (by
      rw [fp_own he]
      simp only [Ev.fp, plw, List.map_map]
      exact List.map_congr_left fun q _ => Launches.byte_own (by intro _ _ h; cases h))
    have : f k = .num y := by rw [← h11]; simp [Exec.rv, he, Op.rv?, Exec.acc?]
    change W.val u j _ = W.val u j _
    rw [told k _ _ h10 (List.getElem?_eq_getElem hk) (hd k _ (List.getElem?_eq_getElem hk)), W.val_low u h (by simp [sure, Nat.blt_eq, Nat.ble_eq]; omega), this]
    have hv : (W.who u).low x.2 v = (W.who u).prm v := by
      obtain ⟨m, rfl⟩ : ∃ m, v = m + 19 := ⟨v - 19, by omega⟩
      rfl
    rw [hv, W.isPrm, h3, h4, ← h12]
    simp only [Val.loaded]; rw [Nat.pow_mul]
  · -- whether it is elected
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', ← Bool.not_eq_true] at hw
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := hw
    obtain ⟨b, h4, h5⟩ := Option.any_eq_some h3
    rw [Nat.beq_eq] at h5
    have M := A.elect hS h2 h1
    obtain ⟨_, _, _, _, -, -, -, h6⟩ := goes_well hi hh hp (hm M.1) M nofun
    change W.val u j _ = _
    rw [told 1 _ _ (by decide) rfl h6]
    have := Who.el_ok h h4
    rw [W.isEl] at this
    subst h5; rw [this]
    simp only [Term.eval]
    by_cases hc : (Job.ℓ ⟨S, u.1⟩).leader u.2.1 (u.2.2 / 32) full % 32 = u.2.2 % 32
    · rw [ite_eq_left hc.symm, decide_eq_true hc]; rfl
    · rw [ite_eq_right (Ne.symm hc), decide_eq_false hc]; rfl
  · -- the warp's number, and a ticket
    simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', ← Bool.not_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, rfl⟩, rfl⟩, h3⟩ := hw
    have M := A.shfl hS h2 h1 (j := 0) (shfl_idx (Nat.mod_lt _ (by decide)) (j := 0) (by decide))
    replace hm := hm M.1
    obtain ⟨ins, a, b, rest, hr, hg⟩ := goes_well hi hh hp hm M nofun
    obtain ⟨o', h4, v, m, h5, i', hi', h6, h7, y, h8⟩ := waited hi hh hr 0
    rw [h4] at hg
    refine (told 0 _ _ (by decide) rfl hg.2.1).trans ?_
    obtain ⟨o0, hs0, h0⟩ : ∃ o0 : Offer, o0.site = (W.st u (W.base u j + it.o)).pc ∧ ownAt X.all u (W.base u j + it.o) 0 0 = some (.meet (meetOf u (W.st u (W.base u j + it.o)).meets) o0 ins : Ev Loc) := ⟨_, rfl, by rw [own_rec (X := X) hi, hr]; rfl⟩
    have only : ∀ {t' i' k' j' o y}, ownAt X.all t' i' k' j' = some (.meet (meetOf u (W.st u (W.base u j + it.o)).meets) o y : Ev Loc) → (S.prog.env t').lane = 0 → o' = o := fun h hl => by
      have := (X.met u _ 0 0 _ _ ins h0 0 _).2 ⟨_, _, _, _, _, h, hl⟩
      rw [h4] at this; exact Option.some.inj this
    have hl0 : (S.prog.env v).lane = 0 := Fin.ext (by have := env_lane (k := ⟨S, v.1⟩) (t := v.2); rw [h5] at this; exact this)
    rcases h3 with ⟨⟨rfl, h3⟩, rfl⟩ | ⟨rfl, h3⟩
    · -- lane 0's own number
      have hp' := hm v m i' hi' h6 h7
      obtain ⟨j', x', hx', it', g1, g2, g3, -, g5, -⟩ := W.meets_in v hi' hp' h8
      have hsame := (W.one_line m hi hi' hp hp' ⟨0, 0, by rw [← own_rec (X := X) hi]; exact h0⟩ h8 h7.symm).1
      have g12 : it'.pc = 12 := by rw [← g5, ← hsame, hs0]; exact hI.pc.trans h3
      obtain ⟨g7, g8⟩ := x'.1.warp_item (W.tag_ok v hx') (List.mem_filter.1 g1).1 g12
      have A' := g3.at_ (W.coded v) (W.next v hi') g7
      rw [g12, ← h3, hl, g8] at A'
      obtain ⟨ins', hf⟩ := (A'.shfl (X.setup v.1) h2 rfl (j := 0) (shfl_idx (Nat.mod_lt _ (by decide)) (j := 0) (by decide))).first (X.setup v.1)
      have e := (own_rec (X := X) hi').trans hf
      rw [show Job.own ⟨S, v.1⟩ (.meet v.2.1.val (v.2.2.val / 32) full (W.st v i').meets) = meetOf u (W.st u (W.base u j + it.o)).meets from
        Prod.ext (congrArg (fun κ => some κ.val) m.launch) (by dsimp only [meetOf]; rw [m.cta, m.warp, h7])] at e
      rw [only e hl0]
      change _ = W.val u j 3
      rw [W.val_low u h rfl]
      change AluOp.apply (.shr 32 false) [W.val v j' 0, 5] % 2 ^ 32 = (W.who u).w
      rw [W.val_low v hx' rfl]
      change AluOp.apply (.shr 32 false) [(W.who v).tid, 5] % 2 ^ 32 = _
      simp only [AluOp.apply, Bool.false_eq_true, ite_false, Nat.shiftRight_eq_div_pow]
      rw [show Nat.min (5 % 2 ^ 32) 32 = 5 from by decide]
      have h13 := (W.fits v).w
      have h14 := (W.fits v).l
      have h15 := (W.who_mate m).w
      unfold Who.tid
      omega
    · -- the ticket
      have hs : it ∈ x.1.stops := List.mem_filter.2 ⟨hit, by rw [Item.stop, hl]; rfl⟩
      have h9 := (x.1.site_at (W.tag_ok u h) hs).1
      rw [h3] at h9
      obtain ⟨h10, h11⟩ := x.1.ticket_site (W.tag_ok u h) h9
      obtain ⟨h4, n, h12, h13⟩ := Who.tick_at h h11
      have hc := W.count u h (o := it.o) (W.stops_lt u h it hs).le hi.le hp
      rw [h10, h13, Nat.add_zero] at hc
      change _ = W.val u j 15
      rw [W.val_low u h rfl]
      change _ = x.2.tk
      rw [h12, hT h4, ← hc]
      unfold Run.told
      have ex : ∃ o : Offer, ∃ t' i' k' j' y, ownAt X.all t' i' k' j' = some (.meet (meetOf u (W.st u (W.base u j + it.o)).meets) o y : Ev Loc) ∧ (S.prog.env t').lane = 0 := by
        obtain ⟨k', j', h8⟩ := h8
        exact ⟨o', v, i', k', j', y, by rw [own_rec hi']; exact h8, hl0⟩
      rw [dite_eq_left ex]
      obtain ⟨t', i', k', j', y, h14, h15⟩ := ex.choose_spec
      rw [only h14 h15]
  · -- the first column
    simp only [Bool.and_eq_true, Nat.beq_eq] at hw
    obtain ⟨⟨⟨rfl, h1⟩, -⟩, -⟩ := hw
    rw [h1, line_466] at hl
    cases hl
    refine (told 0 _ _ (by decide) rfl (hB h1)).trans ?_
    exact (W.val_low u h (v := 4) rfl).symm
  · cases hw

/-- With one more step's hearing its route has nothing owed for one step more. -/
theorem Paid.succ {i : Nat} (hi : i < (X.all u).length) (hh : X.Here u (i + 1)) (hp : W.Paid u i) (hm : (W.st u (i + 1)).meets = (W.st u i).meets + 1 → W.Mates u i)
    (hT : 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n))
    (hB : ∀ j x it, W.tag u j = some x → it ∈ x.1.log.items → i = W.base u j + it.o → it.pc = 466 → (W.st u (i + 1)).regs 369 = some (W.who u).base) : W.Paid u (i + 1) := by
  intro j m hj l hl w hw hwm
  change W.base u j + m ≤ i + 1 at hj
  by_cases hlt : W.base u j + w.1 < i
  · exact hp j (w.1 + 1) (by change W.base u j + _ ≤ _; omega) l hl w hw (Nat.lt_succ_self _)
  obtain rfl : i = W.base u j + w.1 := by omega
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hl
  cases hc : w.2.heard with
  | false => exact Who.static (W.fits u) hx (fun v hv => W.val_low u hx hv) hw hc
  | true =>
    obtain ⟨it, h1, h2, h3⟩ := x.1.heard (W.tag_ok u hx) hw hc
    rw [← h2] at hi hh hp hm hB
    exact hears hx h1 hi hh hp hm hT (hB j x it hx h1 rfl) h3

theorem meets_le {i : Nat} (hi : i < (X.all u).length) : (W.st u i).meets ≤ (W.st u (i + 1)).meets := by rw [(Warp.next_meets (W.next u hi)).1]; omega

/-- That the threads find at line 466 what the allocation has written, those that have kept to their routes. -/
def Finds (W : Guide X) : Prop := ∀ u j x it, W.tag u j = some x → it ∈ x.1.log.items → it.pc = 466 → W.base u j + it.o < (X.all u).length → X.Here u (W.base u j + it.o + 1) → W.Paid u (W.base u j + it.o) → (W.st u (W.base u j + (it.o + 1))).regs 369 = some (W.who u).base

/-- **Every thread keeps to its route**: as far as the barrier at line 462 whatever the threads find at line 466, and beyond it if that is what the allocation has written. -/
theorem keeps (hT : ∀ u, 4 ≤ (W.who u).w → ∀ n, (W.who u).tk n = X.told u.1 u.2.1.val (u.2.2.val / 32) ((W.who u).dawn + 3 * n)) (n : Nat) :
    ∀ u, (Finds W ∨ n ≤ (W.who u).past 6) → ∀ i ≤ (X.all u).length, X.Here u i → (W.st u i).meets ≤ n → W.Paid u i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hB i
    induction i with
    | zero => intro _ _ _ j m hj l _ w _ hw; omega
    | succ i ihi =>
      intro hi hh hn
      have hle := W.meets_le (u := u) (i := i) (by omega)
      have hp := ihi (by omega) (hh.mono (Nat.le_succ i)) (by omega)
      refine Paid.succ (by omega) hh hp (fun h1 v m i' hi' hh' he => ih (W.st u i).meets (by omega) v (hB.imp_right fun h => ?_) i' hi'.le hh' he.le) (hT u) fun j x it hx hit he hpc => ?_
      · have := (W.who_mate m).w
        rw [Who.past_6] at h ⊢; rw [this]; omega
      · subst he
        rcases hB with hB | hB
        · exact hB u j x it hx hit hpc (by omega) hh hp
        · exfalso
          obtain ⟨h1, h2⟩ := x.1.base_item (W.tag_ok u hx) hit hpc
          have := W.count u hx (o := it.o) (by
            obtain ⟨cfg, f, hf⟩ := (W.route_ok u).checked (W.route_some u hx)
            exact ((walk_o hf).2 it hit).2.le) (by omega) hp
          rw [h2, Who.goes_at hx h1] at this
          omega
end Guide
end Lachesis.MegaMhc

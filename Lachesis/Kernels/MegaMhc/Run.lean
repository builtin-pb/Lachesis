import Kernels.MegaMhc.Host
import Proofs.Kit.Safety
import Proofs.Kit.Events

/-!
# A run: what the threads of all launches have issued, and an admitted execution of it

It has the records of every thread of the stream, as far as they go and past any line that fails, and an admitted execution of them that has with each event what comes before it in its thread. An event names only what `Touch` allows its thread; so a launch's own bytes are touched by its own threads alone, and its parameters keep what the host put there. -/

namespace Lachesis.MegaMhc
open Front Exec

abbrev Rec := StepOut Loc
/-- The identities of a stream's events. -/
abbrev sid (S : Launches) : Ids := ids (Threads S) (Nat × Nat) (Nat × Nat) Loc S.host

structure Run (S : Launches) where
  all : Threads S → List Rec
  E : Type
  H : Exec (sid S) E
  hosted : Hosted S
  issues : ∀ t, ∃ z, Issues (S.prog.env t) (S.prog.env t).start (all t) z
  met : S.prog.Met all
  he : S.prog.ExecutesUpTo all H
  ha : H.Admitted
  back : ∀ {e : E} {t : Threads S} {i k' : Nat} {y : Ev Loc}, H.ev e = .own t (t, i) k' y → ∀ {i' k'' j : Nat} {z : Ev Loc}, i' < i ∨ i' = i ∧ k'' < k' → ownAt all t i' k'' j = some z → ∃ e', H.ev e' = .own t (t, i') k'' z
  /-- With one event of a record it has all that the record's units do. -/
  units : ∀ {e : E} {t : Threads S} {n j : Nat} {y : Ev Loc}, H.ev e = .own t (t, n) j y → ∀ {r : Rec} {u j' : Nat} {b0 : Access Loc Nat .unit} {x : Ev Loc}, (all t)[n]? = some r → (r.unit[u]?).bind (·[j']?) = some b0 → ownAt all t n 0 u = some x →
    ∃ (e' i : E) (b : Access Loc E .unit), H.ev e' = .unit i b ∧ H.ev i = .own t (t, n) 0 x ∧ ∃ name' : E → Name (Threads S) Loc, (⟨b.fp, b.op.mapR name'⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t n u)⟩
  /-- It has all that the threads issued, or it is what is done where all wait, and no line of that failed. -/
  whole : (∀ t i {k' j : Nat} {z : Ev Loc}, ownAt all t i k' j = some z → ∃ e, H.ev e = .own t (t, i) k' z) ∨ ∀ {e : E} {t r k'}, H.ev e ≠ .own t r k' .fail
  /-- Every place's initial value is there. -/
  inits : ∀ l : Loc, ∃ e, H.ev e = .init l (S.prog.init l)

theorem inits_of {S : Launches} {all : Threads S → List Rec} {E : Type} {G : Exec (sid S) E} (he : S.prog.Executes all G) (l : Loc) : ∃ e, G.ev e = .init l (S.prog.init l) := by
  obtain ⟨name, -, h1, h2, -⟩ := he
  obtain ⟨e, he⟩ := h1 (.init l) rfl
  have h3 := h2 e
  rw [he] at h3
  refine ⟨e, ?_⟩
  cases h4 : G.ev e with
  | init l' v => rw [h4] at h3; cases h3; rfl
  | own => rw [h4] at h3; cases h3
  | unit => rw [h4] at h3; cases h3

open Classical in
/-- Whatever the threads of an admitted execution have issued is a run. -/
noncomputable def Run.of {S : Launches} (h : Hosted S) {all : Threads S → List Rec} (hi : S.prog.Issued all) {E : Type} {G : Exec (sid S) E} (he : S.prog.Executes all G) (ha : G.Admitted) : Run S :=
  ⟨all, E, G, h, hi.1, hi.2.1, he.upTo, ha, fun _ _ _ _ _ _ hm => he.own_event hm, fun _ _ _ _ _ _ hr hb hx => he.unit_event hr hb hx, .inl fun _ _ _ _ _ hm => he.own_event hm, inits_of he⟩

namespace Run
variable {S : Launches}

theorem setup (X : Run S) (κ : Fin S.launches.length) : Setup ⟨S, κ⟩ := X.hosted.setup κ

/-- The states that a thread goes through. -/
theorem tape (X : Run S) (u : Threads S) : ∃ st, Tape (S.prog.env u) (X.all u) st :=
  let ⟨_, h⟩ := X.issues u; let ⟨st, h0, _, h1⟩ := tape_of h; ⟨st, h0, h1 _ _⟩

variable {X : Run S} {κ : Fin S.launches.length}

/-- What a record of a thread's touches. -/
theorem touches (u : Threads S) {i : Nat} {r : Rec} (hr : (X.all u)[i]? = some r) : Touches (k := ⟨S, u.1⟩) u.2 r := by
  obtain ⟨st, T⟩ := X.tape u
  exact (X.setup u.1).touches u.2 (T.next hr)

/-- **Every access is one of a thread's, and names what `Touch` allows it**, a byte of a buffer by the launch's name for it. -/
theorem whose {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) :
    ∃ u : Threads S, X.H.thOf e = some u ∧ ∀ l, X.H.In e l → ∃ l' reads, (sid S).byte l' = l ∧ (X.H.Writes e → reads = false) ∧ Touch (k := ⟨S, u.1⟩) u.2 reads l' := by
  obtain ⟨name, -, -, hn, -⟩ := X.he
  cases he : X.H.ev e with
  | init l v => exact (hi ⟨l, v, he⟩).elim
  | own u r j x =>
    cases x with
    | acc b =>
      obtain ⟨n, j', -, -, h4⟩ := Prog.own_name hn he
      obtain ⟨rc, hr, h5⟩ := Option.bind_eq_some_iff.1 h4
      obtain ⟨st, h6, h7⟩ := Option.bind_eq_some_iff.1 h5
      refine ⟨u, by simp [thOf, he], fun l hl => ?_⟩
      unfold Exec.In at hl
      rw [fp_own he] at hl
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      refine ⟨l', _, rfl, fun hw => ?_, (X.touches u hr).2 st (List.mem_of_getElem? h6) b (List.mem_of_getElem? h7) l' hl'⟩
      simp only [Exec.Writes, Exec.acc?, he] at hw
      cases b with | mk fp op => cases op <;> simp_all [Op.writes, Op.mapR]
    | _ => simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he] at hm
  | unit i0 b =>
    obtain ⟨u, n, v, j, rc, b0, -, hr, h5, h6, h7⟩ := Prog.unit_name hn he
    obtain ⟨un, h8, h9⟩ := Option.bind_eq_some_iff.1 h5
    have h10 : ∃ r x, X.H.ev i0 = .own u r 0 x := by
      have := hn i0
      rw [h6] at this
      simp only [Prog.evAt, Option.map_eq_some_iff] at this
      obtain ⟨x, -, h⟩ := this
      cases h11 : X.H.ev i0 <;> rw [h11] at h <;> cases h
      exact ⟨_, _, rfl⟩
    obtain ⟨r, x, h10⟩ := h10
    have hfp : b.fp = b0.fp := congrArg Access.fp h7
    have hop : b.op.writes = b0.op.writes := by
      have h := congrArg (fun a : Access Loc _ .unit => a.op.writes) h7
      simpa using h
    refine ⟨u, by simp [thOf, he, h10], fun l hl => ?_⟩
    unfold Exec.In at hl
    rw [fp_unit he] at hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    refine ⟨l', _, rfl, fun hw => ?_, (X.touches u hr).1 un (List.mem_of_getElem? h8) b0 (List.mem_of_getElem? h9) l' (hfp ▸ hl')⟩
    simp only [Exec.Writes, Exec.acc?, he] at hw
    rw [← hop]; simpa using hw

/-- A place that only its launch names is touched by threads of it alone. -/
theorem at_own {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) {l : Front.Loc} (hl : X.H.In e (some κ.val, l)) :
    ∃ (t : Thread ⟨S, κ⟩) (reads : Bool), X.H.thOf e = some ⟨κ, t⟩ ∧ (X.H.Writes e → reads = false) ∧ Touch t reads (some κ.val, l) := by
  obtain ⟨⟨κ', t⟩, h1, h2⟩ := X.whose hi hm
  obtain ⟨l', r, h3, h4, h5⟩ := h2 _ hl
  have key : ∀ {l0 : Front.Loc}, (∀ i b, l0 ≠ .heap i b) → l' = (some κ'.val, l0) → κ' = κ ∧ l' = (some κ.val, l) := by
    rintro l0 h0 rfl
    rw [Launches.byte_own h0] at h3
    have := congrArg Prod.fst h3
    exact ⟨Fin.ext (Option.some.inj this), h3⟩
  have : κ' = κ ∧ l' = (some κ.val, l) := by
    cases h5 with
    | shared => exact key (by rintro _ _ h; cases h) rfl
    | buffer => rw [byte_gl (k := ⟨S, κ'⟩) _ _ (X.setup κ').mem] at h3; cases h3
    | param => exact key (by rintro _ _ h; cases h) rfl
    | word h =>
      refine key ?_ rfl
      rintro i b rfl; exact h
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨t, r, h1, h4, h5⟩

/-- **A block's shared bytes are touched by its own threads alone.** -/
theorem at_sm {e : X.E} (hi : ¬X.H.IsInit e) (hm : X.H.IsMemOp e) {c o : Nat} (hl : X.H.In e (sm ⟨S, κ⟩ c o)) : ∃ t : Thread ⟨S, κ⟩, t.1.val = c ∧ o < smBytes ∧ X.H.thOf e = some ⟨κ, t⟩ := by
  obtain ⟨t, r, h1, -, h2⟩ := X.at_own hi hm hl
  generalize h3 : ((some κ.val, _) : Loc) = l at h2
  cases h2 with
  | shared h => obtain ⟨-, rfl, rfl⟩ := sm_inj.1 (show sm ⟨S, κ⟩ c o = _ from h3); exact ⟨t, rfl, h, h1⟩
  | buffer => cases h3
  | param => cases h3
  | word h => cases h3; exact h.elim

/-- **Nothing writes a parameter.** -/
theorem param_kept {e : X.E} (hw : X.H.Writes e) {a : Nat} (hl : X.H.In e (pl ⟨S, κ⟩ a)) : X.H.IsInit e := by
  by_contra hi
  obtain ⟨t, r, -, h1, h2⟩ := X.at_own hi (.inr hw) hl
  obtain rfl := h1 hw
  generalize h3 : ((some κ.val, _) : Loc) = l at h2
  cases h2 with
  | shared => exact sm_ne_pl (k' := ⟨S, κ⟩) (a := a) h3.symm
  | buffer => cases h3
  | param h => cases h
  | word h => cases h3; exact h.elim

/-- **A load of `w` bytes of the parameters from address `a` gives what the host passed there.** -/
theorem load_param {e : X.E} (hr : X.H.Reads e) {a w : Nat} (hi : Inside a w) (hfp : X.H.fp e = (List.range w).map fun q => pl ⟨S, κ⟩ (a + q)) :
    ∃ y, X.H.rv e = .num y ∧ y % 256 ^ w = given ⟨S, κ⟩ a w := by
  obtain ⟨y, h1, h2⟩ := rv_of_inits X.ha hr hfp ((Job.ℓ ⟨S, κ⟩).arg (a / 2 ^ 18 - 1) / 256 ^ (a % 2 ^ 18))
    (fun w' l hrf => by
      obtain ⟨hw, -, h3, h4⟩ := X.ha.wf.rf_wf _ _ _ hrf
      simp only [Exec.In, hfp] at h4
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 h4
      exact X.param_kept hw h3)
    (fun q l v w' hq hw => by
      rw [List.getElem?_map, Option.map_eq_some_iff] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      obtain ⟨hq1, hq2⟩ := List.getElem?_eq_some_iff.1 hq'
      rw [List.getElem_range] at hq2; subst hq2
      rw [List.length_range] at hq1
      rw [X.he.initial_value hw]
      refine ((X.setup κ).init_pl (hi.one hq1).lt).trans ?_
      obtain ⟨h5, h6⟩ := hi.at hq1
      rw [given, h5, h6]
      simp [Nat.field, Nat.div_div_eq_div_mul, pow_add])
    (fun l hl => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
      rw [X.he.space]; exact Setup.space_pl (k := ⟨S, κ⟩) _)
  refine ⟨y, h1, ?_⟩
  rw [List.length_map, List.length_range] at h2
  rw [h2]; simp [given, Nat.field]

end Run
end Lachesis.MegaMhc

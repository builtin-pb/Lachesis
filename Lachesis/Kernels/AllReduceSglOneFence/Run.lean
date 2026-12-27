import Kernels.AllReduceSglOneFence.Follow
import Kernels.TopkMask.RangeRead
import Kernels.MegaMoeEightGpus.OrderCause
import Proofs.Kit.Safety

/-! # A run's events, by their labels

`Hist` is an admitted execution of what a run has issued: all of it, or the part that is done where the program hangs. Each thread has done a part of its script (`acts`), and an event is one of an action's (`At`): of two of a thread's events the one with the smaller label comes first, and whatever has a smaller label than an event is there too. -/

namespace Lachesis.AllReduceSglOneFence
open Front Flow Exec

structure Hist (S : Launches) extends Host S where
  runs : S.Thread → List Rec
  E : Type
  X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E
  issued : S.prog.Issued runs
  graph : S.prog.ExecutesUpTo runs X
  ok : X.Admitted
  earlier : ∀ {e t i k y}, X.ev e = .own t (t, i) k y → ∀ {m n j z}, m < i ∨ m = i ∧ n < k → ownAt runs t m n j = some z → ∃ a, X.ev a = .own t (t, m) n z

namespace Hist
variable {S : Launches}

def whole (H : Host S) {runs} {E : Type} {X : Exec _ E} (hi : S.prog.Issued runs) (he : S.prog.Executes runs X) (hx : X.Admitted) : Hist S :=
  ⟨H, runs, E, X, hi, he.upTo, hx, fun _ _ _ _ _ _ hm => he.own_event hm⟩

/-- The part that is done where the program hangs. -/
def done (H : Host S) {runs} {E : Type} {G : Exec _ E} {D : E → Prop} {R : Nat × Nat → Prop} {X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}} (hi : S.prog.Runs runs)
    (he : S.prog.Executes runs G) (hang : G.HangAt D R) (hp : G.RestrictsTo D X) (hx : X.Admitted) : Hist S := by
  have bef := hang.before (fun _ _ _ => he.upTo.po_trans)
  refine ⟨H, runs, _, X, hi.issued, he.performs bef hp, hx, ?_⟩
  intro e t i k y hy m n j z hlt hz
  obtain ⟨a, ha⟩ := he.own_event hz
  obtain ⟨_, _, _, _, ro, _⟩ := he
  exact ⟨⟨a, bef a e.val e.property (Prog.po_own ro ha (hp.own_iff.mp hy) hlt)⟩, hp.own_iff.mpr ha⟩

variable (h : Hist S) {t : S.Thread} {e : h.E}

theorem own {q k x} (he : h.X.ev e = .own t q k x) : ∃ i j, q = (t, i) ∧ ownAt h.runs t i k j = some x := by
  obtain ⟨_, _, _, hn, _⟩ := h.graph
  obtain ⟨i, j, rfl, _, hm⟩ := Prog.own_name hn he
  exact ⟨i, j, rfl, hm⟩

theorem po {a b : h.E} {i m k n x y} (ha : h.X.ev a = .own t (t, i) k x) (hb : h.X.ev b = .own t (t, m) n y) (lt : i < m ∨ i = m ∧ k < n) : h.X.po a b := by
  obtain ⟨_, _, _, _, ro, _⟩ := h.graph
  exact Prog.po_own ro ha hb lt

/-! ## Parameters: nothing writes one -/

theorem dec (h : Host S) (κ : Fin S.launches.length) : S.launches[κ].d = sumK ∨ S.launches[κ].d = copyK := by
  exact (h.launch κ).2.imp (·.2.1) (·.2.1)

set_option maxRecDepth 100000 in
theorem texts_check {d : KDecoded} (hd : d = sumK ∨ d = copyK) : Front.checks d = true ∧ d.paired = false ∧ (d.V.vars.map (·.name)).Nodup ∧
    d.body.all (fun p => !Warp.writesParam p.2) = true ∧ (d.params.map (·.name)).Nodup ∧ d.body.all (fun p => match p.2 with | .tryCancel .. => false | _ => true) = true ∧ d.body ≠ [] ∧
    d.body.all (fun p => match p with | (some _, .exit) => false | _ => true) = true := by
  have a : [sumK, copyK].all (fun d => Front.checks d && (d.paired == false) && decide (d.V.vars.map (·.name)).Nodup && d.body.all (fun p => !Warp.writesParam p.2) && decide (d.params.map (·.name)).Nodup &&
      d.body.all (fun p => match p.2 with | .tryCancel .. => false | _ => true) && !d.body.isEmpty && d.body.all (fun p => match p with | (some _, .exit) => false | _ => true)) = true := by decide +kernel
  have a := List.all_eq_true.1 a d (by simpa using hd)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at a
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, i⟩ := a
  exact ⟨a, b, c, d, e, f, g, i⟩

private def Keeps (S : Launches) (r : Rec) : Prop :=
  let sp := fun l => S.prog.space ((ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).byte l)
  (∀ a, Ev.acc a ∈ r.own.flatten → a.op.writes → ∀ l ∈ a.fp, sp l ≠ .param) ∧ ∀ a ∈ r.unit.flatten, a.op.writes → ∀ l ∈ a.fp, sp l ≠ .param

private theorem valid_keeps (H : Host S) (t : S.Thread) {s r z} (hv : Valid (S.prog.env t) s r z) : Keeps S r := by
  obtain ⟨check, unp, names, now, -, -, ne, -⟩ := texts_check (dec H t.1)
  simp only [Front.checks, Bool.and_eq_true] at check
  have ends : ((Launches.own S.launches[t.1]).env t.2).Ends := Env.ends (e := (Launches.own S.launches[t.1]).env t.2) check.1.1.1 (List.length_pos_iff.mpr ne)
  have ren : Pair.Renames (fun l => (some t.1.val, l)) (Launches.late S.launches[t.1] ((Launches.own S.launches[t.1]).env t.2)).pair (S.prog.env t).pair := by
    unfold Launches.late; split <;> exact Launches.pair_own t
  rw [Launches.env_own t] at hv
  obtain ⟨q, hq, rfl⟩ := (Rename.valid ren).mp hv
  have on {l0 : Loc} (hn : S.launches[t.1].d.V.spaceOf l0 ≠ .param) : S.prog.space ((ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host).byte (some t.1.val, l0)) ≠ .param :=
    fun hp => hn ((Launches.space_byte t.1 l0).symm.trans hp)
  suffices (∀ a, Ev.acc a ∈ q.own.flatten → a.op.writes → ∀ l ∈ a.fp, S.launches[t.1].d.V.spaceOf l ≠ .param) ∧ ∀ a ∈ q.unit.flatten, a.op.writes → ∀ l ∈ a.fp, S.launches[t.1].d.V.spaceOf l ≠ .param by
    refine ⟨fun a hm hw l hl => ?_, fun a hm hw l hl => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Launches.mem_acc hm
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
      exact on (this.1 b hb hw l0 hl0)
    · simp only [StepOut.map, List.mem_flatten, List.mem_map] at hm
      obtain ⟨_, ⟨us, hu, rfl⟩, hm⟩ := hm
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
      exact on (this.2 b (List.mem_flatten.2 ⟨_, hu, hb⟩) hw l0 hl0)
  rcases Launches.late_step ends hq with ⟨z', hv⟩ | ⟨hu, ha⟩
  · rcases Valid.lone (env := (S.launches[t.1].ℓ.prog S.launches[t.1].d).env t.2) hv with hv | ⟨_, _, _, _, _, _, _, -, hs⟩
    · have w := Warp.step_writes unp names now hv
      constructor
      · intro a hm hw
        obtain ⟨st, hs, hb⟩ := List.mem_flatten.mp hm
        exact w.1 st hs a hb hw
      · intro a hm hw
        obtain ⟨st, hs, hb⟩ := List.mem_flatten.mp hm
        exact w.2 st hs a hb hw
    · refine ⟨fun a hm _ l hl => ?_, by rw [(multimem_rows hs).1]; simp⟩
      obtain ⟨f, hf, _, he⟩ := (multimem_rows hs).2 a hm
      obtain ⟨_, _, hl⟩ := mapM_mem he _ hl
      obtain ⟨_, _, -, hh⟩ := Launches.own_multi (t := t.2) hf
      rw [(hh _ _ _ hl).1]; simp [Vars.spaceOf]
  · exact ⟨fun a hm => (ha a hm).elim, by rw [hu]; simp⟩

private theorem keeps {i : Nat} {r} (hr : (h.runs t)[i]? = some r) : Keeps S r := by
  obtain ⟨_, hz⟩ := h.issued.1 t
  obtain ⟨_, _, v⟩ := TopkMask.issued_at hz hr
  rcases v with v | v
  · exact valid_keeps h.toHost t v
  · cases v with
    | error => simp [Keeps, StepOut.fail]
    | unset _ _ _ hv _ => simpa [Keeps, StepOut.fail] using valid_keeps h.toHost t hv

/-- Nothing writes a parameter. -/
theorem param_only {l} (hp : h.X.space l = .param) (hw : h.X.Writes e) (hin : h.X.In e l) : h.X.IsInit e := by
  rw [h.graph.space] at hp
  cases he : h.X.ev e with
  | init => exact ⟨_, _, he⟩
  | unit i b =>
    obtain ⟨_, _, _, hn, _⟩ := h.graph
    obtain ⟨t, n, u, j, r, b0, -, hr, hb, -, eq⟩ := Prog.unit_name hn he
    obtain ⟨us, hu, hb⟩ := Option.bind_eq_some_iff.1 hb
    obtain ⟨e1, e2⟩ := Access.mk.inj eq
    have w := congrArg Op.writes e2
    simp only [Writes, acc?, he, Option.any_some] at hw
    rw [Warp.writes_mapR, Warp.writes_mapR, hw] at w
    rw [In, fp_unit he] at hin
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hin
    exact ((h.keeps hr).2 b0 (List.mem_flatten.2 ⟨us, List.mem_of_getElem? hu, List.mem_of_getElem? hb⟩) w.symm y (e1 ▸ hy) hp).elim
  | own t q k x =>
    obtain ⟨i, j, rfl, hm⟩ := h.own he
    simp only [ownAt, Option.bind_eq_some_iff] at hm
    obtain ⟨r, hr, st, hs, hj⟩ := hm
    cases x with
    | acc b =>
      simp only [Writes, acc?, he, Option.any_some, Warp.writes_mapR] at hw
      rw [In, fp_own he] at hin
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hin
      exact ((h.keeps hr).1 b (List.mem_flatten.mpr ⟨st, List.mem_of_getElem? hs, List.mem_of_getElem? hj⟩) hw y hy hp).elim
    | _ => simp [Writes, acc?, he] at hw


theorem param_space {κ : Fin S.launches.length} {j : Nat} {p : Var} (hp : S.launches[κ].d.params[j]? = some p) (i : Nat) : h.X.space (some κ.val, .byte p.name none i) = .param := by
  have e := Launches.space_byte κ (.byte p.name none i)
  rw [Launches.byte_word κ (l := .byte p.name none i) (by intro _ _; simp)] at e
  rw [h.graph.space]
  change S.prog.flat.space (some κ.val, .byte p.name none i) = .param
  rw [e]
  exact Warp.param_space (List.mem_of_getElem? hp) i

include h in
theorem param_init {κ : Fin S.launches.length} {j : Nat} {p : Var} (hp : S.launches[κ].d.params[j]? = some p) (b : Nat) :
    S.prog.init (some κ.val, .byte p.name none b) = .num (S.launches[κ].ℓ.arg j / 256 ^ b % 256) := by
  simp only [Launches.prog, Option.bind_some, List.getElem?_eq_getElem κ.isLt, Option.elim_some]
  exact (KLaunch.init_arg (h.admits κ) (texts_check (dec h.toHost κ)).2.2.2.2.1 hp b)

/-- A load of a parameter gives the host's number. -/
theorem param_load {k' j w off : Nat} {q : S.Thread × Nat} {p : Var} {v : Val} (hp : S.launches[t.1].d.params[j]? = some p)
    (he : h.X.ev e = .own t q k' (.acc ⟨par t.1 p.name w off, .read .weak .ret v⟩)) : v = .num ((S.launches[t.1].ℓ.arg j).field off w) := by
  have sp := h.param_space hp
  have hf : h.X.fp e = (List.range w).map fun i => (some t.1.val, .byte p.name none (off + i)) := by
    rw [fp_own he]; simp only [Ev.fp, par, List.map_map]; exact List.map_congr_left fun _ _ => rfl
  have hr : h.X.Reads e := by simp [Exec.Reads, acc?, he, Op.reads]
  have bits8 : ∀ l ∈ (List.range w).map fun i => ((some t.1.val, .byte p.name none (off + i)) : Option Nat × Loc), (h.X.space l).bits = 8 := by
    intro l hl; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl; rw [sp]; rfl
  have lim : (S.launches[t.1].ℓ.arg j).field off w < 256 ^ w := Nat.mod_lt _ (by positivity)
  obtain ⟨x, hx, eq⟩ := rv_of_inits h.ok hr hf ((S.launches[t.1].ℓ.arg j).field off w) (fun w' l hrf => by
    obtain ⟨hw, _, hin, hl⟩ := h.ok.wf.rf_wf _ _ _ hrf
    rw [In, hf] at hl
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
    exact h.param_only (sp _) hw hin) (fun i l u w' hi hw => by
      obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.mp hi
      have hm' : i < w := by simpa using hm
      rw [h.graph.initial_value hw, List.getElem_map, List.getElem_range, h.param_init hp, Nat.field]
      congr 1
      obtain ⟨c, rfl⟩ : ∃ c, w = i + (c + 1) := ⟨w - i - 1, by omega⟩
      rw [pow_add 256 off i, ← Nat.div_div_eq_div_mul, pow_add 256 i, Nat.mod_mul_right_div_self, pow_succ', Nat.mod_mul_right_mod]) bits8
  have lt := h.ok.rv_num_lt hr hx
  rw [hf, width_sum bits8, pow_mul, show (2 : Nat) ^ 8 = 256 by decide, List.length_map, List.length_range] at lt
  rw [List.length_map, List.length_range, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt lim] at eq
  rw [eq] at hx
  simpa [rv, acc?, he, Op.rv?] using hx

/-! ## What a thread has done -/

/-- A record up to which there are events is no refused load. -/
theorem honest {i j k : Nat} {x} {r : Rec} (he : h.X.ev e = .own t (t, i) k x) (hj : j ≤ i) (hr : (h.runs t)[j]? = some r) : ¬Refused t r := by
  rintro ⟨m, p, w, off, v, hp, -, rfl, ne⟩
  have at0 : ownAt h.runs t j 0 0 = some (.acc ⟨par t.1 p.name w off, .read .weak .ret v⟩) := by rw [ownAt, hr]; rfl
  rcases Nat.lt_or_eq_of_le hj with lt | rfl
  · obtain ⟨a, ha⟩ := h.earlier he (.inl lt) at0
    exact ne (h.param_load hp ha)
  · obtain ⟨i', j', eq, hm⟩ := h.own he
    cases eq
    rw [ownAt, hr] at hm
    rcases k with _ | k <;> rcases j' with _ | j' <;> simp [arg, one] at hm
    subst hm
    exact ne (h.param_load hp he)

noncomputable def final (t : S.Thread) : TState Reg := (h.issued.1 t).choose
theorem final_spec (t : S.Thread) : Issues (S.prog.env t) (S.prog.env t).start (h.runs t) (h.final t) := (h.issued.1 t).choose_spec

noncomputable def prefix_ (t : S.Thread) : Script.Done (S.prog.env t) Fair (Refused t) Fails (h.script t) (h.runs t) (h.final t) :=
  (Script.trace (h.follows t) (h.script_inc t) (h.final_spec t)).2.some

/-- What a thread is told at each label; the actions it has done; and where in its run each is. -/
noncomputable def o (t : S.Thread) : Nat → Answer := (h.prefix_ t).o
noncomputable def acts (t : S.Thread) : List (Nat × Rec) := (h.prefix_ t).acts
noncomputable def pos (t : S.Thread) : Nat → Nat := (h.prefix_ t).pos

/-- Event `e` is `x`, in stage `k` of thread `t`'s action with label `a`. -/
structure At (e : h.E) (t : S.Thread) (a k : Nat) (x : Ev (Option Nat × Loc)) : Prop where
  ev : h.X.ev e = .own t (t, h.pos t a) k x
  act : ∃ r, (a, r) ∈ h.acts t ∧ ∃ st, r.own[k]? = some st ∧ x ∈ st

variable {h} {a b k n : Nat} {x y : Ev (Option Nat × Loc)} {e' : h.E}

theorem script_of {r : Rec} (m : (a, r) ∈ h.acts t) : (a, r) ∈ h.script t (h.o t) := (h.prefix_ t).whole.subset m

/-- A label has one record. -/
theorem unique {r r' : Rec} (m : (a, r) ∈ h.script t (h.o t)) (m' : (a, r') ∈ h.script t (h.o t)) : r = r' := by
  by_contra ne
  obtain ⟨i, hi, e1⟩ := List.getElem_of_mem m; obtain ⟨j, hj, e2⟩ := List.getElem_of_mem m'
  have inc := List.pairwise_iff_getElem.1 (h.script_inc t (h.o t))
  rcases Nat.lt_trichotomy i j with lt | rfl | lt
  · have := inc i j hi hj lt; rw [e1, e2] at this; exact lt_irrefl _ this
  · exact ne (congrArg Prod.snd (e1.symm.trans e2))
  · have := inc j i hj hi lt; rw [e1, e2] at this; exact lt_irrefl _ this

/-- What has a smaller label than something done is done. -/
theorem acts_down {r r' : Rec} (m : (b, r) ∈ h.acts t) (lt : a < b) (m' : (a, r') ∈ h.script t (h.o t)) : (a, r') ∈ h.acts t := by
  obtain ⟨l, eq⟩ := (h.prefix_ t).whole
  have inc := h.script_inc t (h.prefix_ t).o
  rw [← eq] at inc
  have m' : (a, r') ∈ h.acts t ++ l := by change _ ∈ (h.prefix_ t).acts ++ l; rw [eq]; exact m'
  rcases List.mem_append.1 m' with m' | m'
  · exact m'
  · exact absurd ((List.pairwise_append.1 inc).2.2 _ m _ m') (by simp; omega)

theorem At.script (he : h.At e t a k x) : ∃ r, (a, r) ∈ h.script t (h.o t) ∧ ∃ st, r.own[k]? = some st ∧ x ∈ st :=
  let ⟨r, m, s⟩ := he.act; ⟨r, script_of m, s⟩

theorem At.po (he : h.At e t a k x) (he' : h.At e' t b n y) (lt : a < b ∨ a = b ∧ k < n) : h.X.po e e' := by
  refine h.po he.ev he'.ev ?_
  obtain ⟨r, m, -⟩ := he.act; obtain ⟨r', m', -⟩ := he'.act
  rcases lt with lt | ⟨rfl, lt⟩
  · exact .inl ((h.prefix_ t).inc _ m _ m' lt)
  · exact .inr ⟨rfl, lt⟩

/-- **Every event of a thread is an action's.** -/
theorem at_of {q} (he : h.X.ev e = .own t q k x) : ∃ a, h.At e t a k x := by
  obtain ⟨i, j, rfl, hm⟩ := h.own he
  obtain ⟨r, hr, st, hs, hj⟩ := by simpa only [ownAt, Option.bind_eq_some_iff] using hm
  rcases (h.prefix_ t).cover i r hr (by rintro rfl; simp at hs) with ⟨p, hp, rfl, hi⟩ | ⟨j, x, hj, hx, bad⟩
  · exact ⟨p.1, by rw [show h.pos t p.1 = i from hi]; exact he, _, hp, st, hs, List.mem_of_getElem? hj⟩
  · exact (h.honest he hj hx bad).elim

/-- **What has a smaller label is there too.** -/
theorem At.before (he : h.At e t b n y) {r : Rec} {st} (lt : a < b ∨ a = b ∧ k < n) (m : (a, r) ∈ h.script t (h.o t)) (hs : r.own[k]? = some st) (hx : x ∈ st) : ∃ e', h.At e' t a k x := by
  obtain ⟨r', m', -⟩ := he.act
  have m : (a, r) ∈ h.acts t := by
    rcases lt with lt | ⟨rfl, lt⟩
    · exact acts_down m' lt m
    · rw [unique m (script_of m')]; exact m'
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
  obtain ⟨e', he'⟩ := h.earlier he.ev (m := h.pos t a) (n := k) (j := j) (z := x) (by
    rcases lt with lt | ⟨rfl, lt⟩
    · exact .inl ((h.prefix_ t).inc _ m _ m' lt)
    · exact .inr ⟨rfl, lt⟩) (by rw [ownAt, show (h.runs t)[h.pos t a]? = some r from (h.prefix_ t).record _ m, Option.bind_some, hs]; exact hj)
  exact ⟨e', he', _, m, st, hs, hx⟩

/-- An action's event is one, where its stage names nothing twice. -/
theorem At.same (he : h.At e t a k x) (he' : h.At e' t a k x) (nd : ∀ r, (a, r) ∈ h.script t (h.o t) → ∀ st, r.own[k]? = some st → st.Nodup) : e = e' := by
  obtain ⟨name, inj, _, hn, _⟩ := h.graph
  obtain ⟨r, m, st, hs, -⟩ := he.act
  have rec_ := (h.prefix_ t).record _ m
  obtain ⟨i, j, e1, n1, o1⟩ := Prog.own_name hn he.ev
  obtain ⟨i', j', e2, n2, o2⟩ := Prog.own_name hn he'.ev
  cases e1; cases e2
  rw [ownAt, show (h.runs t)[h.pos t a]? = some r from rec_, Option.bind_some, hs, Option.bind_some] at o1 o2
  obtain ⟨l1, g1⟩ := List.getElem?_eq_some_iff.1 o1; obtain ⟨l2, g2⟩ := List.getElem?_eq_some_iff.1 o2
  have := (List.Nodup.getElem_inj_iff (nd r (script_of m) st hs)).1 (g1.trans g2.symm)
  subst this
  exact inj (n1.trans n2.symm)

/-- No action issues work of a unit. -/
theorem script_unit (H : Host S) {o} {r : Rec} (m : (a, r) ∈ H.script t o) : r.unit = [] := by
  cases H.line t m <;> first | rfl | (unfold bar; split <;> rfl)

/-- Initial values and threads' events are all there is. -/
theorem init_or_at (e : h.E) : h.X.IsInit e ∨ ∃ t a k x, h.At e t a k x := by
  cases he : h.X.ev e with
  | init => exact .inl ⟨_, _, he⟩
  | own => obtain ⟨a, ha⟩ := at_of he; exact .inr ⟨_, _, _, _, ha⟩
  | unit i b =>
    exfalso
    obtain ⟨name, _, _, hn, _⟩ := h.graph
    obtain ⟨t, n, u, j, r, b0, -, hr, hb, hi, -⟩ := Prog.unit_name hn he
    have hx := hn i
    rw [hi] at hx
    simp only [Prog.evAt] at hx
    obtain ⟨x, ho, -⟩ := Option.map_eq_some_iff.1 hx
    have ev := Prog.ev_own hn hi ho
    obtain ⟨a, ev', r', m, -⟩ := at_of ev
    have e2 : h.pos t a = n := by rw [ev] at ev'; simpa using ev'.symm
    have := (h.prefix_ t).record _ m
    rw [show (h.prefix_ t).pos (a, r').1 = n from e2, hr] at this
    cases this
    rw [script_unit h.toHost (script_of m)] at hb
    simp at hb
end Hist
end Lachesis.AllReduceSglOneFence

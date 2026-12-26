import Kernels.TopK.Bars

/-! # Where a thread stands in its tree, and who meets with it -/

namespace Lachesis.TopK
open Front Exec

variable {k : KLaunch} {d : KDecoded} {T0 : Thread k → Tree} {runs : Thread k → List Rec} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} {n : Thread k → Nat}

/-- Before its record `i` the thread stands at `T`; the rest of what it issued goes on from there. -/
structure Cur (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (n : Thread k → Nat) (t : Thread k) (i : Nat) (T : Tree) (m c : Nat) : Prop where
  mc : mc (runs t) i = m
  cc : cc (runs t) i = c
  path : ∃ q T' m' c', Path (env k d t) q T m c ((runs t).drop i) T' m' c' ∧ (Stall runs n → (runs t).length ≤ n t → Rest (env k d t) m' c' T')

/-- The offer of a meeting. -/
def Act.offer : Act → Option Offer
  | .coll s g _ => some ⟨s, g⟩
  | .bar s | .arr s | .await s => some ⟨s, 0⟩
  | _ => none

/-- No record is left but quiet ones. -/
def Spent (runs : Thread k → List Rec) (t : Thread k) (i : Nat) : Prop := ∀ j r, i ≤ j → (runs t)[j]? = some r → Quiet r

theorem mc_succ {rs : List Rec} {i : Nat} {r : Rec} (h : rs[i]? = some r) : mc rs (i + 1) = mc rs i + if isMeet r then 1 else 0 := count_succ h
theorem cc_succ {rs : List Rec} {i : Nat} {r : Rec} (h : rs[i]? = some r) : cc rs (i + 1) = cc rs i + if isArr r || isAwait r then 1 else 0 := count_succ h

theorem quiet_same {rs : List Rec} {j j1 : Nat} (hq : ∀ i, j ≤ i → i < j1 → ∀ r', rs[i]? = some r' → Quiet r') : ∀ i, j ≤ i → i ≤ j1 → rnd rs i = rnd rs j ∧ cc rs i = cc rs j ∧ mc rs i = mc rs j := by
  intro i h1
  induction h1 with
  | refl => intro _; exact ⟨rfl, rfl, rfl⟩
  | @step i h1 ih =>
    intro h2
    obtain ⟨g1, g2, g3⟩ := ih (by omega)
    cases hr : rs[i]? with
    | none =>
      have e : rs.take (i + 1) = rs.take i := by rw [List.take_add_one, hr]; simp
      have e1 : cc rs (i + 1) = cc rs i := by unfold cc; rw [e]
      have e2 : mc rs (i + 1) = mc rs i := by unfold mc; rw [e]
      have e3 : rnd rs (i + 1) = rnd rs i := by unfold rnd; rw [e]
      exact ⟨e3.trans g1, e1.trans g2, e2.trans g3⟩
    | some r =>
      obtain ⟨f1, f2, f3, f4⟩ := (hq i h1 (by omega) r hr).shape
      exact ⟨by rw [Phased.rnd_succ hr, f4]; simpa using g1, by rw [cc_succ hr, f2, f3]; simpa using g2, by rw [mc_succ hr, f1]; simpa using g3⟩

section
variable {t : Thread k} {i : Nat} {T : Tree} {m c : Nat}

theorem drop_cons {r : Rec} (hr : (runs t)[i]? = some r) : (runs t).drop i = r :: (runs t).drop (i + 1) := by
  obtain ⟨hl, h⟩ := List.getElem?_eq_some_iff.1 hr
  rw [List.drop_eq_getElem_cons hl, h]

theorem Path.done_quiet {e : Env Reg Loc} {q m c m' c' : Nat} {T T' : Tree} {rs : List Rec} (hp : Path e q T m c rs T' m' c') (hT : T = .done ∨ T = .more) : ∀ r ∈ rs, Quiet r := by
  induction hp with
  | nil => simp
  | quiet hq _ ih => intro r hr; rcases List.mem_cons.1 hr with rfl | hr; exacts [hq, ih hT r hr]
  | _ => simp at hT

theorem Path.of_tau {e : Env Reg Loc} {q m c m' c' : Nat} {T T0 T' : Tree} {rs : List Rec} (hp : Path e q T0 m c rs T' m' c') (hT : T0 = .tau T) : ∃ q T'', Path e q T m c rs T'' m' c' ∧ (Rest e m' c' T' → Rest e m' c' T'') := by
  induction hp with
  | nil => exact ⟨0, _, .nil, fun h => by rw [hT] at h; cases h with | tau h => exact h⟩
  | tau hp => cases hT; exact ⟨_, _, hp, id⟩
  | quiet hq _ ih => obtain ⟨q, _, hp, h⟩ := ih hT; exact ⟨_, _, .quiet hq hp, h⟩
  | _ => cases hT

theorem Cur.tau (h : Cur k d runs n t i (.tau T) m c) : Cur k d runs n t i T m c := by
  obtain ⟨h2, h3, q, T', m', c', hp, hf⟩ := h
  obtain ⟨q', T'', hp', h'⟩ := hp.of_tau rfl
  exact ⟨h2, h3, q', T'', m', c', hp', fun h1 h4 => h' (hf h1 h4)⟩

/-- What a node that is not an action leaves. -/
theorem Cur.spent (h : Cur k d runs n t i T m c) (hT : T = .done ∨ T = .more) : Spent runs t i := by
  obtain ⟨-, -, q, T', m', c', hp, -⟩ := h
  intro j r hj hr
  refine hp.done_quiet hT r (List.mem_iff_getElem?.2 ⟨j - i, ?_⟩)
  rw [List.getElem?_drop, show i + (j - i) = j by omega, hr]

/-- Thread `t` stands at record `i` at the node `T`, and issues nothing past record `C` before the node's own. -/
structure Cur' (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (n : Thread k → Nat) (t : Thread k) (i : Nat) (T : Tree) (m c C : Nat) : Prop where
  mc : mc (runs t) i = m
  cc : cc (runs t) i = c
  path : ∃ q T' m' c', Path (env k d t) q T m c ((runs t).drop i) T' m' c' ∧ i + q ≤ C ∧ (Stall runs n → (runs t).length ≤ n t → Rest (env k d t) m' c' T')

theorem Cur'.toCur {C : Nat} (h : Cur' k d runs n t i T m c C) : Cur k d runs n t i T m c := let ⟨h1, h2, q, T', m', c', hp, _, hf⟩ := h; ⟨h1, h2, q, T', m', c', hp, hf⟩
theorem Cur.bound (h : Cur k d runs n t i T m c) : ∃ C, Cur' k d runs n t i T m c C := let ⟨h1, h2, q, T', m', c', hp, hf⟩ := h; ⟨i + q, h1, h2, q, T', m', c', hp, le_rfl, hf⟩
theorem Cur'.mono {C C' : Nat} (h : Cur' k d runs n t i T m c C) (hC : C ≤ C') : Cur' k d runs n t i T m c C' := let ⟨h1, h2, q, T', m', c', hp, h3, hf⟩ := h; ⟨h1, h2, q, T', m', c', hp, h3.trans hC, hf⟩
theorem Cur'.le {C : Nat} (h : Cur' k d runs n t i T m c C) : i ≤ C := let ⟨_, _, _, _, _, _, _, h3, _⟩ := h; by omega

theorem Path.up {e : Env Reg Loc} {q m c m' c' : Nat} {T T' : Tree} {rs : List Rec} (h : Path e q T m c rs T' m' c') : ∀ {q' : Nat}, q ≤ q' → Path e q' T m c rs T' m' c' := by
  induction h with
  | nil => intro _ _; exact .nil
  | tau hp => intro _ _; exact .tau hp
  | quiet hq _ ih => intro q' hle; obtain ⟨q', rfl⟩ : ∃ p, q' = p + 1 := ⟨q' - 1, by omega⟩; exact .quiet hq (ih (by omega))
  | did hd hp => intro _ _; exact .did hd hp
  | out hd hp => intro _ _; exact .out hd hp
  | badOn h1 h2 h3 => intro _ _; exact .badOn h1 h2 h3
  | badBar hd => intro _ _; exact .badBar hd

theorem Path.done_len {e : Env Reg Loc} {q m c m' c' : Nat} {T T' : Tree} {rs : List Rec} (hp : Path e q T m c rs T' m' c') (hT : T = .done ∨ T = .more) : rs.length ≤ q := by
  induction hp with
  | nil => simp
  | quiet hq _ ih => have := ih hT; simp; omega
  | _ => simp at hT

theorem Path.of_tau' {e : Env Reg Loc} {q m c m' c' : Nat} {T T0 T' : Tree} {rs : List Rec} (hp : Path e q T0 m c rs T' m' c') (hT : T0 = .tau T) : ∃ T'', Path e (q + Qb) T m c rs T'' m' c' ∧ (Rest e m' c' T' → Rest e m' c' T'') := by
  induction hp with
  | nil => exact ⟨_, .nil, fun h => by rw [hT] at h; cases h with | tau h => exact h⟩
  | tau hp => cases hT; exact ⟨_, hp.up (by omega), id⟩
  | quiet hq _ ih => obtain ⟨_, hp, h⟩ := ih hT; exact ⟨_, by rw [Nat.add_right_comm]; exact .quiet hq hp, h⟩
  | _ => cases hT

theorem Cur'.tau {C : Nat} (h : Cur' k d runs n t i (.tau T) m c C) : Cur' k d runs n t i T m c (C + Qb) := by
  obtain ⟨h2, h3, q, T', m', c', hp, hC, hf⟩ := h
  obtain ⟨T'', hp', h'⟩ := hp.of_tau' rfl
  exact ⟨h2, h3, _, T'', m', c', hp', by omega, fun h1 h4 => h' (hf h1 h4)⟩

/-- The next record of an action's node. -/
inductive Went (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (n : Thread k → Nat) (t : Thread k) (a : Act) (K : List Nat → Tree) (m c j : Nat) (r : Rec) : Prop
  | did {ans} (h : Did (env k d t) m c a ans r) (hc : Cur k d runs n t (j + 1) (K ans) (m + a.meets) (c + a.clus))
  | out (h : Out c a) (hr : r = failRec)
  | bad (h : Bad (env k d t) m a r) (hb : ∀ s, a = .bar s → ∀ j' r', j < j' → (runs t)[j']? ≠ some r')
      (hc : ∀ s g f, a = .coll s g f → ∃ x, Cur k d runs n t (j + 1) (K [x]) (m + 1) c)

/-- The next record of an action's node. -/
inductive Went' (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (n : Thread k → Nat) (t : Thread k) (a : Act) (K : List Nat → Tree) (m c j : Nat) (r : Rec) (C : Nat) : Prop
  | did {ans} (h : Did (env k d t) m c a ans r) (hc : Cur' k d runs n t (j + 1) (K ans) (m + a.meets) (c + a.clus) (j + 1 + Qb)) (hj : j ≤ C)
  | out (h : Out c a) (hr : r = failRec) (hj : j ≤ C)
  | bad (h : Bad (env k d t) m a r) (hb : ∀ s, a = .bar s → ∀ j' r', j < j' → (runs t)[j']? ≠ some r')
      (hc : ∀ s g f, a = .coll s g f → ∃ x, Cur k d runs n t (j + 1) (K [x]) (m + 1) c) (hj : j ≤ C)

/-- **An action's node**: nothing but quiet records follow, or quiet ones and then the action's own. -/
theorem Cur'.step (hs : Setup k d) {a : Act} {K : List Nat → Tree} {C : Nat} (h : Cur' k d runs n t i (.act a K) m c C) :
    Spent runs t i ∧ (Stall runs n → n t < (runs t).length ∨ Stops (env k d t) m c a) ∧ (runs t).length ≤ C ∨ ∃ j r, i ≤ j ∧ (runs t)[j]? = some r ∧ (∀ i', i ≤ i' → i' < j → ∀ r', (runs t)[i']? = some r' → Quiet r') ∧ TopK.mc (runs t) j = m ∧ TopK.cc (runs t) j = c ∧ Went' k d runs n t a K m c j r C := by
  obtain ⟨h2, h3, q, T', m', c', hp, hC, hf⟩ := h
  generalize hrs : (runs t).drop i = rs at hp
  generalize hT : Tree.act a K = T0 at hp
  have at_ {i : Nat} {r : Rec} {rs : List Rec} (h : (runs t).drop i = r :: rs) : (runs t)[i]? = some r ∧ (runs t).drop (i + 1) = rs := by
    have e : (runs t)[i]? = some r := by
      have := congrArg (·[0]?) h
      simpa [List.getElem?_drop] using this
    refine ⟨e, ?_⟩
    have := drop_cons (runs := runs) (t := t) e
    rw [h] at this; exact (List.cons.inj this).2.symm
  induction hp generalizing i with
  | @nil q T m c =>
    left
    refine ⟨fun j r hj hr => ?_, (fun h1 => by by_contra h4; rw [not_or] at h4; have := hf h1 (by omega); rw [← hT] at this; cases this with | stop h => exact h4.2 h), ?_⟩
    swap
    · have := congrArg List.length hrs
      simp at this; omega
    have : ((runs t).drop i)[j - i]? = some r := by rw [List.getElem?_drop, show i + (j - i) = j by omega, hr]
    rw [hrs] at this; simp at this
  | tau => cases hT
  | quiet hq _ ih =>
    obtain ⟨hr, hrs'⟩ := at_ hrs
    obtain ⟨g1, g2, g3, -⟩ := hq.shape
    rcases ih (i := i + 1) (by rw [mc_succ hr, g1]; simpa using h2) (by rw [cc_succ hr, g2, g3]; simpa using h3) (by omega) hf hrs' hT with ⟨h, hf'⟩ | ⟨j, r, h4, h6, h7, h8⟩
    · left; refine ⟨fun j r' hj hr' => ?_, hf'⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · rw [hr] at hr'; cases hr'; exact hq
      · exact h j r' hj hr'
    · refine .inr ⟨j, r, by omega, h6, fun i' hi hj r' hr' => ?_, h8⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · rw [hr] at hr'; cases hr'; exact hq
      · exact h7 i' hi hj r' hr'
  | did hd hp _ =>
    cases hT
    obtain ⟨hr, hrs'⟩ := at_ hrs
    obtain ⟨g1, g2⟩ := hd.count (words hs t)
    exact .inr ⟨i, _, le_rfl, hr, fun _ h h' => by omega, h2, h3, .did hd ⟨by rw [mc_succ hr, g1, h2], by rw [cc_succ hr, g2, h3], _, _, _, _, by rw [hrs']; exact hp, le_rfl, hf⟩ (by omega)⟩
  | out ho _ _ => cases hT; obtain ⟨hr, hrs'⟩ := at_ hrs; exact .inr ⟨i, _, le_rfl, hr, fun _ h h' => by omega, h2, h3, .out ho rfl (by omega)⟩
  | badOn hb ha hp _ =>
    cases hT; obtain ⟨hr, hrs'⟩ := at_ hrs
    obtain ⟨g1, g2, g3, -⟩ := hb.shape
    refine .inr ⟨i, _, le_rfl, hr, fun _ h h' => by omega, h2, h3, .bad hb (fun s hs => ?_) (fun s g f hs => ?_) (by omega)⟩
    · subst hs; simp at ha
    · subst hs
      rcases ha with ⟨_, _, _, -, hl⟩ | ⟨h | h, -⟩
      · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
        exact ⟨x, by rw [mc_succ hr, g1, h2]; rfl, by rw [cc_succ hr, g2, g3, h3]; rfl, _, _, _, _, by rw [hrs']; exact hp, hf⟩
      · obtain ⟨_, h⟩ := h; cases h
      · obtain ⟨_, h⟩ := h; cases h
  | badBar hb =>
    cases hT; obtain ⟨hr, hrs'⟩ := at_ hrs
    refine .inr ⟨i, _, le_rfl, hr, fun _ h h' => by omega, h2, h3, .bad hb (fun _ _ j r' h h' => ?_) (by rintro _ _ _ ⟨⟩) (by omega)⟩
    have : ((runs t).drop (i + 1))[j - (i + 1)]? = some r' := by rw [List.getElem?_drop, show i + 1 + (j - (i + 1)) = j by omega, h']
    rw [hrs'] at this; simp at this

theorem Went'.le {a : Act} {K : List Nat → Tree} {j C : Nat} {r : Rec} (h : Went' k d runs n t a K m c j r C) : j ≤ C := by cases h <;> assumption

theorem Went'.toWent {a : Act} {K : List Nat → Tree} {j C : Nat} {r : Rec} (h : Went' k d runs n t a K m c j r C) : Went k d runs n t a K m c j r := by
  cases h with
  | did hd hc => exact .did hd hc.toCur
  | out h hr => exact .out h hr
  | bad h hb hc => exact .bad h hb hc

theorem Cur.step (hs : Setup k d) {a : Act} {K : List Nat → Tree} (h : Cur k d runs n t i (.act a K) m c) :
    Spent runs t i ∧ (Stall runs n → n t < (runs t).length ∨ Stops (env k d t) m c a) ∨ ∃ j r, i ≤ j ∧ (runs t)[j]? = some r ∧ (∀ i', i ≤ i' → i' < j → ∀ r', (runs t)[i']? = some r' → Quiet r') ∧ TopK.mc (runs t) j = m ∧ TopK.cc (runs t) j = c ∧ Went k d runs n t a K m c j r := by
  obtain ⟨C, hC⟩ := h.bound
  rcases hC.step hs with ⟨h1, h2, -⟩ | ⟨j, r, h1, h2, h3, h4, h5, h6⟩
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨j, r, h1, h2, h3, h4, h5, h6.toWent⟩
end

/-! ## A warp meets -/

/-- Lane `q` of thread `t`'s warp. -/
def mate (h : Setup k d) (t : Thread k) (q : Fin 32) : Thread k := (t.1, ⟨32 * (t.2.val / 32) + q, by have := h.tid t; have := q.isLt; exact lt_of_lt_of_eq (by omega) h.nthreads.symm⟩)

theorem mate_eq (h : Setup k d) {t u : Thread k} (hc : u.1 = t.1) (hw : u.2.val / 32 = t.2.val / 32) : u = mate h t (env k d u).lane := by
  refine Prod.ext hc (Fin.ext ?_)
  change u.2.val = 32 * (t.2.val / 32) + u.2.val % 32
  omega

section
variable {e : Env Reg Loc} {m c : Nat} {a : Act} {ans : List Nat} {r : Rec} {k' j : Nat} {l : Loc} {o : Offer} {ins : Offers}

theorem Did.meeting (h : Did e m c a ans r) (hm : (r.own[k']?).bind (·[j]?) = some (.meet l o ins)) : k' = 0 ∧ j = 0 ∧ l = e.meet full m ∧ a.offer = some o ∧ ins.all (·.site == o.site) = true ∧
    ∃ v, (r.own[1]?).bind (·[0]?) = some (.acc ⟨[e.meet full m], .read .weak (.wait (.reached (e.peers full))) v⟩) := by
  cases h with
  | ld => rcases k' with _ | k' <;> simp at hm
  | st => rcases k' with _ | k' <;> simp at hm
  | coll h => rcases k' with _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨rfl, rfl, rfl, rfl, h, _, rfl⟩
  | bar h => rcases k' with _ | _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [barRec] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨rfl, rfl, rfl, rfl, h, _, rfl⟩
  | arr _ h => rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [arrRec, meetRec] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨rfl, rfl, rfl, rfl, h, _, rfl⟩
  | await _ h => rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [awaitRec, meetRec] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm; exact ⟨rfl, rfl, rfl, rfl, h, _, rfl⟩
  | poll => rcases k' with _ | _ | k' <;> rcases j with _ | _ | j <;> simp at hm
  | pick | mapa => simp at hm
  | _ => rcases k' with _ | k' <;> rcases j with _ | j <;> simp [failRec, tileRec] at hm

/-- Why a meeting fails: another lane is elsewhere, or a barrier's lane offers something, or the lane asked for came with nothing. -/
theorem Bad.meeting (h : Bad e m a r) (hm : (r.own[k']?).bind (·[j]?) = some (.meet l o ins)) : k' = 0 ∧ j = 0 ∧ l = e.meet full m ∧ a.offer = some o ∧
    (ins.all (·.site == o.site) = false ∨ ins.all (·.arg == 0) = false ∧ (∃ s, a = .bar s) ∨ (∃ s g f, a = .coll s g f ∧ f ins = none) ∧ ∃ v, (r.own[1]?).bind (·[0]?) = some (.acc ⟨[e.meet full m], .read .weak (.wait (.reached (e.peers full))) v⟩)) := by
  cases h with
  | off h ha =>
    rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp [StepOut.fail] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    refine ⟨rfl, rfl, rfl, ?_, .inl h⟩
    rcases ha with ⟨f, rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩ <;> rfl
  | arg h ha =>
    rcases k' with _ | _ | k' <;> rcases j with _ | j <;> simp [StepOut.fail] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨rfl, rfl, rfl, rfl, .inr (.inl ⟨ha, _, rfl⟩)⟩
  | lone h ho =>
    rcases k' with _ | _ | _ | k' <;> rcases j with _ | _ | j <;> simp [meetRec, StepOut.fail] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨rfl, rfl, rfl, rfl, .inr (.inr ⟨⟨_, _, _, rfl, ho⟩, _, rfl⟩)⟩

theorem Did.is_meet (h : Did e m c a ans r) (ho : a.offer = some o) : ∃ ins, (r.own[0]?).bind (·[0]?) = some (.meet (e.meet full m) o ins) := by
  cases h <;> cases ho <;> exact ⟨_, rfl⟩
theorem Bad.is_meet (h : Bad e m a r) : ∃ o ins, a.offer = some o ∧ (r.own[0]?).bind (·[0]?) = some (.meet (e.meet full m) o ins) := by
  cases h with
  | off h ha => rcases ha with ⟨f, rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩ <;> exact ⟨_, _, rfl, rfl⟩
  | _ => exact ⟨_, _, rfl, rfl⟩
end

theorem meeting_isMeet {r : Rec} {l : Loc} {o : Offer} {ins : Offers} (hm : (r.own[0]?).bind (·[0]?) = some (.meet l o ins)) : isMeet r = true := by
  unfold isMeet
  cases h : r.own with
  | nil => simp [h] at hm
  | cons x xs => cases x with
    | nil => simp [h] at hm
    | cons y ys => simp [h] at hm; subst hm; rfl

namespace World
variable (W : World k d T0 runs G n)
include W

/-- A meeting is its record's first event. -/
theorem meet_first {t : Thread k} {i k' j : Nat} {l : Loc} {o : Offer} {ins : Offers} (h : ownAt runs t i k' j = some (.meet l o ins)) : k' = 0 ∧ j = 0 ∧ l = .meet t.1 (t.2.val / 32) full (mc (runs t) i) := by
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
  rcases W.desc hr with hq | hd | hf | hb
  · obtain ⟨-, h1 | ⟨xs, h1, hq⟩⟩ := hq
    · simp [h1] at h
    · rw [h1] at h; rcases k' with _ | k'
      · have : QuietEv (.meet l o ins) := hq _ (List.mem_of_getElem? (by simpa using h))
        exact this.elim
      · simp at h
  · obtain ⟨h1, h2, h3, -⟩ := hd.meeting h; exact ⟨h1, h2, h3⟩
  · subst hf; rcases k' with _ | k' <;> rcases j with _ | j <;> simp [failRec] at h
  · obtain ⟨h1, h2, h3, -⟩ := hb.meeting h; exact ⟨h1, h2, h3⟩

/-- The half record blocks, so it is not quiet. -/
theorem half_live {t : Thread k} {r : Rec} (hr : (runs t)[n t]? = some r) : ¬Quiet r := by
  rintro ⟨-, h⟩
  obtain ⟨-, st, hst, a, ha, hb⟩ := W.half hr
  rcases h with h | ⟨xs, h, hq⟩
  · rw [h] at hst; cases hst
  · rw [h] at hst
    obtain rfl := List.mem_singleton.1 hst
    have := hq _ ha
    unfold QuietEv at this
    split at this
    · cases ‹Ev.acc _ = _›; cases hb
    all_goals first | (cases ‹Ev.acc _ = _›; done) | exact this.elim

/-- An offer to a meeting comes from the node where its lane stands. -/
theorem offered {u : Thread k} {i i' k' j : Nat} {a : Act} {K : List Nat → Tree} {m c : Nat} {l : Loc} {o o' : Offer} {ins : Offers} (hC : Cur k d runs n u i (.act a K) m c) (ho : a.offer = some o) (ht : ¬Out c a)
    (h : ownAt runs u i' k' j = some (.meet l o' ins)) (hl : l = .meet u.1 (u.2.val / 32) full m) : o' = o ∧ i ≤ i' ∧ k' = 0 ∧ j = 0 := by
  obtain ⟨r, hr, h'⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rfl, rfl, h2⟩ := W.meet_first h
  rw [hl] at h2; simp only [Loc.meet.injEq, true_and] at h2
  have hmr := meeting_isMeet h'
  have lt {j j' : Nat} {r' : Rec} (hj : (runs u)[j]? = some r') (hm : isMeet r' = true) (hjj : j < j') : mc (runs u) j < mc (runs u) j' := count_lt (p := isMeet) hj hm hjj
  have hii : i ≤ i' := by
    by_contra hn
    have := lt hr hmr (Nat.not_le.1 hn); have := hC.mc; omega
  refine ⟨?_, hii, rfl, rfl⟩
  rcases hC.step W.set with h1 | ⟨j, r', h1, h3, h4, h5, h6, hw⟩
  · have := (h1.1 i' r hii hr).shape.1; rw [hmr] at this; cases this
  · have hr'm : isMeet r' = true := by
      cases hw with
      | did hd => obtain ⟨_, h⟩ := hd.is_meet ho; exact meeting_isMeet h
      | bad hb => exact hb.shape.1
      | out ho' _ => exact (ht ho').elim
    have hji : j = i' := by
      rcases Nat.lt_trichotomy j i' with h7 | h7 | h7
      · have := lt h3 hr'm h7; omega
      · exact h7
      · have := (h4 i' hii h7 r hr).shape.1; rw [hmr] at this; cases this
    subst hji
    obtain rfl := Option.some.inj (hr.symm.trans h3)
    cases hw with
    | did hd => obtain ⟨-, -, -, h, -⟩ := hd.meeting h'; exact Option.some.inj (h.symm.trans ho)
    | bad hb => obtain ⟨-, -, -, h, -⟩ := hb.meeting h'; exact Option.some.inj (h.symm.trans ho)
    | out ho' _ => exact (ht ho').elim

end World
end Lachesis.TopK

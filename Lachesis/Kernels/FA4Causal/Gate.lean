import Kernels.FA4Causal.Where
import Kernels.FA4Causal.Ring.Window
import Proofs.Kit.Protocol.Prefix

/-! # A barrier of the block

What passes a wait of `bar.sync` comes after all that any of the barrier's threads did before its arrival in that round. This is for the barriers of the first lines, 0 and 2, in any runs: it rests only on each thread's uses of the barrier, all but its last with a wait.
-/

namespace Lachesis.FA4Causal
open Front Flow Exec Exec.Ring

/-! ## The records counted -/

/-- How many of the first `i` records are `p`. -/
def cnt (p : Rec → Bool) (rs : List Rec) (i : Nat) : Nat := (rs.take i).countP p
theorem cnt_succ {p : Rec → Bool} {rs : List Rec} {i : Nat} {r : Rec} (h : rs[i]? = some r) : cnt p rs (i + 1) = cnt p rs i + if p r then 1 else 0 := by
  unfold cnt; rw [List.take_add_one, h, List.countP_append]; simp [List.countP_cons]
theorem cnt_mono {p : Rec → Bool} {rs : List Rec} {i i' : Nat} (h : i ≤ i') : cnt p rs i ≤ cnt p rs i' := (List.take_sublist_take_left h).countP_le
theorem cnt_last {p : Rec → Bool} {rs : List Rec} : ∀ {i : Nat}, 0 < cnt p rs i → ∃ (i' : Nat) (r : Rec), i' < i ∧ rs[i']? = some r ∧ p r = true ∧ cnt p rs i' + 1 = cnt p rs i
  | 0, h => by simp [cnt] at h
  | i + 1, h => by
    cases hr : rs[i]? with
    | none =>
      have e : cnt p rs (i + 1) = cnt p rs i := by unfold cnt; rw [List.take_add_one, hr]; simp
      rw [e] at h ⊢
      obtain ⟨i', r, h1, h2⟩ := cnt_last h
      exact ⟨i', r, by omega, h2⟩
    | some r =>
      rw [cnt_succ hr] at h ⊢
      by_cases hn : p r = true
      · exact ⟨i, r, by omega, hr, hn, by simp [hn]⟩
      · simp only [hn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h ⊢
        obtain ⟨i', r, h1, h2⟩ := cnt_last h
        exact ⟨i', r, by omega, h2⟩
theorem cnt_lt {p : Rec → Bool} {rs : List Rec} {i i' : Nat} {r : Rec} (h : rs[i]? = some r) (hp : p r = true) (hi : i < i') : cnt p rs i < cnt p rs i' := by
  have := cnt_mono (p := p) (rs := rs) (show i + 1 ≤ i' from hi)
  rw [cnt_succ h, ite_eq_left hp] at this; omega
theorem cnt_inj {p : Rec → Bool} {rs : List Rec} {i i' : Nat} {r r' : Rec} (h : rs[i]? = some r) (hp : p r = true) (h' : rs[i']? = some r') (hp' : p r' = true) (e : cnt p rs i = cnt p rs i') : i = i' := by
  rcases Nat.lt_trichotomy i i' with hl | hl | hl
  · have := cnt_lt h hp hl; omega
  · exact hl
  · have := cnt_lt h' hp' hl; omega

/-! ## The barrier -/

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- What the threads of block `c` do at the barrier: the first `n'` of them only, and once they do not wait there they do not come again. -/
structure Uses (H : Exec (ids (Thread k) Nat Nat Loc) E) (runs : Thread k → List Rec) (c : Nat) (b : BarId) (n n' : Nat) : Prop where
  pos : 0 < n'
  unit : ∀ (t : Thread k) (i : Nat) (r : Rec), t.1.val = c → (runs t)[i]? = some r → (∃ e k' y, H.ev e = .own t (t, i) k' y ∧ Real r y) → ∀ u ∈ r.unit, ∀ a ∈ u, a.op.writes = true → .bar c b ∉ a.fp
  uses : ∀ (t : Thread k) (i : Nat) (r : Rec), t.1.val = c → (runs t)[i]? = some r → (∃ e k' y, H.ev e = .own t (t, i) k' y ∧ Real r y) → AtBar c b r → t.2.val < n' ∧ ∃ w, Crosses c b n n' w r ∧ (w = false → ∀ (i' : Nat) (r' : Rec), i < i' → (runs t)[i']? = some r' → (∃ e k' y, H.ev e = .own t (t, i') k' y ∧ Real r' y) → ¬AtBar c b r')

open Classical in
/-- The round of a thread's record `i`. -/
noncomputable def pass (c : Nat) (b : BarId) (rs : List Rec) (i : Nat) : Nat := cnt (fun r => decide (AtBar c b r)) rs i

def arrEv (c : Nat) (b : BarId) (n n' : Nat) (u : Val) : Ev Loc := .acc ⟨[.bar c b], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 n' 1) none u⟩
def waitEv (c : Nat) (b : BarId) (u v : Val) : Ev Loc := .acc ⟨[.bar c b], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩

/-- The arrival and the wait of a record at the barrier. -/
structure Arr_ (H : Exec (ids (Thread k) Nat Nat Loc) E) (runs : Thread k → List Rec) (c : Nat) (b : BarId) (n n' m : Nat) (t : Thread k) (i j : Nat) (u : Val) (a : E) : Prop where
  blk : t.1.val = c
  at_ : ∃ r, (runs t)[i]? = some r ∧ AtBar c b r ∧ r.own[j]? = some [arrEv c b n n' u]
  pass : pass c b (runs t) i = m
  ev : H.ev a = .own t (t, i) j (arrEv c b n n' u)
structure Wait_ (H : Exec (ids (Thread k) Nat Nat Loc) E) (runs : Thread k → List Rec) (c : Nat) (b : BarId) (n n' m : Nat) (t : Thread k) (i j : Nat) (u : Val) (a : E) : Prop where
  blk : t.1.val = c
  at_ : ∃ r, (runs t)[i]? = some r ∧ AtBar c b r ∧ r.own[j]? = some [arrEv c b n n' u]
  pass : pass c b (runs t) i + 1 = m
  ev : ∃ v, H.ev a = .own t (t, i) (j + 1) (waitEv c b u v)

def gatePlan (H : Exec (ids (Thread k) Nat Nat Loc) E) (runs : Thread k → List Rec) (c : Nat) (b : BarId) (n n' : Nat) : Plan Unit E where
  dom _ := True
  mode _ := .bar n n'
  arr _ m p a := ∃ t i j u, Arr_ H runs c b n n' m t i j u a ∧ t.2.val = p ∧ p < n'
  wait _ m a := ∃ t i j u, Wait_ H runs c b n n' m t i j u a

theorem Crosses.stage {c n n' : Nat} {b : BarId} {w : Bool} {r : Rec} (h : Crosses c b n n' w r) {j : Nat} {st : List (Ev Loc)} (hj : r.own[j]? = some st) {a : Access Loc Empty .thread} (hm : .acc a ∈ st) (hl : .bar c b ∈ a.fp) :
    ∃ u v, (r.own[j]? = some [arrEv c b n n' u] ∧ st = [arrEv c b n n' u] ∧ ∀ j' u', r.own[j']? = some [arrEv c b n n' u'] → j' = j) ∨ (∃ j', j = j' + 1 ∧ r.own[j']? = some [arrEv c b n n' u] ∧ st = [waitEv c b u v]) ∧ w = true := by
  obtain ⟨rest, u, v, hu, hrest, ho⟩ := h
  have key {j : Nat} {st : List (Ev Loc)} (hj : r.own[j]? = some st) {a : Access Loc Empty .thread} (hm : .acc a ∈ st) (hl : .bar c b ∈ a.fp) : (j = rest.length ∧ st = [arrEv c b n n' u]) ∨ (j = rest.length + 1 ∧ st = [waitEv c b u v]) ∧ w = true := by
    rcases Nat.lt_trichotomy j rest.length with hk | hk | hk
    · rw [ho, List.append_assoc, List.getElem?_append_left hk] at hj
      exact (hrest st (List.mem_of_getElem? hj) a hm hl).elim
    · subst hk
      rw [ho, List.append_assoc, List.getElem?_append_right le_rfl] at hj
      exact .inl ⟨rfl, by simpa [arrEv] using hj.symm⟩
    · cases w
      · rw [ho, List.getElem?_eq_none (by simp; omega)] at hj; cases hj
      · obtain rfl : j = rest.length + 1 := by
          have := (List.getElem?_eq_some_iff.1 hj).1
          rw [ho] at this; simp at this; omega
        rw [ho, List.getElem?_append_right (by simp)] at hj
        exact .inr ⟨⟨rfl, by simpa [waitEv] using hj.symm⟩, rfl⟩
  have h0 : r.own[rest.length]? = some [arrEv c b n n' u] := by rw [ho]; simp; rfl
  refine ⟨u, v, ?_⟩
  rcases key hj hm hl with ⟨rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, h⟩
  · refine .inl ⟨h0, rfl, fun j' u' h' => ?_⟩
    rcases key h' (.head _) (.head _) with ⟨h, -⟩ | ⟨⟨-, h⟩, -⟩
    · exact h
    · simp [arrEv, waitEv] at h
  · exact .inr ⟨⟨_, rfl, h0, rfl⟩, h⟩

namespace View
variable (V : View k d q pre runs H) {t u : Thread k} {i i' j j' k' m c n n' p : Nat} {b : BarId} {r : Rec} {a e e' i0 : E} {y y' : Ev Loc} {l : Loc}
include V

/-- An event at the barrier is an arrival or a wait. -/
theorem at_gate (U : Uses H runs c b n n') (hi : ¬H.IsInit e) (ha : H.Writes e ∨ H.obj e ∨ H.blocks e) (hl : H.In e (.bar c b)) : ∃ t i j u, t.2.val < n' ∧ ((∃ m, Arr_ H runs c b n n' m t i j u e) ∨ ∃ m, Wait_ H runs c b n n' m t i j u e) := by
  cases hev : H.ev e with
  | init l v => exact (hi ⟨_, _, hev⟩).elim
  | own t rr k' y =>
    obtain ⟨i, r, rfl, hr, j, hj⟩ := V.of_own hev
    have hl' : .bar c b ∈ y.fp := by simpa [Exec.In, Exec.fp, hev] using hl
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hj
    have m1 := List.mem_of_getElem? h1
    have m2 := List.mem_of_getElem? h2
    cases y with
    | acc a =>
      have hA : AtBar c b r := ⟨st, m1, a, m2, hl'⟩
      have hc : t.1.val = c := (((V.home_rec hr).1 st m1 a m2 _ hl').2 _ _ rfl).symm
      obtain ⟨hn, w, hC, -⟩ := U.uses t i r hc hr ⟨e, k', _, hev, .inl ⟨a, rfl, _, hl', by simp⟩⟩ hA
      obtain ⟨u, v, ⟨h3, rfl, -⟩ | ⟨⟨j', rfl, h3, rfl⟩, -⟩⟩ := hC.stage h1 m2 hl'
      · rw [List.mem_singleton.1 m2] at hev
        exact ⟨t, i, k', u, hn, .inl ⟨_, hc, ⟨r, hr, hA, h3⟩, rfl, hev⟩⟩
      · rw [List.mem_singleton.1 m2] at hev
        exact ⟨t, i, j', u, hn, .inr ⟨_, hc, ⟨r, hr, hA, h3⟩, rfl, v, hev⟩⟩
    | _ => rcases ha with ha | ha | ha <;> simp [Exec.Writes, Exec.obj, Exec.blocks, Exec.acc?, hev] at ha
  | unit i0 a =>
    obtain ⟨t, i, n, j, r, y, b0, h0, hr, -, hb, hfp, -, -, -, hwr, -⟩ := V.of_unit hev
    have hl' : .bar c b ∈ b0.fp := by rw [← hfp]; simpa [Exec.In, Exec.fp, hev] using hl
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 hb
    have m1 := List.mem_of_getElem? h1
    have m2 := List.mem_of_getElem? h2
    have hc : t.1.val = c := (((V.home_rec hr).2 st m1 _ m2 _ hl').2 _ _ rfl).symm
    exact (U.unit t i r hc hr ⟨_, _, _, h0, .inr ⟨st, m1, _, m2, _, hl', by simp⟩⟩ st m1 _ m2 (by
      rw [← hwr]
      rcases ha with ha | ha | ha
      · simpa [Exec.Writes, Exec.acc?, hev] using ha
      · obtain ⟨fp, op⟩ := a
        cases op with
        | read s q v => cases q; simp [Exec.obj, Exec.acc?, hev, Op.obj] at ha
        | _ => rfl
      · obtain ⟨fp, op⟩ := a
        cases op with
        | read s q v => cases q; simp [Exec.blocks, Exec.acc?, hev, Op.blocks] at ha
        | _ => rfl) hl').elim

/-- A wait that is over comes before what its thread does later. -/
theorem before_po {sc : Scope} {fp : Fp} {cd : Cond} {v : Val} (h : H.ev e = .own t (t, i) k' (.acc ⟨fp, .read (.strong .acquire sc) (.wait cd) v⟩)) (h' : H.ev e' = .own t (t, i') j' y') (hlt : i < i' ∨ i = i' ∧ k' < j') : H.Before e e' := by
  exact .single (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, h, Op.blocks]), V.po h h' hlt, .inl (by simp [Exec.acq, Exec.acc?, h, Op.acq])⟩))

open Classical in
theorem gate_rules (U : Uses H runs c b n n') : (gatePlan H runs c b n n').Rules H := by
  have rA {r : Rec} {u : Val} : Real r (arrEv c b n n' u) := .inl ⟨_, rfl, _, .head _, by simp⟩
  have rW {r : Rec} {u v : Val} : Real r (waitEv c b u v) := .inl ⟨_, rfl, _, .head _, by simp⟩
  -- a thread's arrival of a round is one event
  have one {m m' : Nat} {t : Thread k} {i i' j j' : Nat} {u u' : Val} {a a' : E} (h : Arr_ H runs c b n n' m t i j u a) (h' : Arr_ H runs c b n n' m' t i' j' u' a') (e : i = i') : a = a' := by
    subst e
    obtain ⟨hc, ⟨r, hr, hA, h1⟩, -, h2⟩ := h
    obtain ⟨-, ⟨r', hr', -, h1'⟩, -, h2'⟩ := h'
    rw [hr] at hr'; cases hr'
    obtain ⟨-, w, hC, -⟩ := U.uses t i r hc hr ⟨_, _, _, h2, rA⟩ hA
    obtain ⟨_, _, ⟨-, -, h3⟩ | ⟨⟨_, -, -, h3⟩, -⟩⟩ := hC.stage h1 (.head _) (.head _)
    · obtain rfl := h3 _ _ h1'
      exact (V.once h2 h2' hr h1).1
    · simp [arrEv, waitEv] at h3
  have hz : ∀ e, (∃ m p, (gatePlan H runs c b n n').arr () m p e) ∨ (∃ m, (gatePlan H runs c b n n').wait () m e) → ∃ z, H.IsInit z ∧ H.In z (.bar c b) := by
    refine fun e => before_induction (P := fun e => (∃ m p, (gatePlan H runs c b n n').arr () m p e) ∨ (∃ m, (gatePlan H runs c b n n').wait () m e) → ∃ z, H.IsInit z ∧ H.In z (.bar c b)) V.ha V.he.finite_noninitial (fun x ih hx => ?_) e
    obtain ⟨hr, hl⟩ : H.Reads x ∧ H.In x (.bar c b) := by
      rcases hx with ⟨m, p, t, i, j, u, h, -⟩ | ⟨m, t, i, j, u, h⟩
      · simp [Exec.Reads, Exec.In, Exec.fp, Exec.acc?, h.ev, arrEv, Op.reads, Ev.fp]
      · obtain ⟨v, h⟩ := h.ev; simp [Exec.Reads, Exec.In, Exec.fp, Exec.acc?, h, waitEv, Op.reads, Ev.fp]
    obtain ⟨s, hs⟩ := V.ha.wf.rf_total x _ hr hl
    obtain ⟨hw, -, hsl, -⟩ := V.ha.wf.rf_wf _ _ _ hs
    by_cases hi : H.IsInit s
    · exact ⟨s, hi, hsl⟩
    refine ih s (.single (.inr (.inr ⟨_, hs⟩))) hi ?_
    obtain ⟨t, i, j, u, hn, ⟨m, h⟩ | ⟨m, h⟩⟩ := V.at_gate U hi (.inl hw) hsl
    · exact .inl ⟨m, _, t, i, j, u, h, rfl, hn⟩
    · exact .inr ⟨m, t, i, j, u, h⟩
  have pp {m m' : Nat} {t t' : Thread k} {i i' j j' : Nat} {u u' : Val} {a a' : E} (h : Arr_ H runs c b n n' m t i j u a) (h' : Arr_ H runs c b n n' m' t' i' j' u' a') (hm : m = m') (ht : t.2.val = t'.2.val) : a = a' := by
    obtain rfl : t = t' := Prod.ext (Fin.ext (h.blk.trans h'.blk.symm)) (Fin.ext ht)
    obtain ⟨r, hr, hA, -⟩ := h.at_
    obtain ⟨r', hr', hA', -⟩ := h'.at_
    exact one h h' (cnt_inj (p := fun r => decide (AtBar c b r)) hr (by simpa using hA) hr' (by simpa using hA') (by have := h.pass; have := h'.pass; unfold FA4Causal.pass at *; omega))
  refine ⟨V.he.finite_noninitial, fun _ _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => U.pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => by simp [gatePlan, Mode.named] at h⟩
  · rintro ⟨⟩ hA
    obtain ⟨z, hzi, hzl⟩ : ∃ z, H.IsInit z ∧ H.In z (.bar c b) := by
      obtain ⟨e, ⟨m, p, h⟩ | ⟨m, h⟩⟩ := hA
      · exact hz e (.inl ⟨m, p, h⟩)
      · exact hz e (.inr ⟨m, h⟩)
    obtain ⟨l, v, hzv⟩ := id hzi
    obtain rfl : .bar c b = l := by simpa [Exec.In, Exec.fp, hzv] using hzl
    have fa {m p : Nat} {a : E} (h : (gatePlan H runs c b n n').arr () m p a) : H.SameFp a z := by
      obtain ⟨t, i, j, u, h, -⟩ := h; intro l; simp [Exec.In, Exec.fp, h.ev, arrEv, hzv, Ev.fp]
    have at_ {a : E} (hi : ¬H.IsInit a) (ha : H.Writes a ∨ H.obj a ∨ H.blocks a) (hl : H.In a (.bar c b)) : (∃ m p, (gatePlan H runs c b n n').arr () m p a) ∨ ∃ m, (gatePlan H runs c b n n').wait () m a := by
      obtain ⟨t, i, j, u, hn, ⟨m, h⟩ | ⟨m, h⟩⟩ := V.at_gate U hi ha hl
      · exact .inl ⟨m, _, t, i, j, u, h, rfl, hn⟩
      · exact .inr ⟨m, t, i, j, u, h⟩
    have ob {a : E} (h : (∃ m p, (gatePlan H runs c b n n').arr () m p a) ∨ ∃ m, (gatePlan H runs c b n n').wait () m a) : H.obj a := by
      rcases h with ⟨m, p, t, i, j, u, h, -⟩ | ⟨m, t, i, j, u, h⟩
      · simp [Exec.obj, Exec.acc?, h.ev, arrEv, Op.obj, Upd.obj]
      · obtain ⟨v, h⟩ := h.ev; simp [Exec.obj, Exec.acc?, h, waitEv, Op.obj, Cond.obj]
    refine ⟨z, ⟨_, hzl⟩, by simp [Exec.Writes, hzv], by simp [Exec.Reads, Exec.acc?, hzv], ?_, ?_, fun _ _ _ _ _ _ => .inl hzi, fun a ⟨m, p, h⟩ => fa h, ?_, ?_⟩
    · rw [show H.wv z = v by simp [Exec.wv, hzv], V.he.initial_value hzv]
      simp [gatePlan, Mode.state, KLaunch.prog, KLaunch.init, Loc.init]
    · intro a _ ha ⟨l, h1, h2⟩
      have hl : l = .bar c b := by simpa [Exec.In, Exec.fp, hzv] using h2
      subst hl
      by_cases hi : H.IsInit a
      · obtain ⟨l', v', ha'⟩ := id hi
        obtain rfl : Loc.bar c b = l' := by simpa [Exec.In, Exec.fp, ha'] using h1
        exact .inr (.inl (V.he.init_unique ha' hzv))
      rcases at_ hi (.inl ha) h1 with h | ⟨m, t, i, j, u, h⟩
      · exact .inr (.inr h)
      · obtain ⟨v, h⟩ := h.ev; simp [Exec.Writes, Exec.acc?, h, waitEv, Op.writes] at ha
    · rintro q ⟨m, t, i, j, u, h⟩ l
      obtain ⟨v, h⟩ := h.ev; simp [Exec.In, Exec.fp, h, waitEv, hzv, Ev.fp]
    · intro a ha b' _ hr ho hf hi
      exact .inr ⟨ob (.inl ha), ob (at_ hi (.inr ho) ((hf _).2 hzl)), fun l => (fa ha.choose_spec.choose_spec l).trans (hf l).symm⟩
  · rintro ⟨⟩ m p a ⟨t, i, j, u, h, rfl, hn⟩; exact hn
  · rintro ⟨⟩ m p a a' ⟨t, i, j, u, h, h1, -⟩ ⟨t', i', j', u', h', h1', -⟩; exact pp h h' rfl (h1.trans h1'.symm)
  · rintro ⟨⟩ m p m' p' a ⟨t, i, j, u, h, h1, -⟩ ⟨t', i', j', u', h', h1', -⟩
    have e := h.ev.symm.trans h'.ev
    simp only [Event.own.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := e
    exact ⟨h.pass.symm.trans h'.pass, h1.symm.trans h1'⟩
  · rintro ⟨⟩ m p a ⟨t, i, j, u, h, h1, -⟩
    exact ⟨.thread, _, none, u, by rw [Exec.acc?, h.ev]; rfl, trivial⟩
  · rintro ⟨⟩ m q ⟨t, i, j, u, h⟩
    obtain ⟨r, hr, hA, h1⟩ := h.at_
    obtain ⟨v, hv⟩ := h.ev
    obtain ⟨a, ha⟩ := V.back hv (i' := i) (k'' := j) (j := 0) (.inr ⟨rfl, by omega⟩) (by simp [ownAt, hr, h1]; rfl)
    have hrv : H.rv a = u := by simp [Exec.rv, Exec.acc?, ha, arrEv, Op.rv?]
    refine .inr ⟨rfl, pass c b (runs t) i, t.2.val, a, h.pass.symm, ⟨t, i, j, u, ⟨h.blk, ⟨r, hr, hA, h1⟩, rfl, ha⟩, rfl, (U.uses t i r h.blk hr ⟨_, _, _, ha, rA⟩ hA).1⟩, ?_, ?_⟩
    · exact V.ha.base_cause (V.path ha hv (.inr ⟨rfl, by omega⟩) (by simp [tcgen05, ha, arrEv]) (by simp [tcgen05, hv, waitEv])) (proxy_own ha (by simp [arrEv])) (proxy_own hv (by simp [waitEv]))
    · rw [hrv]; exact ⟨_, _, _, _, _, _, hv⟩
  · rintro ⟨⟩ m p a ⟨t, i, j, u, h, h1, -⟩ -
    obtain ⟨i', r, hlt, hr, hA, hm⟩ := cnt_last (p := fun r => decide (AtBar c b r)) (rs := runs t) (i := i) (by have := h.pass; unfold FA4Causal.pass at this; omega)
    have hA : AtBar c b r := by simpa using hA
    obtain ⟨r2, hr2, hA2, -⟩ := h.at_
    obtain ⟨st0, m0, a0, n0, l0⟩ := id hA
    obtain ⟨k0, hk0⟩ := List.mem_iff_getElem?.1 m0
    obtain ⟨j0, hj0⟩ := List.mem_iff_getElem?.1 n0
    obtain ⟨e0, he0⟩ := V.back h.ev (i' := i') (k'' := k0) (j := j0) (.inl hlt) (z := .acc a0) (by simp [ownAt, hr, hk0, hj0])
    obtain ⟨-, w, ⟨rest, u', v, -, -, ho⟩, hw⟩ := U.uses t i' r h.blk hr ⟨_, _, _, he0, .inl ⟨a0, rfl, _, l0, by simp⟩⟩ hA
    cases w with
    | false => exact (hw rfl i r2 hlt hr2 ⟨_, _, _, h.ev, rA⟩ hA2).elim
    | true =>
      obtain ⟨q, hq⟩ := V.back h.ev (i' := i') (k'' := rest.length + 1) (j := 0) (y := _) (.inl hlt) (z := waitEv c b u' v) (by simp [ownAt, hr, ho]; rfl)
      refine ⟨q, ⟨t, i', rest.length, u', h.blk, ⟨r, hr, hA, by rw [ho]; simp; rfl⟩, ?_, v, hq⟩, V.before_po hq h.ev (.inl hlt)⟩
      have := h.pass; unfold FA4Causal.pass at *; omega

/-- **Who is past a wait of the barrier comes after each thread's arrival in that round.** -/
theorem gate (U : Uses H runs c b n n') {t : Thread k} (hc : t.1.val = c) (hr : (runs t)[i]? = some r) {u v : Val} (hs : r.own[j]? = some [arrEv c b n n' u]) (hq : H.ev e = .own t (t, i) (j + 1) (waitEv c b u v))
    {t' : Thread k} (hc' : t'.1.val = c) (hn : t'.2.val < n') : ∃ (i' j' : Nat) (r' : Rec) (u' : Val) (a : E), (runs t')[i']? = some r' ∧ AtBar c b r' ∧ pass c b (runs t') i' = pass c b (runs t) i ∧ H.ev a = .own t' (t', i') j' (arrEv c b n n' u') ∧ H.Before a e ∧ H.BasePath a e := by
  have W : (gatePlan H runs c b n n').wait () (pass c b (runs t) i + 1) e := ⟨t, i, j, u, hc, ⟨r, hr, ⟨_, List.mem_of_getElem? hs, _, .head _, .head _⟩, hs⟩, rfl, v, hq⟩
  obtain ⟨a, ⟨t2, i', j', u', h, h1, -⟩, hb, hS⟩ := (((V.gate_rules U).good V.ha e).wait W).reached (pass c b (runs t) i) (by omega) t'.2.val hn
  obtain rfl : t2 = t' := Prod.ext (Fin.ext (h.blk.trans hc'.symm)) (Fin.ext h1)
  obtain ⟨r', hr', hA, -⟩ := h.at_
  refine ⟨i', j', r', u', a, hr', hA, h.pass, h.ev, hb, ?_⟩
  have ca := V.cta_own h.ev; have cq := V.cta_own hq
  refine (hS (.of_acc h.ev hq (.inr ⟨?_, ?_⟩))).2.base (not_restrictedFence_acc h.ev) (not_restrictedFence_acc hq)
  · simp [ScopeIncludes, scope?, acc?, h.ev, arrEv, Op.scope?, ca, cq, hc, hc']
  · simp [ScopeIncludes, scope?, acc?, hq, waitEv, Op.scope?, ca, cq, hc, hc']
end View
end Lachesis.FA4Causal

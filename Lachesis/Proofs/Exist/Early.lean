import Proofs.Exist.Theorem

/-!
# A store issued early never stops a safe program of one launch

ptxas may issue a plain store before a relaxed wait it stands after (T1201). A hang (`Exec.HangAt`) counts nothing past
a wait as done, so it does not see such a store. This module shows that it need not, at the states a program reaches
step by step (`Cut`: records taken one after another, each read taking the last write).

- `Ranked.race`: what touches a plain store's bytes before its thread gets there races with it, where nothing between
  takes in what others did.
- `runs_on`: a safe program runs on from any such state until every thread has exited.
- `early_untouched`: so in a step the threads can take there, nothing another thread does before the store touches the
  store's bytes.
- `goes_on_early`: and there is a step to take, the same with the store done first or in its place.

A store that is made only for some value of what its thread still waits for is not `Early`, and no compiler issues it: a
hang that counted it would be none (`litmus/queries/poll-then-store-by-later-load-clean`). Open: a state reached only by
relaxed accesses taking effect out of order, from which `Exist` does not run on.
-/

set_option linter.dupNamespace false

namespace Lachesis.Ranked.Ranked

open Lachesis.Exec

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {rk : E → Nat}

/-- An event through which its thread takes in what others did: an acquire, a completion wait or `tcgen05`'s
after-fence. -/
def _root_.Lachesis.Exec.TakesIn (G : Exec I E) (s : E) : Prop :=
  G.acq s ∨ (∃ a, G.CompletedBy a s) ∨ G.tcAfterFence s

/-- `w` is a plain store, and from rank `n` on its thread, up to it, takes nothing in and reads none of its bytes. No
allocation of Tensor Memory touches them. -/
structure _root_.Lachesis.Exec.Bare (G : Exec I E) (rk : E → Nat) (n : Nat) (w : E) : Prop where
  store : ∃ t r k fp v, G.ev w = .own t r k (.acc ⟨fp,.write .weak v⟩)
  quiet : ∀ s, G.po s w → n < rk s → ¬G.TakesIn s
  blind : ∀ s l, G.po s w → n < rk s → G.Reads s → G.In s l → ¬G.In w l
  cells : ∀ s l b k, G.upd? s = some (.alloc b k) → G.In s l → ¬G.In w l

variable (h : Ranked G rk) {e w : E} (tr : ∀ a b c, G.po a b → G.po b c → G.po a c)

theorem _root_.Lachesis.Exec.TrackedByArm.waits {a j s : E} {c : AsyncOp} (h : G.TrackedByArm a j c s) :
    (∃ t r k d, G.ev s = .own t r k (.asyncWait d)) ∨ ∃ i b, G.ev s = .unit i b := by
  unfold TrackedByArm at h
  split at h <;> first | exact .inl ⟨_,_,_,_,‹_›⟩ | exact .inr ⟨_,_,‹_›⟩ | exact h.elim

theorem _root_.Lachesis.Exec.Bare.end_ {n} (b : G.Bare rk n w) : ¬G.TakesIn w ∧ G.issueOf w = none := by
  obtain ⟨t,r,k,fp,v,hw⟩ := b.store
  have no : G.issueOf w = none := by simp [issueOf,hw]
  refine ⟨?_,no⟩
  rintro (a | ⟨a,-,⟨⟨i,-,hi⟩,-⟩ | ⟨j,c,-,ht⟩⟩ | f)
  · simp [acq,acc?,hw,Op.mapR,Op.acq] at a
  · rw [no] at hi; cases hi
  · rcases ht.waits with ⟨_,_,_,_,he⟩ | ⟨_,_,he⟩ <;> rw [hw] at he <;> cases he
  · simp [tcAfterFence,hw] at f

section
variable {n : Nat} (b : G.Bare rk n w)
include h b

/-- A step of causality into the thread's stretch before `w` is program order. -/
theorem into {x u v : E} (hc : G.Carries x u v) (hn : n < rk v) (hv : v = w ∨ G.po v w) : G.po u v := by
  have free : ¬G.TakesIn v := hv.elim (fun q => q ▸ b.end_.1) (b.quiet v · hn)
  have own : G.issueOf v = none := hv.elim (fun q => q ▸ b.end_.2) fun ⟨_,_,_,_,_,_,_,hv,_⟩ => by simp [issueOf,hv]
  rcases hc with hc | ⟨hs,-⟩ | ⟨⟨-,ha,-⟩,-⟩ | ⟨i,j,_,_,-,⟨hj,-⟩,-⟩ | ⟨hi,-⟩ | hg
  · exact hc.1
  · rcases hs.1 with hs | ⟨_,_,-,-,ha⟩
    · obtain ⟨_,⟨t,r,k,s,hv⟩,_⟩ := (h.sc _ _).1 hs
      exact (free (.inl (by simp [acq,hv]))).elim
    · exact (free (.inl ha.2.1)).elim
  · exact (free (.inr (.inr ha))).elim
  · rw [own] at hj; cases hj
  · rw [own] at hi; cases hi
  · exact (no_start _ _ hg).elim

include tr

theorem back {x s y : E} (hs : G.Along x s y) (hn : n < rk s) (hy : y = w ∨ G.po y w) : s = w ∨ G.po s w := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact hy
  | head hc _ ih =>
    have lt := hn.trans (h.carries hc)
    have hv := ih lt
    have hp := h.into b hc lt hv
    exact .inr (hv.elim (fun q => q ▸ hp) (tr _ _ _ hp))

/-- Nothing outside the thread reaches the stretch. -/
theorem not_base {y : E} (hr : n ≤ rk e) (hy : y = w ∨ G.po y w) (apart : e ≠ w ∧ ¬G.po e w)
    (nj : ∀ s, ¬G.Joins e s) : ¬G.BaseCause e y := by
  rintro ⟨s,ha,hs⟩
  have none {v} (hv : v = w ∨ G.po v w) (hp : G.po e v) : False :=
    apart.2 (hv.elim (fun q => q ▸ hp) (tr _ _ _ hp))
  cases ha with
  | refl =>
    rcases Relation.ReflTransGen.cases_head hs with rfl | ⟨v,hc,hs⟩
    · exact hy.elim apart.1 apart.2
    · have lt := lt_of_le_of_lt hr (h.carries hc)
      have hv := h.back tr b hs lt hy
      exact none hv (h.into b hc lt hv)
  | single ha =>
    have lt := lt_of_le_of_lt hr (h.aloneBefore ha)
    have hv := h.back tr b hs lt hy
    rcases ha with ha | ha | ⟨-,ha⟩ | ha
    · exact hv.elim (fun q => b.end_.1 (q ▸ .inr (.inl ⟨_,ha⟩))) fun hp => b.quiet _ hp lt (.inr (.inl ⟨_,ha⟩))
    · exact nj _ ha
    · exact none hv ha
    · exact (no_grid _ _ ha).elim

theorem not_proxy (hr : n ≤ rk e) (apart : e ≠ w ∧ ¬G.po e w) (nj : ∀ s, ¬G.Joins e s) : ¬G.ProxyPreserved e w := by
  have base {y} (hy : y = w ∨ G.po y w) := h.not_base tr b (y := y) hr hy apart nj
  rintro ⟨-,⟨hb,-⟩ | ⟨f,hb,-,hs⟩⟩
  · exact base (.inl rfl) hb
  · have across {z} (h : G.Across e w f z) : G.Along e f z := h.elim (·.2) fun ⟨_,_,h1,h2⟩ => h1.trans h2
    have hs : G.Along e f w := hs.elim (across ·.2) fun ⟨_,_,_,h1,h2,h3⟩ => ((across h1).trans h2).trans h3
    rcases h.reach hb with rfl | lt
    · exact base (.inl rfl) ⟨e,.refl,hs⟩
    · exact base (h.back tr b hs (lt_of_le_of_lt hr lt) (.inl rfl)) hb

/-- **What touches a plain store's bytes before its thread gets there races with it.** -/
theorem race {l : I.Loc} (hr : n ≤ rk e) (lt : rk e < rk w) (hm : G.IsMemOp e) (hi : ¬G.IsInit e)
    (hel : G.In e l) (hwl : G.In w l) (apart : ¬G.SameThread e w) (same : ¬G.SameWrite w e) : G.Race := by
  obtain ⟨t,r,k,fp,v,hw⟩ := b.store
  have wr : G.Writes w := by simp [Writes,acc?,hw,Op.mapR,Op.writes]
  have po_same {a b} (hp : G.po a b) : G.SameThread a b := by
    obtain ⟨t,r,r',k,k',x,y,ha,hb,-⟩ := hp; exact ⟨_,_,_,_,_,_,_,ha,hb⟩
  have join {z : E} (hz : G.In z l) (s) : ¬G.Joins z s := by
    rintro ⟨ha,-⟩
    cases hu : G.upd? z with
    | none => simp [hu] at ha
    | some u =>
      cases u <;> simp [hu] at ha
      exact b.cells z l _ _ hu hz hwl
  have ne : e ≠ w := fun q => absurd lt (q ▸ lt_irrefl _)
  refine ⟨l,w,e,wr,hm,(fun ⟨_,_,h⟩ => by simp [hw] at h),hi,hwl,hel,
    (fun ⟨i,h,_⟩ => by simp [b.end_.2] at h),?_,fun hc => absurd (h.cause hc) (Nat.lt_asymm lt),?_,same⟩
  · rintro (⟨hs | ⟨hs,-⟩,-⟩ | ⟨ho,-⟩)
    · obtain ⟨_,_,_,_,_,_,_,h1,h2⟩ := hs; exact apart ⟨_,_,_,_,_,_,_,h2,h1⟩
    · simp [ScopeIncludes,scope?,acc?,hw,Op.mapR,Op.scope?] at hs
    · simp [obj,acc?,hw,Op.mapR,Op.obj] at ho
  rintro (hp | ⟨z,ho,hp⟩ | hv | ⟨-,-,i,hj,-⟩)
  · exact h.not_proxy tr b hr ⟨ne,fun q => apart (po_same q)⟩ (join hel) hp
  · -- `z` reads `e`'s bytes, `l` among them
    have hop {a b : E} (hrf : ∃ l, G.rf a l b) (hs : G.AtomicWith a b) : G.SameFp a b ∧ G.Reads b := by
      obtain ⟨m,hrf⟩ := hrf
      obtain ⟨h1,h2,-⟩ := h.rf_wf _ _ _ hrf
      exact ⟨hs.elim (fun hs => (hs.2.2 (.inr h1) (.inl h2)).1) (·.2.2),h2⟩
    have chain {R : E → E → Prop} (hR : ∀ a b, R a b → G.SameFp a b ∧ G.Reads b) {a b : E}
        (hc : Relation.TransGen R a b) : G.SameFp a b ∧ G.Reads b := by
      induction hc with
      | single h => exact hR _ _ h
      | tail _ h ih => exact ⟨fun m => (ih.1 m).trans ((hR _ _ h).1 m),(hR _ _ h).2⟩
    have hz : G.SameFp e z ∧ G.Reads z := ho.elim (chain fun _ _ h => hop h.1.1 (.inl h.2))
      fun h => chain (fun _ _ h => hop h.1.1 h.2) h.1
    have hzl : G.In z l := (hz.1 l).1 hel
    have lz := lt_of_le_of_lt hr (h.obs ho)
    by_cases hpo : G.po z w
    · exact b.blind z l hpo lz hz.2 hzl hwl
    · exact h.not_proxy tr b lz.le ⟨hp.1,hpo⟩ (join hzl) hp
  · exact (not_visible _ _ hv).elim
  · rw [b.end_.2] at hj; cases hj

end

end Lachesis.Ranked.Ranked

namespace Lachesis.Exist

set_option linter.unusedSectionVars false

open Lachesis.Real Lachesis.Exec
open Realizable (Answers byRank closed)

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R} {a : Cut P}

/-! ## Running on from a cut -/

/-- `p` runs on from `a`: each thread from its state there, what it adds coming after all of `a`. -/
structure Continues (a p : Prefix P) : Prop where
  runs : ∀ t, ∃ rs, p.rs t = a.rs t ++ rs ∧ Run (P.env t) (a.s t) rs (p.s t)
  old : ∀ t i k j, i < (a.rs t).length → p.key t i k j = a.key t i k j
  new : ∀ t i k j, (a.rs t).length ≤ i → (p.rs t)[i]?.isSome → a.nextKey ≤ p.key t i k j
  next : a.nextKey ≤ p.nextKey

theorem Prefix.top (p : Prefix P) (t : Th) {i k j : Nat} (hi : i < M p.rs) (hk : k < M p.rs) (hj : j < M p.rs) :
    p.key t i k j < p.nextKey := by
  let F (t : Th) (x : Fin (M p.rs) × Fin (M p.rs) × Fin (M p.rs)) := p.key t x.1 x.2.1 x.2.2
  have h1 := Finset.single_le_sum (f := F t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i,hi⟩,⟨k,hk⟩,⟨j,hj⟩))
  have h2 := Finset.single_le_sum (f := fun u => ∑ x, F u x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  exact lt_of_le_of_lt (h1.trans h2) (by unfold Prefix.nextKey; rw [Nat.add_comm]; exact Nat.lt_succ_self _)

theorem Continues.refl (a : Prefix P) : Continues a a :=
  ⟨fun _ => ⟨[],(List.append_nil _).symm,rfl⟩,fun _ _ _ _ _ => rfl,
    (fun t i _ _ h hs => by simp [List.getElem?_eq_none h] at hs),le_rfl⟩

theorem Continues.le {a p : Prefix P} (h : Continues a p) (t : Th) : (a.rs t).length ≤ (p.rs t).length := by
  obtain ⟨rs,hr,_⟩ := h.runs t
  rw [hr,List.length_append]; exact Nat.le_add_right _ _

theorem Continues.wave {a : Prefix P} {b : Cut P} (h : Continues a b.toPrefix) (w : Wave b) :
    Continues a w.extended := by
  refine ⟨fun t => ?_,fun t i k j hi => ?_,fun t i k j hi hs => ?_,?_⟩
  · obtain ⟨rs,hr,run⟩ := h.runs t
    change ∃ qs, w.rs t = _ ∧ Run _ _ qs (w.state t)
    by_cases ht : t ∈ w.group
    · exact ⟨rs ++ [w.recOf t],by simp [Wave.rs,ht,hr],by
        rw [Wave.state,ite_eq_left ht]; exact run.snoc (w.on t ht).valid⟩
    · exact ⟨rs,by simp [Wave.rs,ht,hr],by rw [Wave.state,ite_eq_right ht]; exact run⟩
  · have := lt_of_lt_of_le hi (h.le t)
    exact (w.old t i k j this).trans (h.old t i k j hi)
  · change a.nextKey ≤ w.key t i k j
    by_cases hb : i < (b.rs t).length
    · rw [w.old t i k j hb]
      exact h.new t i k j hi (by rw [List.getElem?_eq_getElem hb]; rfl)
    · exact h.next.trans (by simp only [Wave.key,hb,ite_false]; exact Nat.le_add_right _ _)
  · rcases isEmpty_or_nonempty Th with e | ⟨⟨t⟩⟩
    · simp [Prefix.nextKey]
    have lt : (b.rs t).length < M w.extended.rs :=
      lt_of_le_of_lt (w.prefixes t).length_le (len_lt (runs := w.extended.rs) t)
    have pos : 0 < M w.extended.rs := lt_of_le_of_lt (Nat.zero_le _) lt
    refine (h.next.trans ?_).trans (w.extended.top t lt pos pos).le
    change b.nextKey ≤ w.key t _ 0 0
    rw [w.stamp]
    exact Nat.le_add_right _ _

/-- **A safe program runs on from any cut to the end**, step by step. -/
theorem runs_on (safe : P.Safe) (maps : PlacedMaps P) (a : Cut P) :
    ∃ p : Prefix P, Continues a.toPrefix p ∧ Answers p.full ∧ ∀ t, Exited (P.env t) (p.s t) := by
  have keep : Invariant (P := P) (Continues a.toPrefix) := {
    single := fun b hb _ _ _ line off _ _ hv =>
      let ⟨w,ne,whole⟩ := ordinary b.fit b line off hv
      ⟨w,ne,whole,hb.wave w⟩
    group := fun _ hb _ w => hb.wave w }
  obtain ⟨s,hq,last⟩ := keep.maximal maps (.whole a.toPrefix ⟨a.ok,fun _ _ => ⟨a,rfl⟩⟩) (.refl _) safe.parts.1 (stopCut_bound safe)
  exact ⟨s.prefix,hq,(StopCut.outcome safe.parts.1 last (protection_of_safe safe s.prefix)).resolve_right safe.2⟩

/-! ## A store issued early -/

/-- Event `x` lets a plain store to `fp` after it go first, as ptxas may (T1201): no fence, completion wait or acquiring
access, and no read of the store's bytes. -/
def LetsPass (fp : List L) : Ev L → Prop
  | .acc a => a.op.acq = false ∧ (a.op.reads → ∀ l ∈ a.fp, l ∉ fp)
  | .fence _ | .asyncWait _ => False
  | _ => True

/-- From state `s`, thread `t` stores `v` to `fp` with a plain store however it runs on without a line that fails, whatever
its waits and loads return, and nothing before the store holds it. So compiled code may issue the store at `s`. -/
def Early (P : Prog Th Cta Clu L R) (t : Th) (s : TState R) (fp : List L) (v : Nat) : Prop :=
  ∀ rs z, Run (P.env t) s rs z → (∀ r ∈ rs, r.fails = false) → Exited (P.env t) z →
    ∃ i k j, ownAt (fun _ : Unit => rs) () i k j = some (.acc ⟨fp,.write .weak v⟩) ∧
      ∀ i' k' j' x, (i' < i ∨ i' = i ∧ k' < k) → ownAt (fun _ : Unit => rs) () i' k' j' = some x → LetsPass fp x

/-- No allocator instruction updates a byte of `fp`. -/
def Data (P : Prog Th Cta Clu L R) (fp : List L) : Prop :=
  ∀ u s r z, Valid (P.env u) s r z →
    (∀ ls o b k c v, Ev.acc ⟨ls,.rmw o (.alloc b k) c v⟩ ∈ r.own.flatten → ∀ l ∈ ls, l ∉ fp) ∧
    ∀ ls o b k c v, (⟨ls,.rmw o (.alloc b k) c v⟩ : Access L Nat .unit) ∈ r.unit.flatten → ∀ l ∈ ls, l ∉ fp

/-- In the step `w`, stage `n` of `u`'s record comes before the store of `v` to `fp`: `t` makes the store later, in no
record of this step or at a later stage of the step. -/
def Before (w : Wave a) (u : Th) (n : Nat) (t : Th) (fp : List L) (v : Nat) : Prop :=
  t ∈ w.group → ∀ k row, (w.recOf t).own[k]? = some row → Ev.acc ⟨fp,.write .weak v⟩ ∈ row →
    Timeline.stamp w.xs u n < Timeline.stamp w.xs t k

/-- **Nobody touches a store issued early before it is made.** `a` is a state the program reaches step by step. Thread
`t`'s plain store of `v` to `fp` may be issued there, before what `t` waits for. Then whatever threads do next, alone or
together (`w`), no access of another thread that comes before the store touches a byte of `fp`, unless it writes the
same number to the same bytes: the store and the access would race. -/
theorem early_untouched (safe : P.Safe) (maps : PlacedMaps P) {a : Cut P} {w : Wave a} (whole : Whole w.extended) {t : Th}
    {fp : List L} {v : Nat} (st : Early P t (a.s t) fp v) (data : Data P fp) {u : Th} (ne : u ≠ t)
    (hu : u ∈ w.group) {n : Nat} (first : Before w u n t fp v) {es : List (Effect L)}
    (hes : (stages (w.recOf u))[n]? = some es) {x : Effect L} (hx : x ∈ es) {l : L} (hl : l ∈ x.fp) (hf : l ∈ fp) :
    x.rv = none ∧ x.fp = fp ∧ x.wv = some (.num v) := by
  classical
  obtain ⟨b,hb⟩ := whole.resume (protection_of_safe safe _ whole.ok) (maps.placed _ whole.ok)
  obtain ⟨p,cont,ok,ends⟩ := runs_on safe maps b
  rw [hb] at cont
  -- the store in the run on
  obtain ⟨rs,hrs,run,past⟩ : ∃ rs, p.rs t = a.rs t ++ rs ∧ Run (P.env t) (a.s t) rs (p.s t) ∧ ∀ i k j,
      ownAt (fun _ : Unit => rs) () i k j = some (.acc ⟨fp,.write .weak v⟩) →
        (w.rs t).length ≤ (a.rs t).length + i ∨ i = 0 ∧ t ∈ w.group ∧
          Timeline.stamp w.xs u n < Timeline.stamp w.xs t k := by
    obtain ⟨rs,hrs,run⟩ := cont.runs t
    change p.rs t = w.rs t ++ rs at hrs
    change Run _ (w.state t) rs _ at run
    by_cases ht : t ∈ w.group
    · rw [Wave.state,ite_eq_left ht] at run
      refine ⟨w.recOf t :: rs,by simp [hrs,Wave.rs,ht],⟨_,(w.on t ht).valid,run⟩,fun i k j h => ?_⟩
      rcases i with _ | i
      · simp only [ownAt,List.getElem?_cons_zero,Option.bind_some,Option.bind_eq_some_iff] at h
        obtain ⟨row,hrow,h⟩ := h
        exact .inr ⟨rfl,ht,first ht k row hrow (List.mem_of_getElem? h)⟩
      · left; simp only [Wave.rs,ht,ite_true,List.length_append,List.length_singleton]; omega
    · rw [Wave.state,ite_eq_right ht] at run
      exact ⟨rs,by rw [hrs,Wave.rs,ite_eq_right ht],run,fun i _ _ _ => by
        rw [Wave.rs,ite_eq_right ht]; exact .inl (Nat.le_add_right _ _)⟩
  obtain ⟨i,k,j,hst,free⟩ := st rs _ run (fun r hr => Bool.eq_false_iff.2 fun hf =>
    safe.parts.1 (p.undefined ok (t := t) (by rw [hrs]; exact List.mem_append_right _ hr) hf)) (ends t)
  have at_ (i k j) : ownAt p.rs t ((a.rs t).length + i) k j = ownAt (fun _ : Unit => rs) () i k j := by
    simp only [ownAt,hrs,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  have hw := (at_ i k j).trans hst
  let G := byRank p.full p.rank
  let W : Node p.rs := ⟨.own t ((a.rs t).length + i) k j,Option.isSome_iff_exists.mpr ⟨_,hw⟩⟩
  have evW : G.ev W = .own t (t,(a.rs t).length + i) k (.acc ⟨fp,.write .weak v⟩) :=
    Real.ev_own (P := P) (ρ := p.rank) W.2 hw
  have seq := p.serial ok
  have ranked := seq.ranked fun _ l _ _ _ => let ⟨a,ha⟩ := Gen.inits (G := G) p.executes l; ⟨a,Gen.of_init ha⟩
  have adm : G.Admitted := ranked.admitted
  have tr : ∀ a b c, G.po a b → G.po b c → G.po a c :=
    fun _ _ _ => (Prog.Executes.upTo (G := G) p.executes).po_trans
  -- the access in the run on
  have rsu : (p.rs u)[(a.rs u).length]? = some (w.recOf u) := by
    obtain ⟨qs,hq,_⟩ := cont.runs u
    change p.rs u = w.rs u ++ qs at hq
    have h := w.next hu
    rw [hq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
    exact h
  have ltu : (a.rs u).length < (w.rs u).length := (List.getElem?_eq_some_iff.mp (w.next hu)).1
  have access {q : Perf} {R' : Type} (read : R' → Val) (c : Access L R' q) :
      (effect read c).rv ≠ none ∨ (effect read c).wv ≠ none := by
    obtain ⟨_,op⟩ := c
    cases op <;> simp [effect,Op.rv?,Op.writes]
  have key (n m) : p.key u (a.rs u).length n m = a.nextKey + Timeline.stamp w.xs u n :=
    (cont.old u _ _ _ ltu).trans (w.stamp u n m)
  have parts : (n = 0 ∧ x ∈ (w.recOf u).unit.flatMap unitSteps) ∨
      ∃ row, (w.recOf u).own[n]? = some row ∧ x ∈ row.filterMap ownStep := by
    unfold stages at hes
    split at hes
    · simp at hes
    · rename_i row rows eq
      rcases n with _ | n
      · obtain rfl := Option.some.inj hes
        exact (List.mem_append.mp hx).imp (⟨rfl,·⟩) fun h => ⟨row,by simp [eq],h⟩
      · simp only [List.getElem?_cons_succ,List.getElem?_map,Option.map_eq_some_iff] at hes
        obtain ⟨row',hrow,rfl⟩ := hes
        exact .inr ⟨row',by simpa [eq] using hrow,hx⟩
  have found : ∃ e : Node p.rs, Matches p.full e x ∧ thd e.1 = some u ∧ keyOf p.key e.1 < w.extended.nextKey ∧
      keyOf p.key e.1 = a.nextKey + Timeline.stamp w.xs u n ∧ (x.rv ≠ none ∨ x.wv ≠ none) := by
    rcases parts with ⟨rfl,h⟩ | ⟨row,hn,h⟩
    · obtain ⟨bs,hbs,h⟩ := List.mem_flatMap.mp h
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp hbs
      obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp (mem_byTier.mp hc)
      have hg : unitAt p.rs u (a.rs u).length n m = some c := by simp [unitAt,rsu,hn,hm]
      have hg' : unitAt w.extended.rs u (a.rs u).length n m = some c := by
        change unitAt w.rs _ _ _ _ = _; simp [unitAt,w.next hu,hn,hm]
      refine ⟨⟨.unit u (a.rs u).length n m,Option.isSome_iff_exists.mpr ⟨_,hg⟩⟩,p.unit_matches rfl rsu hn hm,rfl,?_,
        key _ _,access _ _⟩
      have := w.extended.key_lt (n := .unit u (a.rs u).length n m) (Option.isSome_iff_exists.mpr ⟨_,hg'⟩)
      simpa only [keyOf,cont.old u _ _ _ ltu] using this
    · obtain ⟨y,hy,he⟩ := List.mem_filterMap.mp h
      obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp hy
      obtain ⟨c,rfl⟩ : ∃ c, y = .acc c := by cases y <;> simp [ownStep] at he ⊢
      obtain rfl : effect Empty.elim c = x := by simpa [ownStep] using he
      have hg : ownAt p.rs u (a.rs u).length n m = some (.acc c) := by simp only [ownAt,rsu,Option.bind_some,hn,hm]
      have hg' : ownAt w.extended.rs u (a.rs u).length n m = some (.acc c) := by
        change ownAt w.rs _ _ _ _ = _; simp only [ownAt,w.next hu,Option.bind_some,hn,hm]
      refine ⟨⟨.own u (a.rs u).length n m,Option.isSome_iff_exists.mpr ⟨_,hg⟩⟩,p.thread_matches rfl hg,rfl,?_,
        key _ _,access _ _⟩
      have := w.extended.key_lt (n := .own u (a.rs u).length n m) (Option.isSome_iff_exists.mpr ⟨_,hg'⟩)
      simpa only [keyOf,cont.old u _ _ _ ltu] using this
  obtain ⟨e,me,the,ke,eq,some_⟩ := found
  have ge : a.nextKey ≤ keyOf p.key e.1 := eq ▸ Nat.le_add_right _ _
  -- the store comes after it
  have after : p.rank e < p.rank W := by
    refine keyRank_key e.2 W.2 (by simp [W]) ?_
    rcases past i k j hst with le | ⟨rfl,ht,lt⟩
    swap
    · change _ < p.key t _ k j
      rw [cont.old t _ k j (by
        change _ < (w.rs t).length; simp only [Wave.rs,ht,ite_true,List.length_append,List.length_singleton]; omega)]
      change _ < w.key t _ k j
      rw [Nat.add_zero,w.stamp,eq]
      omega
    refine lt_of_lt_of_le ke (cont.new t _ k j le ?_)
    have hy := hw
    simp only [ownAt,Option.bind_eq_some_iff] at hy
    obtain ⟨_,hy,_⟩ := hy
    rw [hy]; rfl
  have before {z : Node p.rs} (hz : G.po z W) (lt : p.rank e < p.rank z) :
      ∃ i' k' j' y, z.1 = .own t ((a.rs t).length + i') k' j' ∧ G.ev z = .own t (t,(a.rs t).length + i') k' y ∧
        LetsPass fp y := by
    have hz' : (X P p.rs p.rank).po z W := hz
    obtain ⟨t',i₁,k₁,j₁,i₂,k₂,j₂,h1,h2,ord⟩ := po_pos hz'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Name.own.inj (show Name.own t ((a.rs t).length + i) k j = _ from h2)
    have hg : Good p.rs (.own t i₁ k₁ j₁) := h1 ▸ z.2
    obtain rfl : z = ⟨_,hg⟩ := Subtype.ext h1
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hg
    have ge' : (a.rs t).length ≤ i₁ := by
      by_contra lt'
      have hi : i₁ < (a.rs t).length := not_le.mp lt'
      refine absurd lt (Nat.lt_asymm (keyRank_key hg e.2 (fun l h => by rw [h] at the; cases the) ?_))
      refine lt_of_lt_of_le ?_ ge
      rw [keyOf,cont.old t _ _ _ (lt_of_lt_of_le hi (w.prefixes t).length_le)]
      change w.key t i₁ k₁ j₁ < _
      rw [w.old _ _ _ _ hi]
      refine a.key_lt (n := .own t i₁ k₁ j₁) (Option.isSome_iff_exists.mpr ⟨y,?_⟩)
      rw [← hy]
      simp only [ownAt,hrs,List.getElem?_append_left hi]
    obtain ⟨i',rfl⟩ := Nat.exists_eq_add_of_le ge'
    refine ⟨i',k₁,j₁,y,rfl,Real.ev_own (P := P) (ρ := p.rank) hg hy,free i' k₁ j₁ y (by omega) ((at_ _ _ _).symm.trans hy)⟩
  have bare : G.Bare p.rank (p.rank e) W := by
    refine ⟨⟨_,_,_,_,_,evW⟩,fun z hz lt => ?_,fun z m hz lt hr hm hm' => ?_,fun z m b k hz hm hm' => ?_⟩
    · obtain ⟨i',k',j',y,_,ev,pass⟩ := before hz lt
      rintro (h | ⟨c,-,⟨⟨n,-,hn⟩,-⟩ | ⟨n,d,-,ht⟩⟩ | h)
      · cases y with
        | acc c => simp [Exec.acq,Exec.acc?,ev,pass.1] at h
        | fence | asyncWait => exact pass
        | _ => simp [Exec.acq,Exec.acc?,ev] at h
      · simp [Exec.issueOf,ev] at hn
      · rcases ht.waits with ⟨_,_,_,_,he⟩ | ⟨_,_,he⟩ <;> rw [ev] at he <;> cases he
        exact pass
      · simp only [Exec.tcAfterFence,ev] at h
        cases y <;> simp_all [LetsPass]
    · obtain ⟨i',k',j',y,_,ev,pass⟩ := before hz lt
      cases y with
      | acc c =>
        exact pass.2 (by simpa [Exec.Reads,Exec.acc?,ev] using hr) m (by simpa [Exec.In,Exec.fp,ev,Ev.fp] using hm)
          (by simpa [Exec.In,Exec.fp,evW,Ev.fp] using hm')
      | _ => simp [Exec.Reads,Exec.acc?,ev] at hr
    · have hf : m ∈ fp := by simpa [Exec.In,Exec.fp,evW,Ev.fp] using hm'
      obtain ⟨n,hg⟩ := z
      cases n with
      | init n =>
        have : G.ev ⟨.init n,hg⟩ = .init n (P.init n) := rfl
        simp [Exec.upd?,Exec.acc?,this] at hz
      | own t' i' k' j' =>
        obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hg
        have ev : G.ev ⟨_,hg⟩ = _ := Real.ev_own (P := P) (ρ := p.rank) hg hy
        simp only [ownAt,Option.bind_eq_some_iff] at hy
        obtain ⟨r,hr,row,hrow,hy⟩ := hy
        obtain ⟨_,_,hv⟩ := Realizable.run_valid (p.run t') (List.mem_of_getElem? hr)
        have mem := List.mem_flatten.mpr ⟨row,List.mem_of_getElem? hrow,List.mem_of_getElem? hy⟩
        cases y with
        | acc c =>
          obtain ⟨ls,op⟩ := c
          cases op <;> simp [Exec.upd?,Exec.acc?,ev,Op.mapR] at hz
          subst hz
          exact (data _ _ _ _ hv).1 _ _ _ _ _ _ mem m (by simpa [Exec.In,Exec.fp,ev,Ev.fp] using hm) hf
        | _ => simp [Exec.upd?,Exec.acc?,ev] at hz
      | unit t' i' k' j' =>
        obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hg
        have ev : G.ev ⟨_,hg⟩ = _ := Real.ev_unit (P := P) (ρ := p.rank) hg hy
        simp only [unitAt,Option.bind_eq_some_iff] at hy
        obtain ⟨r,hr,row,hrow,hy⟩ := hy
        obtain ⟨_,_,hv⟩ := Realizable.run_valid (p.run t') (List.mem_of_getElem? hr)
        have mem := List.mem_flatten.mpr ⟨row,List.mem_of_getElem? hrow,List.mem_of_getElem? hy⟩
        obtain ⟨ls,op⟩ := y
        cases op <;> simp [Exec.upd?,Exec.acc?,ev,Op.mapR] at hz
        subst hz
        exact (data _ _ _ _ hv).2 _ _ _ _ _ _ mem m (by simpa [Exec.In,Exec.fp,ev] using hm) hf
  by_contra no
  have race : G.Race := by
    refine ranked.race tr bare le_rfl after (l := l) ?_ ?_ ?_ ?_ ?_ ?_
    · rcases some_ with h | h
      · obtain ⟨v',h⟩ := Option.ne_none_iff_exists'.mp h
        exact .inl ((me.read _).mp h).1
      · obtain ⟨v',h⟩ := Option.ne_none_iff_exists'.mp h
        exact .inr ((me.write _).mp h).1
    · intro h
      obtain ⟨m,hm⟩ := Real.On.isInit (P := P) (ι := fun e : Node p.rs => e) (σ := p.rank) h
      have hm : e.1 = .init m := congrArg Subtype.val hm
      rw [hm] at the
      cases the
    · change l ∈ p.full.fp e
      rwa [me.fp]
    · change l ∈ G.fp W
      rwa [show G.fp W = fp by simp [Exec.fp,evW,Ev.fp]]
    · rintro ⟨t',r,k₁,x₁,r',k₂,y,h1,h2⟩
      rw [evW] at h2
      obtain ⟨rfl,-⟩ := Event.own.inj h2
      obtain ⟨n,hg⟩ := e
      cases n with
      | init => cases the
      | own t₁ i₁ k₁ j₁ =>
        obtain ⟨y',hy⟩ := Option.isSome_iff_exists.mp hg
        have h1 := (Real.ev_own (P := P) (ρ := p.rank) hg hy).symm.trans h1
        obtain ⟨rfl,-⟩ := Event.own.inj h1
        cases the
        exact ne rfl
      | unit t₁ i₁ k₁ j₁ =>
        obtain ⟨y',hy⟩ := Option.isSome_iff_exists.mp hg
        have h1 := (Real.ev_unit (P := P) (ρ := p.rank) hg hy).symm.trans h1
        cases h1
    · rintro ⟨-,⟨wr,nr⟩,hfp,hwv,-⟩
      have hfW : G.fp W = fp := by simp [Exec.fp,evW,Ev.fp]
      have hvW : G.wv W = .num v := by simp [Exec.wv,Exec.acc?,evW,Op.mapR]
      refine no ⟨?_,?_,(me.write _).mpr ⟨wr,hwv.symm.trans hvW⟩⟩
      · by_contra h
        obtain ⟨v',h⟩ := Option.ne_none_iff_exists'.mp h
        exact nr ((me.read _).mp h).1
      · exact me.fp.symm.trans (hfp.symm.trans hfW)
  obtain ⟨n,bound⟩ := safe.1
  exact (bound p.rs p.runs.issued _ G p.executes adm).2.1 (.inl race)

/-- **A safe program always goes on**: at a state it reaches step by step, unless every thread has exited, some threads
can take their next records. -/
theorem goes_on (safe : P.Safe) (a : Cut P) (live : ∃ t, ¬Exited (P.env t) (a.s t)) : Grows a := by
  classical
  by_contra no
  have choices := fun u => a.enabled a.ok safe.parts.1 (t := u)
  have active : ∀ u g i, (P.env u).code[(a.s u).pc]? = some (g,i) →
      g.eval (P.env u) (a.s u) = some true ∧ independent i = false := by
    intro u g i line
    obtain ⟨r,z,hv⟩ := choices u (by unfold Exited; rw [line]; simp)
    have notOrd : ¬(g.eval (P.env u) (a.s u) = some false ∨ independent i) :=
      fun h => no (ordinary a.fit a line h hv)
    unfold Valid at hv
    rw [line] at hv
    rcases post_of_step hv with ⟨on_,_⟩ | ⟨off,_⟩
    · exact ⟨on_,Bool.eq_false_iff.mpr fun h => notOrd (.inr h)⟩
    · exact (notOrd (.inl off)).elim
  rcases waiting a.fit a no choices active live with ⟨w,ok,_,_,hr,hf⟩ | ⟨w,stalls⟩
  · exact safe.parts.1 (w.extended.undefined ok hr hf)
  · have done := stalls.joint
    obtain ⟨hang,out⟩ := w.extended.at_stops w.stop done.ok done.pending done.each
    exact safe.2 ⟨_,w.extended.runs.2,_,w.extended.full,_,_,w.extended.executes,hang,done.quiet safe.parts.1,fun t =>
      ⟨_,w.extended.run t,fun h => .inl (out t h).no_valid⟩⟩

/-- **Stores issued early never stop a safe program.** At any state it reaches step by step, whatever plain stores its
threads may issue early there, some threads can take their next records, and before such a store is made no access of
another thread touches a byte of it but to write the same number. So with those stores done first the same step is
there: what comes before a store finds other bytes as they were, and what comes after it finds the store either way. -/
theorem goes_on_early (safe : P.Safe) (maps : PlacedMaps P) (a : Cut P) (live : ∃ t, ¬Exited (P.env t) (a.s t)) :
    ∃ w : Wave a, w.group.Nonempty ∧ Whole w.extended ∧ ∀ t fp v, Early P t (a.s t) fp v → Data P fp →
      ∀ u ∈ w.group, u ≠ t → ∀ n es, (stages (w.recOf u))[n]? = some es → Before w u n t fp v →
        ∀ x ∈ es, ∀ l ∈ x.fp, l ∈ fp → x.rv = none ∧ x.fp = fp ∧ x.wv = some (.num v) :=
  let ⟨w,some_,whole⟩ := goes_on safe a live
  ⟨w,some_,whole,fun _ _ _ st data _ hu ne _ _ hes first _ hx _ hl hf =>
    early_untouched safe maps whole st data ne hu first hes hx hl hf⟩

#print axioms runs_on
#print axioms early_untouched
#print axioms goes_on_early

end Lachesis.Exist

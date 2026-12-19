import Proofs.Kit.FaultReach

/-!
# What can pass a failed instruction

Work in the strongly connected component of the first failed position. A meeting
can link two records. In its absence each jump between threads needs a byte. If
every incoming read holds each outgoing write in its own record or a later one,
a trip round the failure must include two different reads whose sources need not
have preceded them. One such read would be reading a write that follows it in
execution precedence, contrary to No Thin Air (`Exec.Admitted.time`). An RMW handing on its own result
requires no time edge between the read and its own update.
-/

namespace Lachesis.Prog

open Relation

set_option linter.unusedSectionVars false

variable {Th Cta Clu L R E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] [DecidableEq R]
  {P : Prog Th Cta Clu L R} {rs : Th → List (StepOut L)} {G : Exec (ids Th Cta Clu L) E}
  {name : E → Name Th L} {p : Th × Nat}

/-- The records in a circuit through `p`. -/
def Around (rs : Th → List (StepOut L)) (G : Exec (ids Th Cta Clu L) E)
    (name : E → Name Th L) (p a : Th × Nat) : Prop :=
  TransGen (Needs rs G name) p a ∧ TransGen (Needs rs G name) a p

/-- A write and a read linked by reads-from between records inside the component. -/
def Transfer (rs : Th → List (StepOut L)) (G : Exec (ids Th Cta Clu L) E)
    (name : E → Name Th L) (p : Th × Nat) (w r : E) (a b : Th × Nat) : Prop :=
  (∃ l, G.rf w l r) ∧ (name w).record = some a ∧ (name r).record = some b ∧
    Around rs G name p a ∧ Around rs G name p b ∧ a ≠ b

/-- The source of this read need not have preceded it in execution time. -/
def UnorderedSource (rs : Th → List (StepOut L)) (G : Exec (ids Th Cta Clu L) E)
    (name : E → Name Th L) (p : Th × Nat) (r : E) : Prop :=
  G.obj r = false ∧ G.blocks r = false ∧ ∃ w a b, Transfer rs G name p w r a b ∧ ¬G.Before w r

private theorem not_init (hn : ∀ e, P.evAt rs (name e) = some ((G.ev e).mapE name)) {w : E} {a}
    (hw : (name w).record = some a) : ¬G.IsInit w := by
  rintro ⟨l,v,he⟩
  have hx := hn w
  rw [he] at hx
  cases eq : name w <;> rw [eq] at hw hx <;> try contradiction
  all_goals simp [evAt,Event.mapE,Option.map_eq_some_iff,Option.bind_eq_some_iff] at hx

private theorem Transfer.unordered {w r : E} {a b} (h : Transfer rs G name p w r a b) (ne : ¬G.Before w r) :
    UnorderedSource rs G name p r := by
  have no : ¬(G.obj r ∨ G.blocks r) := fun how => ne (.single (.inr ⟨how,h.1⟩))
  exact ⟨Bool.eq_false_iff.mpr (not_or.mp no).1,Bool.eq_false_iff.mpr (not_or.mp no).2,w,a,b,h,ne⟩

/-- Either a meeting links distinct records in the component, a read fails to hold
a distinct publication of the same or a later record, or two reads in it do not
wait for their sources. This is about the issued execution. -/
def Feedback (rs : Th → List (StepOut L)) (G : Exec (ids Th Cta Clu L) E)
    (name : E → Name Th L) (p : Th × Nat) : Prop :=
  (∃ a b, Around rs G name p a ∧ Around rs G name p b ∧ a ≠ b ∧ Contributes rs a b) ∨
  (∃ w r w' r' a b c d, Transfer rs G name p w r a b ∧ Transfer rs G name p w' r' c d ∧
    b.1 = c.1 ∧ b.2 ≤ c.2 ∧ r ≠ w' ∧ ¬G.Before r w') ∨
  ∃ r r', r ≠ r' ∧ UnorderedSource rs G name p r ∧ UnorderedSource rs G name p r'

theorem feedback (ha : G.Admitted) (hn : ∀ e, P.evAt rs (name e) = some ((G.ev e).mapE name))
    (loop : TransGen (Needs rs G name) p p) :
    Feedback rs G name p := by
  classical
  by_contra fail
  let link := Needs rs G name
  let here := Around rs G name p
  let byte := Transfer rs G name p
  have cases {x y} (hx : here x) (hy : here y) (e : link x y) :
      x.1 = y.1 ∧ x.2 < y.2 ∨ ∃ w r, byte w r x y := by
    rcases e with ⟨t,lt⟩|⟨ne,⟨w,l,r,rf,nw,nr⟩|mt⟩
    · exact .inl ⟨t,lt⟩
    · exact .inr ⟨w,r,⟨l,rf⟩,nw,nr,hx,hy,ne⟩
    exact (fail (.inl ⟨x,y,hx,hy,ne,mt⟩)).elim
  have starts {x} (path : TransGen link p x) (back : TransGen link x p) :
      (p.1 = x.1 ∧ p.2 < x.2) ∨ ∃ w r a b, byte w r a b := by
    induction path with
    | single e =>
      rcases cases ⟨loop,loop⟩ ⟨.single e,back⟩ e with ord|⟨w,r,h⟩
      · exact .inl ord
      exact .inr ⟨w,r,_,_,h⟩
    | @tail x y path e ih =>
      have inX : here x := ⟨path,.head e back⟩
      rcases cases inX ⟨.tail path e,back⟩ e with ⟨t,le⟩|⟨w,r,h⟩
      · exact (ih inX.2).imp_left fun q => ⟨q.1.trans t,q.2.trans le⟩
      exact .inr ⟨w,r,x,y,h⟩
  have beginAt : ∃ w r a b, byte w r a b ∧
      ∀ w' r' c d, byte w' r' c d → r' ≠ r → G.Before w' r' := by
    by_cases slow : ∃ w r a b, byte w r a b ∧ ¬G.Before w r
    · obtain ⟨w,r,a,b,h,un⟩ := slow
      refine ⟨w,r,a,b,h,fun w' r' c d next ne => ?_⟩
      by_contra early
      exact fail (.inr (.inr ⟨r',r,ne,Transfer.unordered next early,Transfer.unordered h un⟩))
    obtain ⟨w,r,a,b,h⟩ := (starts loop loop).resolve_left fun z => lt_irrefl _ z.2
    exact ⟨w,r,a,b,h,fun w' r' c d next _ => Classical.byContradiction fun ne => slow ⟨w',r',c,d,next,ne⟩⟩
  obtain ⟨w,r,a,b,h,hold⟩ := beginAt
  have inA := h.2.2.2.1
  have inB := h.2.2.2.2.1
  let seen := fun x : Th × Nat => ∃ u i c d, byte u i c d ∧
    d.1 = x.1 ∧ d.2 ≤ x.2 ∧ (r = i ∨ G.Before r i)
  have reaches {x u i c d} (sx : seen x) (f : byte u i c d) (eq : x = c) : r = u ∨ G.Before r u := by
    subst x
    obtain ⟨v,j,e,z,g,t,le,prior⟩ := sx
    have ord : j = u ∨ G.Before j u := by
      by_cases e' : j = u
      · exact .inl e'
      exact .inr (Classical.byContradiction fun no => fail (.inr (.inl ⟨v,j,u,i,e,z,c,d,g,f,t,le,e',no⟩)))
    rcases prior with rfl|prior
    · exact ord
    exact .inr (ord.elim (fun eq => eq ▸ prior) (fun next => prior.trans next))
  have init : seen b := ⟨w,r,a,b,h,rfl,le_rfl,.inl rfl⟩
  have step {x y} (hx : here x) (hy : here y) (e : link x y) (sx : seen x) : seen y := by
    rcases cases hx hy e with ⟨t,le⟩|⟨u,i,f⟩
    · obtain ⟨v,j,c,d,g,t',le',prior⟩ := sx
      exact ⟨v,j,c,d,g,t'.trans t,le'.trans le.le,prior⟩
    refine ⟨u,i,x,y,f,rfl,le_rfl,?_⟩
    by_cases eq : i = r
    · exact .inl eq.symm
    have hi := hold u i x y f eq
    rcases reaches sx f rfl with rfl|prior
    · exact .inr hi
    exact .inr (prior.trans hi)
  have travel {z} (path : TransGen link b z) (back : TransGen link z p) : seen z := by
    induction path with
    | single e => exact step inB ⟨.tail inB.1 e,back⟩ e init
    | @tail x y path e ih =>
      have px : TransGen link p x := inB.1.trans path
      exact step ⟨px,.head e back⟩ ⟨.tail px e,back⟩ e (ih (.head e back))
  have atA := travel (inB.2.trans inA.1) inA.2
  obtain ⟨l,rf⟩ := h.1
  have ni := not_init hn h.2.2.1
  rcases reaches atA h rfl with rfl|before
  · exact ha.rf_self rf ni
  exact ha.time.2 _ _ _ rf before

#print axioms feedback

/-- Apply an ordinary proof and rule out just these forms of feedback at a first failure.
The read and publication facts are needed only on the issued execution, in the component
of the crossing. No assumption about the number of reads in the rest of the launch. -/
theorem no_undefined_of_no_feedback [Finite Th] (old : ¬P.OrdinaryFailure)
    (safe : ∀ issued, (∀ u, Later (P.env u) (P.env u).start (issued u)) → P.Met issued → P.Scheduled issued →
      ∀ (E : Type) (G : Exec (ids Th Cta Clu L) E), P.Executes issued G → G.Admitted →
      ∀ name : E → Name Th L, Function.Injective name →
      (∀ e, P.evAt issued (name e) = some ((G.ev e).mapE name)) →
      ∀ t pre s tail, issued t = pre ++ tail → Run (P.env t) (P.env t).start pre s → NoStep (P.env t) s →
        Later (P.env t) s tail → tail ≠ [] → ¬Feedback issued G name (t,pre.length)) : ¬P.Undefined := by
  intro h
  obtain ⟨issued,hl,hm,hs,E,G,hx,ha,name,inj,hn,t,pre,s,tail,he,hr,hf,hy,ne,loop⟩ :=
    h.ordinary_or_cycle.resolve_left old
  exact safe issued hl hm hs E G hx ha name inj hn t pre s tail he hr hf hy ne (feedback ha hn loop)

#print axioms no_undefined_of_no_feedback

end Lachesis.Prog

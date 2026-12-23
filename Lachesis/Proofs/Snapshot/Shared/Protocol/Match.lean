import Proofs.Snapshot.Shared.Protocol.Batch

import Proofs.Snapshot.Shared.Protocol.Word

/-!
## Recovering a prefix from the execution

At a payment, look at the actual source of the update. The visit
cannot be in its prefix yet. If a previous batch were missing, its
guard would have returned without all its contributors. These two
bounds identify the batch. Then a single insertion computes the new
state and the next prefix, independently of the order of arrivals.
-/

namespace Lachesis.Protocol

variable {I : Ids} [I.One] {E R W A : Type} {G : Exec I E} {T : Trace W R E}
  {w : W} {a e x y z q r : E} {i : R} {n m : Nat} {s : Finset R}
  {l : I.Loc}

theorem Batch.update_object (b : Batch A) (c : Counter) (n : Nat) (j : A) :
    (b.update c n j).obj := by cases c <;> rfl

namespace Trace

theorem Post.edit (h : T.Post w n i a) : T.Edit w a := ⟨n, i, h⟩

theorem Post.unique (h : T.Post w n i a) (g : T.Post w n i e) : a = e :=
  T.unique h.2 g.2

theorem Prefix.obj (h : T.Prefix G w x n s) : (G.wv x).obj := by
  rw [h.value]
  exact Batch.state_obj _ _ _ _

/-- Any complete initial segment fits under the number of laps of a
prefix. Otherwise its incomplete batch would already be complete. -/
theorem Prefix.bound (h : T.Prefix G w x m s)
    (filled : ∀ k < n, ∀ j ∈ (T.batch w k).due, ∃ e, T.Post w k j e ∧ (e = x ∨ G.co e x)) :
    n ≤ m := by
  by_contra! gt
  apply h.proper.2
  intro i hi
  exact (((h.receipt m i hi).mp (filled m gt i hi)).resolve_left (Nat.lt_irrefl m)).2

namespace Projects

variable (p : T.Projects G) (ad : G.Admitted)

include p in
theorem edits {e : E} (he : T.Edit w e) : G.Reads e ∧ G.Writes e ∧ G.obj e := by
  obtain ⟨_, _, h⟩ := he
  have u := update_facts (p.payment h) (Batch.update_object _ _ _ _)
  exact ⟨u.1, u.2.1, u.2.2.1⟩

include p in
theorem finite_edits (w : W) : Set.Finite {e | T.Edit w e} :=
  p.finite.subset fun _ he => ⟨w, .inl he⟩

include p ad in
theorem asks (h : T.Ask w n q) : G.Reads q ∧ ¬G.Writes q ∧ G.obj q := by
  have op := p.operand h
  have result : ∃ c, Success G q c ∧ c.obj := by
    unfold Operand at op
    split at op
    · exact ⟨_, op.1, rfl⟩
    · obtain ⟨_,_,_,_,_,_,hw⟩ := op
      exact ⟨_,hw,rfl⟩
  obtain ⟨_,hs,ho⟩ := result
  have u := hs.answer ad ho
  exact ⟨u.1,u.2.1,u.2.2.1⟩

include p in
theorem empty (w : W) (n : Nat) : (∅ : Finset R) ⊂ (T.batch w n).due := by
  refine ⟨Finset.empty_subset _,fun sub => ?_⟩
  have eq := Finset.Subset.antisymm sub (Finset.empty_subset _)
  have gt := (p.valid w n).positive
  simp [Batch.arrivals, eq] at gt

include p ad in
theorem seed (O : Object G z (T.Edit w)) (start : G.wv z = (T.batch w 0).state (T.kind w) 0 ∅) :
    T.Prefix G w z 0 ∅ := by
  refine ⟨p.empty _ _,start,?_⟩
  intro k j hj
  constructor
  · rintro ⟨a,ha,g⟩
    exact (O.not_before_seed ad p.edits ha.edit g).elim
  · simp

include p ad in
theorem progress (O : Object G z (T.Edit w)) (hr : G.obj r) (bytes : G.SameFp r z)
    (rf : G.rf x l r) (h : T.Prefix G w x m s) : T.Delivered G w m r := by
  intro k hk i hi
  obtain ⟨e,he,le⟩ := (h.receipt k i hi).mpr (.inl hk)
  exact ⟨e,he,O.through ad p.edits (p.finite_edits w) hr bytes rf he.edit le⟩

include p ad in
/-- At an update all earlier payments must occur in the source's
prefix, even if the issuer has insufficient scope to synchronize. -/
theorem covered (O : Object G z (T.Edit w)) (ha : T.Edit w a) (rf : G.rf x l a)
    (hy : T.Edit w y) (before : G.Before y a) : y = x ∨ G.co y x := by
  have co := O.ordered ad p.edits (p.finite_edits w) hy ha before
  exact O.bound ad p.edits (p.edits ha).2.2 (O.exactBytes _ ha) rf hy
    (fun eq => time_irrefl ad _ (eq ▸ before)) (.inl (.inr (.inl co)))

include p ad in
theorem locate (O : Object G z (T.Edit w)) (post : T.Post w n i a) (rf : G.rf x l a)
    (h : T.Prefix G w x m s)
    (earlier : ∀ {u k q}, T.Ask u k q → G.Before q a → T.Delivered G u k q) :
    m = n ∧ i ∉ s := by
  have later : ¬(n < m ∨ n = m ∧ i ∈ s) := by
    intro claimed
    obtain ⟨b,hb,le⟩ := (h.receipt n i post.1).mpr claimed
    obtain rfl := hb.unique post
    exact time_irrefl ad _ (O.through ad p.edits (p.finite_edits w) (p.edits hb.edit).2.2
      (O.exactBytes _ hb.edit) rf hb.edit le).before
  have lo : n ≤ m := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ k =>
      obtain ⟨q,hq,before⟩ := (p.reuse post).release earlier
      apply h.bound
      intro r hr j hj
      obtain ⟨b,hb,path⟩ := earlier hq before r hr j hj
      exact ⟨b,hb,p.covered ad O post.edit rf hb.edit (path.before.trans before)⟩
  have eq := le_antisymm lo (le_of_not_gt (fun lt => later (.inl lt)))
  exact ⟨eq.symm, fun hi => later (.inr ⟨eq,hi⟩)⟩

include p ad in
private theorem insert_receipt [DecidableEq R] (O : Object G z (T.Edit w))
    (post : T.Post w n i a) (rf : G.rf x l a) (h : T.Prefix G w x n s)
    (k : Nat) (j : R) (hj : j ∈ (T.batch w k).due) :
    ((∃ e, T.Post w k j e ∧ (e = a ∨ G.co e a)) ↔ k < n ∨ k = n ∧ j ∈ insert i s) := by
  constructor
  · rintro ⟨e,he,rfl | co⟩
    · obtain ⟨rfl,rfl⟩ := p.label he post
      exact .inr ⟨rfl, Finset.mem_insert_self _ _⟩
    have le := p.covered ad O post.edit rf he.edit (O.earlier ad p.edits he.edit post.edit co
      (p.finite_edits w)).before
    exact ((h.receipt k j hj).mp ⟨e,he,le⟩).imp_right fun he =>
      ⟨he.1, Finset.mem_insert_of_mem he.2⟩
  · intro old
    by_cases same : k = n ∧ j = i
    · obtain ⟨rfl, rfl⟩ := same
      exact ⟨_,post,.inl rfl⟩
    have prior := old.imp_right fun e => And.intro e.1 ((Finset.mem_insert.mp e.2).resolve_left
      fun v => same ⟨e.1,v⟩)
    obtain ⟨e,he,le⟩ := (h.receipt k j hj).mpr prior
    have co := ad.rmwAfterSource _ _ _ rf (p.edits post.edit).2.1
    refine ⟨e,he,.inr ?_⟩
    rcases le with rfl | le
    · exact co
    · exact ad.wf.co_trans _ _ _ le co (O.overlap (O.exactBytes _ he.edit) (O.exactBytes _ post.edit))

include p ad in
theorem advance (O : Object G z (T.Edit w)) (post : T.Post w n i a) (rf : G.rf x l a)
    (h : T.Prefix G w x n s) (new : i ∉ s) :
    G.rv a = (T.batch w n).state (T.kind w) n s ∧
    (((T.batch w n).update (T.kind w) n i).eval (G.rv a)).isSome ∧
    ∃ r t, T.Prefix G w a r t := by
  classical
  have rv := (O.value ad p.edits (p.edits post.edit).2.2 (O.exactBytes _ post.edit) rf h.obj).trans h.value
  have pay := (p.valid w n).pay (T.batch w (n+1)) h.proper.1 post.1 new
  have wv := (update_facts (p.payment post) (Batch.update_object _ _ _ _)).2.2.2
  rw [rv, pay, Option.getD_some] at wv
  refine ⟨rv, by rw [rv,pay]; rfl, ?_⟩
  have recp := p.insert_receipt ad O post rf h
  split at wv
  next eq =>
    refine ⟨n+1,∅,p.empty _ _,wv,?_⟩
    intro k j hj
    rw [recp k j hj,eq]
    by_cases e : k = n
    · subst k
      simp [hj]
    simp only [e, false_and, or_false, Finset.notMem_empty, and_false]
    omega
  next ne =>
    refine ⟨n,insert i s,⟨Finset.insert_subset post.1 h.proper.1,?_⟩,wv,recp⟩
    exact fun sub => ne (Finset.Subset.antisymm (Finset.insert_subset post.1 h.proper.1) sub)

end Projects
end Trace
end Lachesis.Protocol

/-!
## Matching waits to payments

Induct over the projected events in execution precedence. At a wait,
older tests in the same role may be nonblocking. We use a second
induction, on its visit count, to recover the lower bound on phase
from their program order alone. No order on another word is inferred
from an unsuccessful test.
-/

namespace Lachesis.Protocol.Trace

variable {I : Ids} [I.One] {E R W : Type} {G : Exec I E} {T : Trace W R E}
  {w : W} {a e x y z q r : E} {i : R} {n m : Nat} {s : Finset R}
  {l : I.Loc}

namespace Projects

variable (p : T.Projects G) (ad : G.Admitted)
  (O : Object G z (T.Edit w))
  (start : G.wv z = (T.batch w 0).state (T.kind w) 0 ∅)
  (testBytes : ∀ k b, T.Ask w k b → G.SameFp b z)

private theorem across (ad : G.Admitted) {a b c : E} (le : a = b ∨ G.co a b)
    (le' : b = c ∨ G.co b c) (ov : G.Overlap a c) : a = c ∨ G.co a c := by
  rcases le with rfl | h
  · exact le'
  rcases le' with rfl | h'
  · exact .inr h
  exact .inr (ad.wf.co_trans _ _ _ h h' ov)

private theorem parity {k : MbCount} (ans : (Cond.parity (n % 2 == 0)).eval (G.rv q) = some true)
    (rv : G.rv q = (T.batch w m).state (.mbar k) m s) : n % 2 = m % 2 := by
  rw [rv] at ans
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with e | e <;>
    simp [Batch.state,Cond.eval,e] at ans <;> omega

include p ad O start testBytes in
private theorem count {k : MbCount} (kind : T.kind w = .mbar k)
    (ask : T.Ask w n q) (rf : G.rf x l q) (h : T.Prefix G w x m s)
    (past : ∀ y, T.Edit w y → (y = x ∨ G.co y x) → ∃ d t, T.Prefix G w y d t) : n ≤ m := by
  induction n using Nat.strong_induction_on generalizing q x l m s with
  | ind n ih =>
    have op := p.operand ask
    rw [Operand,kind] at op
    obtain ⟨read,nw,obj,yes⟩ := op.1.answer ad rfl
    have bq := testBytes _ _ ask
    have rv := (O.value ad p.edits obj bq rf h.obj).trans h.value
    rw [kind] at rv
    have equal := parity yes rv
    match n with
    | 0 | 1 => omega
    | d+2 =>
      obtain ⟨u,hu,po⟩ := op.2 d rfl
      obtain ⟨ru,_,ou⟩ := p.asks ad hu
      have bu := testBytes _ _ hu
      obtain ⟨y,j,src,hy⟩ := O.source ad ou ru bu
      rcases hy with rfl | edit
      · have init := p.seed ad O start
        have small := ih (d+1) (by omega) hu src init
          (fun _ he le => (O.not_before_seed ad p.edits he le).elim)
        omega
      have ne : q ≠ y := fun eq => nw (eq.symm ▸ (p.edits edit).2.1)
      have le := O.bound ad p.edits obj bq rf edit ne
        (.inr (.inr ⟨u,ou,bu,.inl ⟨j,src⟩,po⟩))
      have toX : ∀ b, T.Edit w b → (b = y ∨ G.co b y) → b = x ∨ G.co b x := by
        intro b eb by'
        have bx : G.SameFp x z := by
          rcases O.source_kind ad obj bq rf with rfl | ex
          · exact fun _ => Iff.rfl
          · exact O.exactBytes _ ex
        exact across ad by' le (O.overlap (O.exactBytes _ eb) bx)
      obtain ⟨r,t,prior⟩ := past y edit le
      have low := ih (d+1) (by omega) hu src prior fun b eb g => past b eb (toX _ eb g)
      have high : r ≤ m := by
        apply h.bound
        intro j hj i hi
        obtain ⟨b,hb,step⟩ := (prior.receipt j i hi).mpr (.inl hj)
        exact ⟨b,hb,toX _ hb.edit step⟩
      omega

private structure Checked (T : Trace W R E) (G : Exec I E) (e : E) : Prop where
  history : ∀ {w}, T.Edit w e → ∃ n paid, T.Prefix G w e n paid
  post : ∀ {w n i}, T.Post w n i e →
    ∃ paid ⊂ (T.batch w n).due, i ∉ paid ∧
      G.rv e = (T.batch w n).state (T.kind w) n paid ∧
      (((T.batch w n).update (T.kind w) n i).eval (G.rv e)).isSome
  ask : ∀ {w n}, T.Ask w n e → n ≤ (G.rv e).phase ∧ T.Delivered G w (G.rv e).phase e

private def Earlier (T : Trace W R E) (G : Exec I E) (a : E) : Prop :=
  ∀ e, (∃ w, T.On w e) → G.Before e a → Checked T G e

private theorem Earlier.ready (ih : Earlier T G a) {u k b} (ask : T.Ask u k b) (lt : G.Before b a) :
    T.Delivered G u k b := by
  obtain ⟨bound,all⟩ := (ih _ ⟨u,.inr ⟨_,ask⟩⟩ lt).ask ask
  exact fun r hr => all r (lt_of_lt_of_le hr bound)

include p ad O start in
private theorem from_source (ih : Earlier T G a) (obj : G.obj a) (bytes : G.SameFp a z)
    (read : G.Reads a) : ∃ x l m s, G.rf x l a ∧ T.Prefix G w x m s := by
  obtain ⟨x,l,rf,src⟩ := O.source ad obj read bytes
  refine ⟨x,l,?_⟩
  rcases src with rfl | hx
  · exact ⟨_,_,rf,p.seed ad O start⟩
  have before : G.Before x a := .single (.inr (.inr ⟨l,rf⟩))
  obtain ⟨m,s,snap⟩ := (ih _ ⟨w,.inl hx⟩ before).history hx
  exact ⟨m,s,rf,snap⟩

include p ad in
private theorem check_post (ih : Earlier T G a) (post : T.Post w n i a) :
    (∃ paid ⊂ (T.batch w n).due, i ∉ paid ∧
      G.rv a = (T.batch w n).state (T.kind w) n paid ∧
      (((T.batch w n).update (T.kind w) n i).eval (G.rv a)).isSome) ∧
    ∃ m s, T.Prefix G w a m s := by
  obtain ⟨z,O,start,_⟩ := p.object w ⟨a,.inl post.edit⟩
  obtain ⟨read,_,obj⟩ := p.edits post.edit
  obtain ⟨x,l,m,s,rf,snap⟩ := p.from_source ad O start ih obj (O.exactBytes _ post.edit) read
  obtain ⟨rfl,new⟩ := p.locate ad O post rf snap ih.ready
  obtain ⟨rv,ok,advanced⟩ := p.advance ad O post rf snap new
  exact ⟨⟨s,snap.proper,new,rv,ok⟩,advanced⟩

include p ad in
private theorem check_ask (ih : Earlier T G q) (ask : T.Ask w n q) :
    n ≤ (G.rv q).phase ∧ T.Delivered G w (G.rv q).phase q := by
  obtain ⟨z,O,start,tests⟩ := p.object w ⟨q,.inr ⟨_,ask⟩⟩
  obtain ⟨read,nw,obj⟩ := p.asks ad ask
  have bq := tests _ _ ask
  obtain ⟨x,l,m,s,rf,snap⟩ := p.from_source ad O start ih obj bq read
  have rv := (O.value ad p.edits obj bq rf snap.obj).trans snap.value
  rw [rv, Batch.state_phase]
  refine ⟨?_,p.progress ad O obj bq rf snap⟩
  have earlier : ∀ y, T.Edit w y → (y = x ∨ G.co y x) → Checked T G y :=
    fun y hy le => ih y ⟨w,.inl hy⟩ (O.through ad p.edits (p.finite_edits w) obj bq rf hy le).before
  cases kind : T.kind w with
  | mbar k =>
    exact p.count ad O start tests kind ask rf snap fun y hy le => (earlier y hy le).history hy
  | named f =>
    have op := p.operand ask
    rw [Operand,kind] at op
    obtain ⟨d,i,a,rfl,post,po,success⟩ := op
    have ne : q ≠ a := fun h => nw (h.symm ▸ (p.edits post.edit).2.1)
    have le := O.bound ad p.edits obj bq rf post.edit ne (.inr (.inl po))
    obtain ⟨t,_,_,eq,_⟩ := (earlier _ post.edit le).post post
    have ok := (success.answer ad rfl).2.2.2
    rw [rv,eq,Batch.state_phase,kind] at ok
    simpa [Batch.state, Cond.eval, BarState.phase] using ok

include p ad in
private theorem checked (onWord : T.On w e) : Checked T G e := by
  refine (time_wf ad p.finite).induction (P := Checked T G) (x := e) ⟨w,onWord⟩ ?_
  intro a _ ih
  refine ⟨?_,fun post => (p.check_post ad ih post).1, fun ask => p.check_ask ad ih ask⟩
  rintro u ⟨_,_,post⟩
  exact (p.check_post ad ih post).2

private theorem answers {flag : Bool} (ad : G.Admitted) (success : Success G q (.parity flag)) :
    ∃ x ∈ G.acc? q, x.2.query ∧ x.2.answers := by
  obtain ⟨s,v,hw | ⟨hw,ok⟩⟩ := success
  · exact ⟨_,hw,rfl,ad.waitsSatisfied q _ hw rfl⟩
  · exact ⟨_,hw,rfl,by simp [Op.answers,ok]⟩

include p ad in
private theorem window (post : T.Post w (n+1) i a) (mb : G.mbUpdate a) : Window G a := by
  obtain ⟨z,O,_,tests⟩ := p.object w ⟨a,.inl post.edit⟩
  have next := p.checked ad (.inl post.edit)
  obtain ⟨_,_,_,rv,_⟩ := next.post post
  obtain ⟨q,ask,before⟩ := (p.reuse post).release (fun h _ k hk => by
    have prior := (p.checked ad (.inr ⟨_,h⟩)).ask h
    exact prior.2 k (lt_of_lt_of_le hk prior.1))
  obtain ⟨lo,all⟩ := (p.checked ad (.inr ⟨_,ask⟩)).ask ask
  have phase : (G.rv q).phase = n+1 := by
    refine le_antisymm (le_of_not_gt fun gt => ?_) lo
    obtain ⟨e,he,car⟩ := all _ gt i post.1
    obtain rfl := post.unique he
    exact time_irrefl ad _ (car.before.trans before)
  have bq := tests _ _ ask
  refine ⟨q,?_,Object.same bq (O.exactBytes _ post.edit), by rw [rv, Batch.state_phase,phase],
    .inr before, O.intact ad p.edits (p.asks ad ask).2.2 bq post.edit⟩
  have op := p.operand ask
  unfold Operand at op
  split at op
  · exact answers ad op.1
  next h =>
    have pay := p.payment post
    simp only [Exec.mbUpdate,pay,Batch.update,h] at mb
    simp at mb

include p ad in
/-- In every admitted execution, the projected payments determine
the observed phases, the successful queries' sources, and the return
that protects each reused word. No schedule of the participants or
bound on their loop counters enters this result. -/
theorem matched : T.Matched G where
  history h := (p.checked ad (.inl h)).history h
  atPost h := (p.checked ad (.inl h.edit)).post h
  acquired h := (p.checked ad (.inr ⟨_,h⟩)).ask h
  reopened h := p.window ad h

end Projects
end Lachesis.Protocol.Trace

import Kernels.FA4SplitContext.CombineSuffix

/-! # Every possible asynchronous source in the decoded continuation

The first three vectors are selected by the scheduler's count. Later
ones are selected by the warp's bound, even when the prefetch precedes
the check for a zero multiplier. The conclusion uses shape alone and
therefore also covers an instruction at the first unexpected reply.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

variable {L : Type} {P : List L → List L → Prop} {e : Env Reg L}
  {pc m n d k : Nat} {l r : List L} {x : Entry L} {src dst : Nat → List L}
  {B : Inputs L} {values : Nat → Nat} {test : Nat → Prop}

def Permitted (P : List L → List L → Prop) (x : Entry L) : Prop :=
  ∀ ⦃m r⦄, x.shape m r → r.unit ≠ [] → ∃ src dst v, r = copiedBytes src dst v ∧ P src dst

theorem perm_copy (h : P l r) : Permitted P (transfer pc l r) := by
  rintro _ _ ⟨v,rfl⟩ _
  exact ⟨_,_,v,rfl,h⟩

theorem perm_store : Permitted P (store pc l test) := by
  rintro _ _ ⟨_,_,rfl⟩ n
  exact (n rfl).elim

theorem perm_read : Permitted P (read pc l n) := by
  rintro _ _ ⟨_,rfl⟩ n
  exact (n rfl).elim

theorem perm_twins : Permitted P (twins pc l r n m) := by
  rintro _ _ ⟨_,_,rfl⟩ n
  exact (n rfl).elim

theorem perm_offered : Permitted P (offered e pc n values) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩ h <;> exact (h rfl).elim

theorem perm_exchange : Permitted P (exchange e pc values) := perm_offered

theorem perm_options : Permitted P (options e pc test values) := by
  rintro _ _ ⟨_,_,shape⟩
  exact perm_offered shape

theorem perm_barrier : Permitted P (barrier e pc) := by
  rintro _ _ ⟨_,_,_,_,rfl|⟨rfl,_⟩⟩ h <;> exact (h rfl).elim

theorem perm_commit : Permitted P (commit pc) := by
  rintro _ _ rfl h
  exact (h rfl).elim

theorem perm_drain : Permitted P (drain pc n) := by
  rintro _ _ rfl h
  exact (h rfl).elim

theorem perm_write : Permitted P (write pc l n) := by
  rintro _ _ rfl h
  exact (h rfl).elim

theorem perm_leader (yes : Permitted P x) : ∀ y ∈ leader k x, Permitted P y := by
  unfold leader
  split <;> simp [yes]

theorem perm_close : ∀ y ∈ closing B n l r, Permitted P y := by
  simp only [closing,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,perm_drain,true_and]
  constructor
  · rintro _ _ ⟨_,_,_,rfl⟩ h
    exact (h rfl).elim
  rintro _ _ rfl h
  exact (h rfl).elim

theorem perm_candidate (live : ∀ s < d, P (src s) (dst s)) :
    ∀ y ∈ candidate pc k d src dst, Permitted P y := by
  unfold candidate
  split
  · rename_i h
    simpa using (perm_copy (pc:=pc) (live _ h))
  simp

theorem perm_first (hd : 1 ≤ d) (live : ∀ s < d, P (src s) (dst s)) :
    ∀ y ∈ first_groups d src dst, Permitted P y := by
  simp only [first_groups,List.forall_mem_cons,List.forall_mem_append,
    perm_commit,perm_drain,perm_copy (live 0 hd),List.not_mem_nil,false_implies,implies_true,
    and_true,true_and]
  exact ⟨perm_candidate live,perm_candidate live⟩

theorem perm_body {j : Fin 5} (live : ∀ s < n, P (B.src s) (B.dst s)) :
    ∀ y ∈ body B j k n, Permitted P y := by
  simp only [body,List.forall_mem_cons,List.forall_mem_append,
    perm_read,perm_commit,perm_drain,true_and]
  refine ⟨perm_candidate live,?_⟩
  unfold consume
  split <;> simp [perm_twins]

theorem perm_pipeline (live : ∀ s < n, P (B.src s) (B.dst s)) :
    ∀ y ∈ pipeline B n, Permitted P y := by
  have first (len k : Nat) : ∀ y ∈ groups B n k len, Permitted P y := by
    induction len generalizing k with
    | zero => simp [groups]
    | succ len ih =>
      simp only [groups,quad,List.forall_mem_append]
      exact ⟨⟨perm_body live,perm_body live,perm_body live,perm_body live⟩,ih _⟩
  have rest (len k : Nat) : ∀ y ∈ singles B n k len, Permitted P y := by
    induction len generalizing k with
    | zero => simp [singles]
    | succ len ih =>
      simp only [singles,List.forall_mem_append]
      exact ⟨perm_body live,ih _⟩
  exact List.forall_mem_append.mpr ⟨first _ _,rest _ _⟩

variable {S : Launches} {c : Call} {t : S.Thread} {p : KLaunch} {b start : Nat}
  {Q : List (Option Nat × Loc) → List (Option Nat × Loc) → Prop}

theorem perm_reduction {h z : Nat} {v u : Nat → Nat → Nat} :
    ∀ y ∈ reduction t c p z h values v u, Permitted Q y := by
  simp only [reduction,peakRounds,integerRounds,sumRounds,List.forall_mem_cons,List.forall_mem_append,
    perm_exchange,perm_options,perm_read,perm_store,
    perm_barrier,List.not_mem_nil,false_implies,implies_true,and_true,true_and]
  exact ⟨perm_leader perm_write,perm_leader perm_store⟩

theorem perm_suffix (R : Replies) (hd : 1 ≤ d) (small : d ≤ 9)
    (log : t.2.2.val/8 < d → Q (log_source c p b t.2.2.val start)
      (localBytes t (4*slot t.2.2.val) 4))
    (vec : let u := start+t.2.2.val/32
      ∀ s < d, Q (vector_source c p (c.q b+u%c.nq b) (u/c.nq b) t.2.2.val s) (stage t s)) :
    ∀ y ∈ R.suffix c p t b d start, Permitted Q y := by
  let u := start+t.2.2.val/32
  have body' : ∀ s < R.trips d,
      Q ((R.loop c p t (c.q b+u%c.nq b) (u/c.nq b)).src s) (stage t s) :=
    fun s h => vec s (h.trans_le (R.trips_le small).1)
  simp only [Replies.suffix,beginning,Replies.ending,List.forall_mem_cons,List.forall_mem_append]
  refine ⟨⟨?_,perm_commit,perm_first hd vec⟩,perm_reduction,
    perm_pipeline (B:=R.loop c p t (c.q b+u%c.nq b) (u/c.nq b)) body',perm_close⟩
  unfold logs
  split
  · exact perm_copy (log ‹_›)
  exact perm_write

end Lachesis.FA4SplitContext.Combine

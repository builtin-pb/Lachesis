import Kernels.SparseAttention.SoftPeerFeed
import Kernels.SparseAttention.SoftPositions
import Kernels.SparseAttention.MeetHistory
import Proofs.Kit.LemSync

/-! # A shared store bracketed by two matching barrier phases

The first barrier publishes the store. At the next barrier the
reader has finished and the producer may reuse its bytes. The phases
need not be on the same barrier word. -/

namespace Lachesis.SparseAttention.Soft
open Front
variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {E : Type}
  {X : Exec (ids (Thread k) Nat Nat Loc) E} {s t : Thread k}
  {xs ys : List Tree.Item} {f g : Nat → Nat} {b : Bar} {i j pc pc' m n : Nat}

/-- Stage 2 is the named barrier's arrival, stage 3 its wait.
The first two stages implement the local warp rendezvous. -/
theorem Site.barrier (site : Site xs i m (Tree.bar s pc b .done))
    (placed : Tree.Positions (runs s) xs f) :
    ∃ u : Told,
      ownAt runs s (f i) 2 0 = some (.acc ⟨[.bar s.1 b.id],.rmw (.strong (.relaxed,.release) .cta)
        (.bar (b.count,none) 0 b.size 1) none (u.own 2)⟩) ∧
      ownAt runs s (f i) 3 0 = some (.acc ⟨[.bar s.1 b.id],.read (.strong .acquire .cta)
        (.wait (.past (u.own 2).phase)) (u.own 3)⟩) := by
  obtain ⟨x,hx,h,_⟩ := site
  have eq : x.recd = Tree.meetRecord s m pc b.id.val false (ArgOk b.id.val x.told.ins)
      (barEvs (.bar s.1 b.id) (b.count,none) 0 b.size 1 true (x.told.own 2) (x.told.own 3))
      true x.told := h.effect
  have good := h.good.1
  rw [eq] at good
  have event := (placed.hit hx).trans (congrArg some (eq.trans (Tree.meetRecord_ok good).2.2.2))
  refine ⟨x.told,?_⟩
  simp only [ownAt,event,Option.bind_some]
  exact ⟨rfl,rfl⟩

/-- The cross-thread premise at a matched pair of sites. -/
def Matched (X : Exec (ids (Thread k) Nat Nat Loc) E) (s t : Thread k) (i j : Nat) (b : Bar) : Prop :=
  ∀ a q u p v,
    X.ev a = .own s (s,i) 2 (.acc ⟨[.bar s.1 b.id],.rmw (.strong (.relaxed,.release) .cta)
      (.bar (b.count,none) 0 b.size 1) none u⟩) →
    X.ev q = .own t (t,j) 3 (.acc ⟨[.bar t.1 b.id],.read (.strong .acquire .cta)
      (.wait (.past p)) v⟩) → X.Sync a q

/-- The supplying thread is the sole writer of those bytes until
its next rendezvous. Earlier and later writes are allowed. -/
def Reuse (X : Exec (ids (Thread k) Nat Nat Loc) E) (s : Thread k) (i endAt : Nat) : Prop :=
  ∀ wr fp v, X.ev wr = .own s (s,i) 0 (.acc ⟨fp,.write .weak v⟩) →
    ∀ l ∈ X.fp wr, ∀ y, X.Writes y → X.In y l → ¬X.IsInit y → y ≠ wr →
      ∃ n ys value, X.ev y = .own s (s,n) 0 (.acc ⟨ys,.write .weak value⟩) ∧ (n < i ∨ endAt < n)

theorem Matched.cause (paired : Matched X s t (f i) (g j) b)
    (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (ps : Tree.Positions (runs s) xs f) (pt : Tree.Positions (runs t) ys g)
    (send : Site xs i m (Tree.bar s pc b .done)) (recv : Site ys j n (Tree.bar t pc' b .done))
    {a z : E} {p q : Nat} {ls lt : List Loc} {u v : Op Empty .thread}
    (left : X.ev a = .own s (s,p) 0 (.acc ⟨ls,u⟩))
    (right : X.ev z = .own t (t,q) 0 (.acc ⟨lt,v⟩))
    (before : p < f i) (after : g j < q)
    (plain : X.tcgen05 a = false) (plain' : X.tcgen05 z = false)
    (pa : X.proxy a = .generic) (pz : X.proxy z = .generic) : X.Cause a z := by
  obtain ⟨_,arrive,_⟩ := send.barrier ps
  obtain ⟨_,_,wait⟩ := recv.barrier pt
  obtain ⟨u,hu⟩ := exe.own_event arrive
  obtain ⟨v,hv⟩ := exe.own_event wait
  refine LemSync.sync_cause ha (exe.access_order left hu (.inl before) ?_ ?_)
    (paired u v _ _ _ hu hv) (Exec.not_restrictedFence_acc hu) (Exec.not_restrictedFence_acc hv)
    (exe.access_order hv right (.inl after) ?_ ?_) pa pz
  · rw [plain,Exec.tcgen05,hu]
  · rw [Exec.allocator,plain]; rfl
  · rw [plain',Exec.tcgen05,hv]
  · rw [Exec.allocator,Exec.tcgen05,hv]; rfl

end Lachesis.SparseAttention.Soft
#print axioms Lachesis.SparseAttention.Soft.Matched.cause

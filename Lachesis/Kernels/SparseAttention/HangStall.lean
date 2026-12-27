import Kernels.SparseAttention.HangPath
import Proofs.Kit.Warp.Idle
import Proofs.Kit.Warp.Answer

/-! # Where a launch that hangs would be stopped

Work in one CTA with an actual pending wait. No lane of that CTA
can have been cancelled. A lane with no wait therefore completed its
tree. All other lanes stop immediately before their waiting record. -/

namespace Lachesis.SparseAttention
open Front Exec

variable {k : KLaunch} {d : KDecoded}

structure Stall (k : KLaunch) (d : KDecoded) where
  setup : Setup k d
  runs : Thread k → List Rec
  E : Type
  G : Exec (ids (Thread k) Nat Nat Loc) E
  D : E → Prop
  X : Exec (ids (Thread k) Nat Nat Loc) {e // D e}
  issued : (k.prog d).Runs runs
  ex : (k.prog d).Executes runs G
  hang : G.HangAt D
  clean : ∀ e t q p, D e → G.ev e ≠ .own t q p .fail
  sub : G.RestrictsTo D X
  ok : X.Admitted
  blocked : ∀ b, G.WaitsAt D b → G.Blocked D X b
  ends : ∀ t, ∃ s, Run (env k d t) (env k d t).start (runs t) s ∧
    ((∀ e, G.thOf e = some t → D e) →
      (∀ r y, ¬Valid (env k d t) s r y) ∨ ∀ u : Thread k, u.1 = t.1 → runs u = [])

theorem Stall.of_hangs (h : Setup k d) (hangs : (k.prog d).Hangs) : Nonempty (Stall k d) := by
  obtain ⟨runs,hsched,E,G,D,_,he,hh,clean,hend⟩ := hangs
  replace hh := hh.whole
  have hr := Prog.Runs.of_post hsched hend
  obtain ⟨X,sub,ok,blocked⟩ := hh.2.2.2.2
  refine ⟨⟨h,runs,E,G,D,X,hr,he,hh,clean,sub,ok,fun b hb => blocked b hb trivial,fun t => ?_⟩⟩
  obtain ⟨s,run,fin⟩ := hend t
  refine ⟨s,run,fun all => (fin all).imp_right ?_⟩
  rintro ⟨e,u,q,raw,_,ev,cancel⟩
  obtain ⟨_,_,_,hn,_⟩ := he.upTo
  obtain ⟨i,j,rfl,_,ask⟩ := Prog.own_name hn ev
  exact fun v hv => (hsched.2.2.2 u i _ ⟨raw,j,ask,cancel⟩).2 v
    (congrArg (fun c : Fin k.nctas => k.clusters.clu c) hv)

namespace Stall
variable (S : Stall k d)

@[reducible] noncomputable def H : History k d :=
  History.done S.setup S.issued S.ex S.hang S.clean S.sub S.ok

variable {S} {t : Thread k} {b : S.E} {i p j m : Nat} {a : Access Loc Empty .thread}
    {last : Tree} {cs : List History.Call}

/-- A wait reached by a thread. No condition on the rest of its tape. -/
structure Waiting (S : Stall k d) (t : Thread k) (i p : Nat) (a : Access Loc Empty .thread)
    (b : S.E) : Prop where
  waits : S.G.WaitsAt S.D b
  event : S.G.ev b = .own t (t,i) p (.acc a)
  blocks : a.op.blocks = true
  own : ∃ j, ownAt S.runs t i p j = some (.acc a)

theorem Waiting.before (w : Waiting S t i p a b) {q n : Nat} {z : Ev Loc}
    (lt : j < i ∨ j = i ∧ q < p) (hz : ownAt S.runs t j q n = some z) :
    ∃ e, S.H.X.ev e = .own t (t,j) q z := by
  obtain ⟨e,he⟩ := S.ex.own_event hz
  exact ⟨⟨e,w.waits.2.2 e (S.ex.upTo.order he w.event lt)⟩,S.sub.own_iff.mpr he⟩

theorem Waiting.past (w : Waiting S t i p a b) : S.H.Past t i :=
  fun _ lt _ le _ _ _ h => w.before (.inl (le.trans_lt lt)) h

theorem Waiting.active (w : Waiting S t i p a b) : S.runs t ≠ [] := by
  obtain ⟨_,h⟩ := w.own
  intro eq
  simp [ownAt,eq] at h

theorem of_wait (h : S.G.WaitsAt S.D b) (same : S.G.thOf b = some t) :
    ∃ i p a, Waiting S t i p a b := by
  obtain ⟨u,q,p,z,ev⟩ := h.thread
  obtain rfl : u = t := by simpa [Exec.thOf,ev] using same
  obtain ⟨_,_,_,hn,_⟩ := S.ex.upTo
  obtain ⟨i,j,rfl,_,at_⟩ := Prog.own_name hn ev
  have bl := h.2.1
  cases z <;> simp [Exec.blocks,Exec.acc?,ev] at bl
  exact ⟨i,p,_,h,ev,bl,j,at_⟩

theorem some_wait (S : Stall k d) : ∃ t i p a b, Waiting S t i p a b := by
  obtain ⟨e,thread,off⟩ := S.hang.2.2.2.1
  obtain ⟨b,h,_⟩ := S.hang.held e thread off
  obtain ⟨t,_,_,_,ev⟩ := h.thread
  obtain ⟨i,p,a,w⟩ := of_wait (S := S) (t := t) h (by simp [Exec.thOf,ev])
  exact ⟨t,i,p,a,b,w⟩

structure Prefix (S : Stall k d) (t : Thread k) (i m : Nat) (last : Tree)
    (ts : List (Option Tree.Item)) : Prop where
  past : S.H.Past t i
  path : (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k S.runs t.1))
    ((S.runs t).take i) ts m last

theorem Waiting.atNode (w : Waiting S t i p a b) (script : S.H.Script t cs) :
    ∃ ts m act next, ∃ x : Tree.Item, Prefix S t i m (.ask act next) ts ∧
      (S.runs t)[i]? = some x.recd ∧ x.AtNode m act x.recd := by
  obtain ⟨j,at_⟩ := w.own
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp at_
  have visible : r ≠ ⟨[],[]⟩ := by rintro rfl; cases hit
  obtain ⟨ts,m,act,next,x,path,node⟩ := script.locate w.past hr visible
  obtain rfl := node.2.2.1.symm
  exact ⟨ts,m,act,next,x,⟨w.past,path⟩,hr,node⟩

theorem finished {u : Thread k} (active : S.runs u ≠ []) (same : t.1 = u.1)
    (script : S.H.Script t cs)
    (none : ∀ i p a b, ¬Waiting S t i p a b) :
    ∃ ts m, Prefix S t (S.runs t).length m .done ts := by
  have all := S.hang.done_if_no_wait (t := t) fun b hb ht => by
    obtain ⟨i,p,a,w⟩ := of_wait (S := S) hb ht
    exact none i p a b w
  have past : S.H.Past t (S.runs t).length := by
    intro i _ j _ p l y at_
    obtain ⟨e,he⟩ := S.ex.own_event at_
    exact ⟨⟨e,all e (by simp [Exec.thOf,he])⟩,S.sub.own_iff.mpr he⟩
  obtain ⟨s,run,end_⟩ := S.ends t
  have no := (end_ all).resolve_right (fun stolen => active (stolen _ same.symm))
  obtain ⟨ts,m,last,_,path,_,step|⟨rfl,_⟩⟩ := script.walk past run.issues
  · obtain ⟨_,_,yes⟩ := step
    exact (no _ _ yes).elim
  exact ⟨ts,m,past,by rw [List.take_length]; exact path⟩

end Stall
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Stall.finished

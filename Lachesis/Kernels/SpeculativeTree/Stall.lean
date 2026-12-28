import Kernels.SpeculativeTree.Static
import Kernels.SpeculativeTree.Observed
import Kernels.SpeculativeTree.Grid
import Proofs.Kit.One

/-! # The two executions in a purported stall

The full execution names a pending operation. Only its restriction to what is done is admitted. The latter also describes the values with which a pending wait would have to make progress. -/

namespace Lachesis.SpeculativeTree
open Front Exec

structure Stall (S : Launches) (n : Nat) (calls : Nat → Batch) where
  hc : Stream S programs n calls
  ha : S.Admits programs
  runs : S.Thread → List (StepOut (Option Nat × Loc))
  E : Type
  X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E
  D : E → Prop
  R : Nat × Nat → Prop
  G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}
  hi : S.prog.Runs runs
  hx : S.prog.Executes runs X
  hang : X.HangAt D R
  hp : X.RestrictsTo D G
  ok : G.Admitted
  clean : ¬G.Failed
  blocked : ∀ b, X.WaitsAt D b → R (X.cluOf b) → X.Blocked D G b
  stop : ∀ t, ∃ z, Run (S.prog.env t) (S.prog.env t).start (runs t) z ∧
    ((∀ e, X.thOf e = some t → D e) → ∀ r y, ¬Valid (S.prog.env t) z r y)

namespace Stall
variable {S : Launches} {n : Nat} {calls : Nat → Batch} (σ : Stall S n calls)

noncomputable def H : History S programs n calls := History.done σ.hc checked σ.ha σ.hi σ.hx σ.hang σ.hp σ.ok

def Done (t : S.Thread) : Prop := ∀ e, σ.X.thOf e = some t → σ.D e

def Finished (t : S.Thread) : Prop := ∃ q k e, σ.G.ev e = .own t q k .exit

def Waiting (t : S.Thread) (b : σ.E) : Prop := σ.X.WaitsAt σ.D b ∧ σ.X.thOf b = some t

/-- The first launch with a waiting thread. -/
structure Round (k : Nat) : Prop where
  prior : ∀ t : S.Thread, t.1.val < k → σ.Finished t
  done : ∀ t : S.Thread, t.1.val < k → σ.Done t
  held : ∀ t : S.Thread, t.1.val = k → σ.R (σ.X.clu (σ.X.cta t))
  peers : ∀ t : S.Thread, t.1.val = k → σ.Finished t ∨ ∃ b, σ.Waiting t b
  blocked : ∀ t : S.Thread, t.1.val = k → ∀ b, σ.Waiting t b → σ.X.Blocked σ.D σ.G b
  pending : ∃ t : S.Thread, t.1.val = k ∧ ∃ b, σ.Waiting t b

/-- The local termination obligation on a thread with no pending events. -/
def Terminal : Prop := ∀ t : S.Thread, σ.H.Present t → ∀ z,
  Run (S.prog.env t) (S.prog.env t).start (σ.runs t) z →
  (∀ r y, ¬Valid (S.prog.env t) z r y) → σ.Finished t

theorem present {t} (done : σ.Done t) : σ.H.Present t := by
  intro i k j x at_
  obtain ⟨e,he⟩ := σ.hx.own_event at_
  exact ⟨⟨e,done e (by simp [thOf,he])⟩,σ.hp.own_iff.mpr he⟩

theorem finished {t} (term : σ.Terminal) (done : σ.Done t) : σ.Finished t := by
  obtain ⟨z,run,stop⟩ := σ.stop t
  exact term t (σ.present done) z run (stop done)

theorem ended {t} (h : σ.Finished t) : σ.X.Ended σ.D t := by
  obtain ⟨q,k,e,he⟩ := h
  exact ⟨e.val,e.property,.inl ⟨q,k,σ.hp.own_iff.mp he⟩⟩

theorem exit {t} (h : σ.X.Ended σ.D t) : σ.Finished t := by
  obtain ⟨e,de,⟨q,k,he⟩|⟨_,_,_,_,he,_⟩⟩ := h
  · exact ⟨q,k,⟨e,de⟩,σ.hp.own_iff.mpr he⟩
  · exact (σ.H.no_request (evt := ⟨e,de⟩) (σ.hp.own_iff.mpr he)).elim

/-- Every issue completes together with all its units. If something of a thread is missing, some thread event is missing. -/
theorem undone {t} (h : ¬σ.Done t) :
    ∃ e, σ.X.IsThread e ∧ σ.X.thOf e = some t ∧ ¬σ.D e := by
  unfold Done at h
  push Not at h
  obtain ⟨e,ht,ne⟩ := h
  cases he : σ.X.ev e with
  | init => simp [thOf,he] at ht
  | own => exact ⟨e,⟨_,_,_,_,he⟩,ht,ne⟩
  | unit i a =>
    cases hi : σ.X.ev i with
    | init | unit => simp [thOf,he,hi] at ht
    | own =>
      exact ⟨i,⟨_,_,_,_,hi⟩,by simpa [thOf,he,hi] using ht,
        fun di => ne (σ.hang.2.2.1 e i di (by simp [issueOf,he]))⟩

/-- The program-order prefix of a waiting thread belongs to the admitted graph. -/
theorem before_wait {t b i k x} (pending : σ.X.WaitsAt σ.D b)
    (hb : σ.X.ev b = .own t (t,i) k x) {m n j y}
    (lt : m < i ∨ m = i ∧ n < k) (at_ : ownAt σ.runs t m n j = some y) :
    ∃ e, σ.G.ev e = .own t (t,m) n y := by
  obtain ⟨a,ha⟩ := σ.hx.own_event at_
  obtain ⟨_,_,_,_,ro,_⟩ := σ.hx.upTo
  exact ⟨⟨a,pending.2.2 _ (Prog.po_own ro ha hb lt)⟩,σ.hp.own_iff.mpr ha⟩

theorem of_hangs (hc : Stream S programs n calls)
    (ha : S.Admits programs) (hangs : S.prog.Hangs) : Nonempty (Stall S n calls) := by
  obtain ⟨runs,sched,E,X,D,R,hx,hang,clear,post⟩ := hangs
  have hi := Prog.Runs.of_post sched post
  obtain ⟨_,_,_,_,G,hp,ok,blocked⟩ := id hang
  have clean : ¬G.Failed := by
    rintro ⟨e,t,q,k,he⟩
    exact clear e.val t q k e.property (hp.own_iff.mp he)
  refine ⟨⟨hc,ha,runs,E,X,D,R,G,hi,hx,hang,hp,ok,clean,blocked,?_⟩⟩
  intro t
  obtain ⟨z,run,stop⟩ := post t
  refine ⟨z,run,fun h => (stop h).resolve_right ?_⟩
  rintro ⟨e,_,_,_,de,he,_⟩
  let H := History.done hc checked ha hi hx hang hp ok
  exact H.no_request (evt := ⟨e,de⟩) (hp.own_iff.mpr he)

theorem waiting {t b} (h : σ.Waiting t b) : ¬σ.Finished t := by
  rintro ⟨q,k,e,he⟩
  obtain ⟨n,rfl,hr,len,rfl,_⟩ := σ.H.exit_pos he
  have recd : (σ.runs t)[n]? = some ⟨[[.exit]],[]⟩ := hr
  change (σ.runs t).length = n+1 at len
  obtain ⟨wait,th⟩ := h
  obtain ⟨u,q,k,x,ev⟩ := blocks_thread wait.2.1
  have eq : u = t := by simpa [thOf,ev] using th
  subst u
  obtain ⟨_,_,_,hn,ro,_⟩ := σ.hx.upTo
  obtain ⟨i,j,rfl,_,hx⟩ := Prog.own_name hn ev
  obtain ⟨_,hi,_⟩ := Option.bind_eq_some_iff.mp hx
  have := (List.getElem?_eq_some_iff.mp hi).1
  by_cases lt : i < n
  · exact wait.1 (σ.hang.before (fun _ _ _ => σ.hx.upTo.po_trans) _ _ e.property
      (Prog.po_own ro ev (σ.hp.own_iff.mp he) (.inl lt)))
  obtain rfl : n = i := by omega
  rw [ownAt,recd] at hx
  cases k <;> cases j <;> simp at hx
  subst x
  have block := wait.2.1
  simp [blocks,acc?,ev] at block

theorem terminal (h : ∀ t, σ.H.Present t → σ.H.Exits t) : σ.Terminal :=
  fun t present _ run stop => σ.H.run_exit present (h t present) run stop

end Stall
end Lachesis.SpeculativeTree

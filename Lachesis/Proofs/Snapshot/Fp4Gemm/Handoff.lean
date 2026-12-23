import Proofs.Snapshot.Fp4Gemm.Events
import Proofs.Snapshot.Fp4Gemm.Protocol

/-! # Hand-offs between threads, by places

In a full execution every place of a thread's tape has its record and its events, so an order between two accesses is told
with places alone: this lap's payments reach the wait that returned (`handed`), and a thread's own events follow its places
(`after`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {wins : Thread ℓ → Bool}

/-- A tale of an execution whose threads all ran to their ends. -/
structure Whole (T : Tale v (fun t => (runs t).length) wins) : Prop where
  total : Total (ℓ.prog program) runs v.name
  matched : (ledger T).Matched G

variable {T : Tale v (fun t => (runs t).length) wins} {t t' : Thread ℓ} {p p' : Spot} {m m' : Nat} {r r' : StepOut Loc} {e f : E}

theorem Happens.did {q : Ref} (h : Happens v (fun t => (runs t).length) wins t p q e) : ∃ m r, Did T t p m r ∧ v.name e = q.name t m := by
  obtain ⟨m,c,le,hc,op,rfl,name⟩ := h
  obtain ⟨r,did⟩ := T.did (v.index.record (e := e) (by rw [name]; cases q <;> rfl)) hc op
  exact ⟨m,r,did,name⟩

/-- Every event of a record is of a place. -/
theorem did_of (T : Tale v (fun t => (runs t).length) wins) (pos : (v.name e).record = some (t,m)) : ∃ p r, Did T t p m r := by
  obtain ⟨c,_,_,hc,op,_⟩ := T.placed pos (v.index.record pos).le
  exact ⟨c.spot,T.did (v.index.record pos) hc op⟩

namespace Did

theorem before {q : Spot} (b : Did T t p m r) (made : Made t (wins t) q) (lt : q < p) : ∃ m' r', m' < m ∧ Did T t q m' r' := by
  obtain ⟨c,hc,_,rfl⟩ := b.slot
  exact Fp4.before T (List.getElem?_eq_some_iff.mp b.row).1.le hc made lt

/-- An event of the record's own. -/
theorem own (W : Whole T) (a : Did T t p m r) {k j : Nat} {x : Ev Loc} (h : (r.own[k]?).bind (·[j]?) = some x) :
    ∃ e, v.name e = .own t m k j ∧ G.ev e = .own t (t,m) k x := by
  have at' : ownAt runs t m k j = some x := by simp only [ownAt,a.row,Option.bind_some]; exact h
  obtain ⟨e,he⟩ := W.total (.own t m k j) (by simp [Prog.evAt,at'])
  exact ⟨e,he,v.index.own he a.row h⟩

theorem ev (a : Did T t p m r) {k j : Nat} (name : v.name e = .own t m k j) : ∃ x, (r.own[k]?).bind (·[j]?) = some x ∧ G.ev e = .own t (t,m) k x := by
  have at' := v.index.atName e
  rw [name] at at'
  simp only [Prog.evAt,Option.map_eq_some_iff] at at'
  obtain ⟨x,hx,_⟩ := at'
  have : (r.own[k]?).bind (·[j]?) = some x := by simpa only [ownAt,a.row,Option.bind_some] using hx
  exact ⟨x,this,v.index.own name a.row this⟩

/-- **A thread's events follow its places.** -/
theorem after {k k' : Nat} {x x' : Ev Loc} (a : Did T t p m r) (b : Did T t p' m' r') (h : p < p') (he : G.ev e = .own t (t,m) k x)
    (hf : G.ev f = .own t (t,m') k' x') : G.po e f := v.index.part.events.order he hf (.inl (a.lt b h))

end Did

/-- **The laps before the one a returned wait asked for are paid**, by whom the table says, and what was paid was carried to
the wait. -/
theorem handed (W : Whole T) {w : Word} {n k : Nat} {s : Seat} (real : w.Real ℓ) (asks : Asks ℓ w n t p) (a : Did T t p m r) {q : E}
    (hq : v.name q = .own t m 1 0) (lt : k < n) (hs : s ∈ due w) :
    ∃ t' p' ref m' r' e, Pays ℓ w k s t' p' ref ∧ Did T t' p' m' r' ∧ v.name e = ref.name t' m' ∧ Protocol.Carries G e q := by
  obtain ⟨c,hc,op,spot⟩ := a.slot
  have ask : (ledger T).Ask w n q := ⟨real,t,p,asks,m,c,(List.getElem?_eq_some_iff.mp a.row).1.le,hc,op,spot,hq⟩
  obtain ⟨lo,all⟩ := W.matched.acquired ask
  obtain ⟨e,⟨_,_,_,t',p',ref,pays,happens⟩,carries⟩ := all k (lt.trans_le lo) s hs
  obtain ⟨m',r',did,name⟩ := happens.did (T := T)
  exact ⟨t',p',ref,m',r',e,pays,did,name,carries⟩

/-- In a complete run every place of the tape has its record. -/
theorem all_done (T : Tale v (fun t => (runs t).length) wins) (done : (runs t).length = (tape t (wins t)).length) {c : Slot}
    (hc : c ∈ tape t (wins t)) (op : c.op.isSome) : ∃ m r, Did T t c.spot m r := by
  obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp hc
  exact ⟨m,T.did (done ▸ (List.getElem?_eq_some_iff.mp hm).1) hm op⟩

end Lachesis.Fp4

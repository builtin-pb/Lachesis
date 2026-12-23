import Proofs.Snapshot.Fp4Gemm.LedgerObject
import Proofs.Snapshot.Shared.Protocol.Match

/-! # The ledger obeys the protocol

`projects`: every obligation of the counting theorem, in an execution and in a stall alike. A stage is loaded again only after the
loader waited for it to be free, and freed only after the MMA warp waited for it to be full; the accumulators go round the same way
between the MMA warp and the epilogue. -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol Exec
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View ℓ runs G} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool} {e : E} {t : Thread ℓ} {m n k : Nat} {c : Slot} {p : Spot}
  {r : StepOut Loc} {w u : Word} {x : Seat}

/-- **A wait at an earlier place** is in the view before any later step of an object. -/
theorem asked_before {T : Tale v live wins} (A : At T e t m c r) (obj : G.obj e) (real : u.Real ℓ) (asks : Asks ℓ u k t p)
    (made : Made t (wins t) p) (lt : p < c.spot) : ∃ q, (ledger T).Ask u k q ∧ G.Before q e ∧ ∃ m' < m, ∃ y, G.ev q = .own t (t,m') 1 y := by
  obtain ⟨m',r',ltm,R⟩ := before T A.le A.slot made lt
  obtain ⟨⟨o,sc,d,b,call,_⟩,_⟩ := asked (x := data ((v.run t).st m')) real asks
  have run := R.took
  rw [call] at run
  have bd := Word.bounds real
  obtain ⟨_,_,rfl,_⟩ := Shape.wait (T.host.mbar .own (by omega) bd.1) run
  obtain ⟨q,name,ev,first⟩ := R.event (holds_on A obj) ltm (k := 1) rfl
  obtain ⟨c',hc,op,at_⟩ := R.slot
  refine ⟨q,⟨real,t,p,asks,m',c',ltm.le.trans A.le,hc,op,at_,name⟩,first (.inl ?_),m',ltm,_,ev⟩
  simp [Exec.blocks,acc?,ev]; rfl

theorem paid_at (T : Tale v live wins) (post : (ledger T).Post w n x e) : G.obj e ∧ w.Real ℓ ∧ x ∈ due w ∧ ∃ t m c r q, At T e t m c r ∧
    Pays ℓ w n x t c.spot q ∧ Made t (wins t) c.spot := by
  obtain ⟨_,real,due,t,p,q,pay,hap⟩ := id post
  obtain ⟨m,c,r,A,rfl,_⟩ := hap.at_ T
  exact ⟨(update_facts (paid T post).1 rfl).2.2.1,real,due,t,m,c,r,q,A,pay,A.made⟩

/-- What a seat of a word waited for before it pays lap `n`: the lap of another word. -/
def Word.awaits (x : Seat) (n : Nat) : Word → Word × Nat
  | .full z g => (.empty (2*z+x.1) g,n) | .empty u g => (.full (u/2) g,n+1)
  | .accFull u => (.accEmpty (u/2),n) | .accEmpty z => (.accFull (2*z+x.1),n+1) | .paired u => (.paired u,n)

theorem pulled (T : Tale v live wins) (post : (ledger T).Post w n x e) (turns : ∀ u, w ≠ .paired u) :
    (ledger T).Pull G ((ledger T).Ask (w.awaits x n).1 (w.awaits x n).2) e := by
  obtain ⟨obj,real,due,t,m,c,r,q,A,pay,made⟩ := paid_at T post
  obtain ⟨real',p',asks,made',lt⟩ : (w.awaits x n).1.Real ℓ ∧ ∃ p', Asks ℓ (w.awaits x n).1 (w.awaits x n).2 t p' ∧ Made t (wins t) p' ∧ p' < c.spot := by
    cases w with
    | full z g =>
      have two : x.1 < 2 := by rcases due_full due with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
      exact ⟨⟨by have := real.1; omega,real.2⟩,_,(loader_waits T.host due pay made).2⟩
    | empty u g => exact ⟨⟨by have := real.1; omega,real.2⟩,_,(mma_waits T.host pay made).2⟩
    | accFull u => exact ⟨by have : u < 2 * crowd ℓ := real; change u/2 < crowd ℓ; omega,_,(filler_waits pay made).2⟩
    | accEmpty z =>
      have two : x.1 < 2 := by simpa using (Finset.mem_product.mp due).1
      exact ⟨by have : z < crowd ℓ := real; change 2*z+x.1 < 2 * crowd ℓ; omega,_,(epilogue_waits due pay made).2⟩
    | paired u => exact (turns u rfl).elim
  obtain ⟨_,ask,first,_⟩ := asked_before A obj real' asks made' lt
  exact .direct ask first

/-- **A word is paid again only after its last lap was used.** -/
theorem reuse (T : Tale v live wins) (post : (ledger T).Post w (n+1) x e) : (ledger T).Pull G ((ledger T).Ask w (n+1)) e := by
  obtain ⟨_,_,due,_,_,_,_,_,_,pay,_⟩ := paid_at T post
  have low {z : Nat} (h : x ∈ Fp4.due (.accEmpty z)) : x.1 < 2 := by simpa using (Finset.mem_product.mp h).1
  cases w with
  | full z g =>
    refine .via (pulled T post nofun) (i := (0,611)) (Finset.mem_singleton_self _) fun e' post' => ?_
    have := pulled T post' nofun
    simp only [Word.awaits] at this
    rwa [show (2*z+x.1)/2 = z by rcases due_full due with ⟨_,_⟩ | ⟨_,_⟩ <;> omega] at this
  | empty u g =>
    refine .via (pulled T post nofun) (i := (u%2,257)) ((by decide : ∀ q < 2, (q,257) ∈ Fp4.due (.full 0 0)) _ (Nat.mod_lt _ (by decide))) fun e' post' => ?_
    have := pulled T post' nofun
    simp only [Word.awaits] at this
    rwa [show 2*(u/2)+u%2 = u by omega] at this
  | accFull u =>
    refine .via (pulled T post nofun) (i := (u%2,0)) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),by simp⟩) fun e' post' => ?_
    have := pulled T post' nofun
    simp only [Word.awaits] at this
    rwa [show 2*(u/2)+u%2 = u by omega] at this
  | accEmpty z =>
    refine .via (pulled T post nofun) (i := (0,628)) (Finset.mem_singleton_self _) fun e' post' => ?_
    have := pulled T post' nofun
    simp only [Word.awaits] at this
    rwa [show (2*z+x.1)/2 = z by have := low due; omega] at this
  | paired u => obtain ⟨bad,_⟩ := pay; cases bad

/-- The seats of a lap close it: their arrivals are its count, and the loads bring the bytes the loader announces. -/
theorem balanced (w : Word) : (batchOf w).Balanced (.mbar ⟨w.size,w.size_ok⟩) n := by
  cases w with
  | full z g =>
    have sum : (batchOf (.full z g)).arrivals (due (.full z g)) = 1 := (by decide : (batchOf (.full 0 0)).arrivals (due (.full 0 0)) = 1)
    have facts : ∀ i ∈ due (.full 0 0), (0 < (batchOf (.full 0 0)).weight i ∨ (batchOf (.full 0 0)).bytes i < 0) ∧ (0 < (batchOf (.full 0 0)).bytes i →
        (batchOf (.full 0 0)).bytes i < 2^20 ∧ ∀ j ∈ due (.full 0 0), j ≠ i → (batchOf (.full 0 0)).bytes j ≤ 0) := by decide
    exact ⟨by rw [show (batchOf (.full z g)).due = due (.full z g) from rfl,sum]; decide,fun i hi => (facts i hi).1,
      (by decide : (batchOf (.full 0 0)).balance (due (.full 0 0)) = 0),fun i hi => (facts i hi).2,sum⟩
  | empty u g => exact Batch.uniform_balanced _ 1 Nat.one_pos (by simp [due]) _ _ rfl
  | accFull u => exact Batch.uniform_balanced _ 1 Nat.one_pos (by simp [due]) _ _ rfl
  | accEmpty z => exact Batch.uniform_balanced _ 1 Nat.one_pos (by simp [due]) _ _ (by simp [due,Word.size])
  | paired u => exact Batch.uniform_balanced _ 1 Nat.one_pos (by simp [due]) _ _ (by simp [due,Word.size])

/-- A returned wait answers its parity, and follows its thread's wait for the lap before. -/
theorem operand (T : Tale v live wins) {q : E} (ask : (ledger T).Ask w n q) : (ledger T).Operand G w n q := by
  obtain ⟨t,m,c,r,o,sc,x,A,asks,real,_,ev⟩ := waited T ask
  change Success G q (.parity (n % 2 == 0)) ∧ ∀ k, n = k+2 → ∃ p, (ledger T).Ask w (k+1) p ∧ G.po p q
  refine ⟨⟨.strong o sc,x,.inl (by rw [acc?,ev]; rfl)⟩,?_⟩
  rintro k rfl
  obtain ⟨p',asks',made',lt⟩ := asks.prior T.host real A.made
  have obj : G.obj q := by simp [Exec.obj,acc?,ev]; rfl
  obtain ⟨q',ask',_,m',ltm,y,ev'⟩ := asked_before A obj real asks' made' lt
  exact ⟨q',ask',v.index.part.events.order ev' ev (.inl ltm)⟩

/-- **The kernel's mbarriers obey the protocol**, in every view, of an execution or of a stall. -/
theorem projects (T : Tale v live wins) : (ledger T).Projects G where
  finite := by
    apply v.index.part.events.finite_noninitial.subset
    rintro e ⟨w,⟨n,x,post⟩ | ⟨n,ask⟩⟩ ⟨l,a,init⟩
    · have := (paid T post).1; simp [Exec.upd?,acc?,init] at this
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ev⟩ := waited T ask
      rw [init] at ev; cases ev
  object := by
    have touched {w : Word} {e : E} (on : (ledger T).On w e) : w.Real ℓ ∧ G.obj e ∧ G.fp e = w.fp := by
      rcases on with ⟨n,x,post⟩ | ⟨n,ask⟩
      · exact ⟨(paid_at T post).2.1,(paid_at T post).1,(paid T post).2⟩
      · obtain ⟨_,_,_,_,_,_,_,_,_,real,_,ev⟩ := waited T ask
        exact ⟨real,by simp [Exec.obj,acc?,ev]; rfl,by simp [Exec.fp,ev,Ev.fp]⟩
    rintro w ⟨e,on⟩
    obtain ⟨real,obj,fp⟩ := touched on
    obtain ⟨z,O,state,word⟩ := seeds T real ⟨e,obj,fp⟩
    exact ⟨z,O,state,fun n q ask l => by rw [Exec.In,Exec.In,word,(touched (.inr ⟨n,ask⟩)).2.2]⟩
  payment post := (paid T post).1
  operand ask := operand T ask
  reuse post := reuse T post
  valid w _ := balanced w
  label := by
    rintro w n i k j a post post'
    obtain ⟨_,real,due,t,p,q,pay,hap⟩ := post
    obtain ⟨_,_,due',t',p',q',pay',hap'⟩ := post'
    obtain ⟨m,c,le,hc,op,rfl,name⟩ := hap
    obtain ⟨m',c',le',hc',op',rfl,name'⟩ := hap'
    have same : t = t' ∧ m = m' ∧ q = q' := by
      rw [name] at name'
      cases q <;> cases q' <;> simp only [Ref.name,Name.own.injEq,Name.unit.injEq,reduceCtorEq] at name' <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := name' <;>
        exact ⟨rfl,rfl,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := same
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    obtain ⟨_,a,b⟩ := pay.label real real due due' pay'
    exact ⟨a,b⟩

/-- Every returned wait has its payments, and every payment its window. -/
theorem matched (T : Tale v live wins) : (ledger T).Matched G := (projects T).matched v.admitted

end Lachesis.Fp4

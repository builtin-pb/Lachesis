import Proofs.Snapshot.Fp8Gemm.Ends.Life

/-! # The scheduler's words and replies are used within their CTAs' lives

A reply, and the arming of its word, come before the wait of each reader of the CTA for that turn. A reader's credit
comes before the scheduler's wait two turns on, or, for the last two turns, before one of its two waits at the end. -/
namespace Lachesis.Gemm.Ends
open Front Project Flow Reader Scheduler CLC

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {v : View h runs G} (D : Done v)
  {u : Fin ℓ.nctas} {x : Actor} {r : Fin 4} {s : Fin 2} {n i : Nat} {t : Thread ℓ} {q y : E} {z : Member}
local notation "T" => place h u
local notation "B(" x ")" => View.book v (place h u x)
include D

theorem Done.queried {ls : List Loc} {b' : Bool} (live : k < (runs t).length) (ask : Query (runs t) k ls b') :
    ∃ q ev, v.name q = .own t k 1 0 ∧ G.ev q = .own t (t,k) 1 ev ∧ G.blocks q := by
  obtain ⟨_,_,_,_,row⟩ := ask (List.getElem?_eq_getElem live)
  obtain ⟨q,pos,hq⟩ := D.toWhole.event (t := t) (i := k) (k := 1) (m := 0) (by
    rw [ownAt,List.getElem?_eq_getElem live,Option.bind_some,row]; rfl)
  exact ⟨q,_,pos,hq,by rw [Exec.blocks,Exec.acc?,hq]; rfl⟩

/-- In a complete run a payment comes before each wait that asks for a later lap. -/
theorem Done.heard {W K : Type} {L : Protocol.Trace W K E} (M : L.Matched G) {w : W} {z : K} {m k : Nat} {ls : List Loc} {b' : Bool}
    (post : L.Post w n z y) (live : k < (runs t).length) (row : Query (runs t) k ls b') (ask : ∀ q, v.name q = .own t k 1 0 → L.Ask w m q)
    (lt : n < m) : Seen G t.1.val y := by
  obtain ⟨q,ev,pos,hq,blocks⟩ := D.queried live row
  obtain ⟨le,all⟩ := M.acquired (ask q pos)
  obtain ⟨y',post',car⟩ := all n (by omega) z post.1
  obtain rfl := L.unique post.2 post'.2
  exact ⟨q,t,k,_,_,hq,blocks,rfl,car.before⟩

/-- Where one thread of a cluster ran, every thread did. -/
theorem Done.peers (same : InCluster ℓ u t) (some : runs t ≠ []) (x : Actor) : runs (T x) ≠ [] := by
  intro none
  have out := D.ran (s := T x) (t := t) ((local_to h u x).trans same.symm) some
  have start := v.start (T x)
  have zero : (runs (T x)).length = 0 := by rw [none]; rfl
  rw [zero,start] at out
  exact absurd (List.getElem?_eq_none_iff.mp (show program.body[0]? = Option.none from out)) (by
    have := (List.getElem?_eq_some_iff.mp (show program.body[813]? = _ from Output.alloc_line)).1; omega)

/-- Every reader of a cluster that ran acknowledges its last turn. -/
theorem Done.reads (hx : x ∈ readers) (some : runs (T x) ≠ []) : (B(x)).ack (B(x)).last < (runs (T x)).length :=
  (v.lane u hx).complete (D.ran rfl some)

/-- All of them have the same last turn. -/
theorem Done.last {y : Actor} (hx : x ∈ readers) (hy : y ∈ readers) (some : runs (T x) ≠ []) : (B(x)).last = (B(y)).last := by
  obtain ⟨o,S⟩ := responses v u D.sch
  have one {x : Actor} (hx : x ∈ readers) (some : runs (T x) ≠ []) : (B(x)).last = o.extra := by
    obtain ⟨_,ack⟩ := acknowledged v u D.total hx le_rfl (D.reads hx some)
    obtain ⟨_,read⟩ := ack_load v u ack
    exact (S.agrees D.sch read).2.2.mp rfl
  exact (one hx some).trans (one hy (D.peers (local_to h u x) some y)).symm

theorem Done.awake (hx : x ∈ readers) (some : runs (T x) ≠ []) (hi : i ≤ (B(x)).last) : (B(x)).wake i < (runs (T x)).length := by
  have all := v.lane u hx
  have mono (m : Nat) (hm : i+m ≤ (B(x)).last) : (B(x)).wake i ≤ (B(x)).wake (i+m) := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have := all.next (i+m) (by omega)
      rw [← Nat.add_assoc]
      unfold Journal.ack Journal.release at this
      have := ih (by omega)
      omega
  have := mono ((B(x)).last-i) (by omega)
  rw [Nat.add_sub_cancel' hi] at this
  have := D.reads hx some
  unfold Journal.ack Journal.release at this
  omega

/-- A reply or its arming comes before a wait in its CTA. -/
theorem Done.answered (post : (ledger v u).Post (.full r,s) n z y) (some : runs (T x) ≠ []) :
    Seen G (ℓ.clusters.cta u r) y := by
  have some' := D.peers (local_to h u x) some
  have bound : turn s n ≤ (B(loader r 0)).last := by
    obtain ⟨l,le⟩ : ∃ l, turn s n ≤ (B(manager l)).last := by
      have := post.2
      cases z with
      | arm => exact ⟨_,this.1⟩
      | completion => exact ⟨0,this.1⟩
      | reader => exact this.elim
    exact le.trans (D.last (manager_reads l) (loader_reads r 0) (some' _)).le
  have live := D.awake (loader_reads r 0) (some' _) bound
  exact D.heard (matched v u) post live (reader_wait v u (loader_reads r 0) bound)
    (fun _ pos => request v u ⟨loader_reads r 0,bound,pos⟩) (Nat.lt_succ_self n)

/-- Every thread of a cluster that ran entered its role. -/
theorem Done.enters (some : runs t ≠ []) : v.entry t ≤ (runs t).length :=
  (v.log t).chose.choose_spec.active (D.ran rfl some)

/-- A reader's credit comes before a wait of the scheduler. -/
theorem Done.credited (post : (ledger v u).Post (.returns,s) n z y) (some : runs (T x) ≠ []) :
    Seen G (ℓ.clusters.cta u 0) y := by
  have some' := D.peers (local_to h u x) some
  have bound : turn s (n+1) ≤ (B(manager 0)).last+2 := by
    have := post.2
    cases z with
    | arm | completion => exact this.elim
    | reader x =>
      have mine := this.1
      have := this.2.1
      rw [D.last mine (manager_reads 0) (some' _)] at this
      dsimp only at this; unfold CLC.turn at *; omega
  have live : checkAt v u 0 (turn s (n+1)) < (runs (T (manager 0))).length := by
    have far := (v.schedule u 0).1.complete (D.enters (some' _)) (D.ran rfl (some' _))
    have step := Scheduler.pos_inc (v.entry (T (manager 0))) (0 : Fin 32).val
    have next := Scheduler.pos_succ (v.entry (T (manager 0))) (0 : Fin 32).val (CLC.turn s (n+1))
    have wide : 62 ≤ span (duty (0 : Fin 32).val) := by decide
    simp only [checkAt,begin]
    split
    · have := step.monotone (show CLC.turn s (n+1)+1 ≤ (B(manager 0)).last+1 by omega)
      omega
    split <;> omega
  exact D.heard (matched v u) post live (credit_wait v u bound) (fun _ pos => reuse v u ⟨bound,pos⟩) (Nat.lt_succ_self n)

end Lachesis.Gemm.Ends

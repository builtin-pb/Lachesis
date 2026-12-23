import Proofs.Snapshot.Fp8Gemm.Inputs.Report
import Proofs.Snapshot.Shared.Protocol.Async

/-! # A fill of a slot comes before every later one

The leader's commit returns a slot, and its signal carries the multiplies' reads (`Gate.freed`). It does not carry the copies
that filled the slot, which the multiplying thread saw complete. Two fences before the commit release them. One of the whole
CTA reaches the leader's own loader, which fills the follower's memory. One of the leader's own shared memory reaches the
followers' loaders, which fill the leader's. -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {l : Fin 32}
  {x : Actor} {n i k : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

variable {w : Key} {z : Seat}

local notation "B" => ledger v u win
variable {D : Box} {o : Nat} {g : E}

variable {issuer : Thread ℓ} {source a' : E}

/-- The loader that waited for a slot has seen the signal of the commit that freed it. -/
theorem Gate.freed (gate : Gate v u win (.empty D.rank,D.slot) m t q a' .cluster) (team : Workers v u win) (lt : n < m) :
    ∃ (issuer : Thread ℓ) (k : Nat) (worker : Mma.Worker v win issuer) (i w : E) (x : Nat) (value : Val),
      Sender u win (lead D.pair) issuer ∧ worker.At 997 (turn D.slot n) k ∧ v.name w = .unit issuer k x 0 ∧
      G.ev i = .own issuer (issuer,k) 0 (.issue .commit) ∧
      G.ev w = .unit i (.signal (location ℓ u (.empty D.rank,D.slot)) (.mb 1 0) value) ∧
      (B).Post (.empty D.rank,D.slot) n (.release D.pair) w := by
  obtain ⟨lower,all⟩ := (matched team).acquired gate.visit
  obtain ⟨w,pay,_⟩ := all n (lt.trans_le lower) _ (awaited D.pair D.input D.side)
  cases id pay.2 with
  | @release t' k x _ _ _ worker who visit aim pos =>
    obtain ⟨_,_,kth,_,i,value,_,issue,signal⟩ := visit.signal pos
    rw [who.atRank,aim] at kth
    obtain rfl := Option.some.inj kth
    rw [stage,region_eq h (v:=t'.1) who.cluster D.rank.isLt] at signal
    exact ⟨t',k,worker,i,w,x,value,who,visit,pos,issue,signal,pay⟩

theorem Fill.beforeFill (team : Workers v u win)
    (a : Fill v u win D n o e) (b : Fill v u win D m o f) (lt : n < m) (ne : e ≠ f) :
    G.Cause e f := by
  obtain ⟨wr,_,old,⟨z,pay,completed⟩,inside⟩ := a.landing
  obtain ⟨_,_,new,_⟩ := b.effect
  obtain ⟨t,q,i,gate,link,go⟩ := b.refill
  obtain ⟨t',k,worker,i',w,x,value,who,visit,pos,issue,signal,post⟩ := gate.freed (D:=D) team lt
  obtain ⟨_,_,_,read⟩ := gate.read
  have carried : Protocol.Carries G w q := (matched team).carries post gate.visit lt
  have dest : G.ctaOf w = G.ctaOf q := by
    rw [v.cta_own read,←gate.localTo]
    exact v.cta_unit (n:=7) (off:=offset (.empty D.rank,D.slot)) issue signal
  have own := home who.cluster who.atRank h
  by_cases follower : D.side = 1
  · obtain ⟨q',g,full,⟨_,release⟩,after,before⟩ :=
      consumed (fence:=.thread .release .cta) who visit pos issue (by decide) (.inr ⟨by decide,.inl rfl⟩)
    obtain ⟨_,_,_,wait⟩ := full.read
    have seen := (full.receive (D:=D) team le_rfl pay).trans
      (Exec.path_plain after (.inl (by rw [Exec.tcgen05,wait])) (by rw [Exec.tcgen05,release]))
    have loader : D.rank = lead D.pair := by simp [Box.rank,source,follower]
    have same : G.ctaOf g = G.ctaOf q := by
      rw [v.cta_own release,v.cta_own read]
      exact own.symm.trans (loader ▸ gate.localTo)
    exact old.before new ne (completed.reach.path ((seen.trans
      (carried.fenced release issue (by decide) signal read before dest same)).trans go)) link
  obtain ⟨q',g,full,⟨_,release⟩,after,before⟩ :=
    consumed (fence:=.restricted (.sharedCta false)) who visit pos issue (by decide) (.inr ⟨by decide,.inr rfl⟩)
  obtain ⟨_,_,_,wait⟩ := full.read
  have seen := (full.receive (D:=D) team le_rfl pay).trans
    (Exec.path_plain after (.inl (by rw [Exec.tcgen05,wait])) (by rw [Exec.tcgen05,release]))
  have leader : D.receiver = lead D.pair := by
    have := D.member
    have zero : D.side = 0 := by omega
    rw [← this,zero]
    exact Fin.ext (by simp only [member,lead]; omega)
  refine old.before new ne ((carried.restricted_issue release issue (by decide) signal read before dest ?_ (.inr wr) ?_
    (completed.reach.path seen)).path go) link
  · obtain ⟨_,_,_,_,_,_,cl,_⟩ := v.index.part.events
    rw [Exec.cluOf,Exec.cluOf,v.cta_own release,v.cta_own read,cl]
    exact who.cluster.trans gate.here.symm
  intro l hl
  rw [v.cta_own release,← own]
  exact leader ▸ inside l hl

end Lachesis.Gemm.Inputs

import Proofs.FA4Clc.Routing.Timeline
import Proofs.Kit.Barriers.Trace.Report
import Proofs.FA4.Profile

/-!
# A hand-off identified by two pulse positions

A reached acquire suffices. The sender's record may not yet be known to
exist. The model requires every seat of an earlier phase to be filled.
Choose the seat by the sender's lane and the packet at its pulse index.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Exec.Protocol Flow.Barriers Prog Front
open FA4 (Thread)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}
  {r : Report (Thread ℓ) Loc} {g : Schedule Cut LocalWord Nat}
  {part : Nat → Nat → Thread ℓ} {win : Nat → Nat} {j : Fin ℓ.nctas}
  {T : List (Stamp LocalWord Nat)} {code : EventList}
  {t u : Thread ℓ} {b : LocalWord} {i k n m s : Nat} {z : Pulse}

/-- At one CTA, the projected execution and its instruction records
use the same chart, packet list and assignment of elected lanes. -/
structure AtBlock (j : Fin ℓ.nctas) (runs : Thread ℓ → List (StepOut Loc))
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc)
    (r : Report (Thread ℓ) Loc) (part : Nat → Nat → Thread ℓ) (win : Nat → Nat)
    (g : Schedule Cut LocalWord Nat) (code : EventList) (T : List (Stamp LocalWord Nat)) : Prop where
  thread : ∀ t : Thread ℓ, t.1 = j → part (t.2.val/32) (t.2.val%32) = t
  reads : (r.chart r.marks name part win).Reads description.crew code runs G
  indexed : description.crew.Indexed win code g.mode T
  projected : ((r.chart r.marks name part win).layout description.crew code G).Projects g.mode T G

def elected (win : Nat → Nat) (t : Nat) := t%32 == win (t/32)

variable (B : AtBlock j runs G name r part win g code T)
include B

theorem AtBlock.waiting (he : (ℓ.prog d).Executes runs G) (cta : t.1 = j)
    (time : (times g code t.2 (elected win t.2))[i]? = some ⟨b,.wait,m⟩)
    (seen : (r.marks t)[i]? = some (n,z)) :
    let layout := (r.chart r.marks name part win).layout description.crew code G
    ∃ q, G.ev q = .own t (t,n) (r.read t n).stage (.acc ⟨(r.read t n).fp,(r.read t n).access⟩) ∧
      (layout.plan g.mode T).wait b m q := by
  obtain ⟨x,hx,eq,hr,rfl,_⟩ := packet (g := g) B.indexed time
  simp only [Moment.label,Moment.mk.injEq,Nat.cast_inj] at eq
  have waits : x.waits := by
    cases act : x.action with
    | wait => exact ⟨_,act⟩
    | send => simp [act,Action.direction] at eq
  have th : part x.role (t.2.val%32) = t := by rw [hr,B.thread t cta]
  have hi : t.2.val%32 < description.crew.size x.role := Nat.mod_lt _ (by decide : 0 < 32)
  let a := r.chart r.marks name part win
  have mark : (a.marks x.role (t.2.val%32))[description.crew.pos win code x (t.2.val%32) 0]? =
      some (n,z) := by
    simp only [a,Report.chart,th]
    exact seen
  obtain ⟨bit,act⟩ := waits
  have exactMark := Chart.waiting B.reads B.indexed hx act hi mark
  have access := (B.reads.waits (List.mem_of_getElem? exactMark)).1
  simp only [Report.chart,th] at access
  obtain ⟨q,hq⟩ := he.own_event access
  refine ⟨q,hq,x,hx,eq.1,eq.2.2,⟨bit,act⟩,t.2.val%32,n,z,hi,mark,?_⟩
  simp only [Chart.present,Report.chart,th]
  exact hq

theorem AtBlock.contributor (inj : Function.Injective name) (cta : u.1 = j)
    (time : (times g code u.2 (elected win u.2))[k]? = some ⟨b,.send,s⟩) :
    let layout := (r.chart r.marks name part win).layout description.crew code G
    ∃ x ∈ T, ∃ seat, x.word = b ∧ x.phase = s ∧ x.covers seat ∧
      ∀ a, layout.send x seat = some a →
        ∃ n p, (r.marks u)[k]? = some (n,p) ∧ name a = (r.entry u n).name u n := by
  obtain ⟨x,hx,eq,hr,rfl,hp⟩ := packet (g := g) B.indexed time
  simp only [Moment.label,Moment.mk.injEq,Nat.cast_inj] at eq
  have hi : u.2.val%32 < description.crew.size x.role := Nat.mod_lt _ (by decide : 0 < 32)
  have fit := B.indexed.fits x hx
  have hw := B.indexed.winner _ (Crew.fits.role_lt _ _ fit)
  have pos : 0 < x.width := by
    cases act : x.action with
    | wait => simp [act,Action.direction] at eq
    | send n v =>
      have len := List.length_pos_of_mem
        ((description.crew.participants_mem x.toPacket (win x.role) _ _).mpr ⟨hi,hp⟩)
      rwa [Crew.fits.count _ _ fit act hw,← show x.width = n by simp [Stamp.width,act]] at len
  obtain ⟨seat,⟨hk,found⟩,_⟩ := description.crew.locate win fit hw pos hi hp
  refine ⟨x,hx,seat,eq.1,eq.2.2,hk,?_⟩
  have th : part x.role (u.2.val%32) = u := by rw [hr,B.thread u cta]
  intro a
  simp only [Chart.layout,Option.bind_eq_bind,show (r.chart r.marks name part win).winner = win from rfl,
    found,Option.bind_some]
  change (do
    let (n,_) ← (r.marks (part x.role (u.2.val%32)))[description.crew.pos win code x (u.2.val%32) 0]?
    (r.chart r.marks name part win).post (part x.role (u.2.val%32)) n) = some a → _
  rw [th]
  intro emit
  simpa only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Report.post_iff inj] using emit

theorem AtBlock.hand (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (inj : Function.Injective name) (here : t.1 = j) (there : u.1 = j)
    (ret : (times g code t.2 (elected win t.2))[i]? = some ⟨b,.wait,m⟩)
    (seen : (r.marks t)[i]? = some (n,z))
    (send : (times g code u.2 (elected win u.2))[k]? = some ⟨b,.send,s⟩) (lt : s < m) :
    ∃ l p a q, (r.marks u)[k]? = some (l,p) ∧ name a = (r.entry u l).name u l ∧
      G.ev q = .own t (t,n) (r.read t n).stage (.acc ⟨(r.read t n).fp,(r.read t n).access⟩) ∧
      G.Before a q ∧ G.Obs a q ∧ G.Sync a q ∧ G.tcgen05 a = false ∧ G.tcgen05 q = false := by
  obtain ⟨q,hq,wait⟩ := B.waiting he here ret seen
  obtain ⟨x,hx,seat,word,phase,hk,hit⟩ := B.contributor inj there send
  have rules := B.projected.rules B.indexed.cert ha
  obtain ⟨a,post,edges⟩ := Layout.delivered B.indexed.cert rules ha hx hk word (phase.trans_lt lt) wait
  obtain ⟨l,p,hm,hn⟩ := hit a post
  exact ⟨l,p,a,q,hm,hn,hq,edges⟩

end Lachesis.FA4Clc.Proof.Routing

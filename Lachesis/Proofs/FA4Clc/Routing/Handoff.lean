import Proofs.FA4Clc.Routing.Stages

/-!
# From a cancellation history to the data protocol

The data proof names a synchronization instruction by a position in a
lane. The phase proof names it by a contact in the same lane. For a send
we need only the implication from a present contact to its position.
For a wait the other implication suffices. In particular we need not
assume that a sender reached a later part of its loop.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Exec.Protocol Prog Front Flow Flow.Barriers Mailbox
open FA4 (Thread Point Word Profile)
open FA4.Protocol (At SendAt WaitAt)

variable {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat}
  {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {h : Blocks description d ℓ "__dynamic_shmem__0" .exit}
  {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Stream}
  {f : Profile ℓ runs} {label : Thread ℓ → Point → FA4.Site → Prop}
  {r : Report (Thread ℓ) Loc} {t : Thread ℓ} {p : Point} {s : FA4.Site}
  {w : Word} {m n k : Nat} {z : Pulse} {a q : E}

def localize : Word → LocalWord
  | .mb b => .mb b
  | .bar b => .bar b

/-- Only the instructions named by the data proof need these facts.
The other contacts, including CLC, still count in both lists. -/
structure Coordinates (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (f : Profile ℓ runs) (label : Thread ℓ → Point → FA4.Site → Prop)
    (clock : Thread ℓ → List (Moment LocalWord))
    (marks : Thread ℓ → List (Nat × Pulse)) : Prop where
  send : ∀ {t p s w m k}, label t p s → s.sends = some (w,m,k) →
    ∃ i : Nat, (clock t)[i]? = some (Moment.mk (localize w) .send m) ∧
      ∀ {n z}, (marks t)[i]? = some (n,z) → f.pos t n = p
  wait : ∀ {t p s w m n}, label t p s → s.returns = some (w,m) →
    n < (runs t).length → f.pos t n = p →
    ∃ (i : Nat) (z : Pulse), (clock t)[i]? = some (Moment.mk (localize w) .wait m) ∧ (marks t)[i]? = some (n,z)
  source : ∀ {t p s n}, label t p s → f.pos t n = p →
    n < (runs t).length → named d ((tape t).st n).pc s

/-- The hand-off statement used for matrix, shared, scalar and allocator
accesses. The sender may be an asynchronous completion. -/
structure Handoffs (f : Profile ℓ runs) (label : Thread ℓ → Point → FA4.Site → Prop)
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  hand : ∀ {t t' : Thread ℓ} {p p' s s' w j m seat}, label t p s → s.returns = some (w,m) →
    f.reached t p → t'.1 = t.1 → label t' p' s' → s'.sends = some (w,j,seat) → j < m →
    f.reached t' p' ∧ ∃ a q, SendAt f G t' p' s' a ∧ WaitAt f G t p s q ∧
      G.Before a q ∧ G.Obs a q ∧ G.Sync a q ∧ G.tcgen05 a = false ∧ G.tcgen05 q = false

section Events

variable {clock : Thread ℓ → List (Moment LocalWord)} {marks : Thread ℓ → List (Nat × Pulse)}
  (C : Coordinates tape f label clock marks) (hf : r.Valid runs name G)
  (live : ∀ t, ((tape t).st (runs t).length).fault = false)
include C hf live

private theorem posted (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (placed : PlacedLoads tape) (hl : label t p s) (hs : s.sends = some (w,m,k))
    (mark : (n,z) ∈ r.marks t) (pos : f.pos t n = p) (ha : name a = (r.entry t n).name t n) :
    SendAt f G t p s a := by
  obtain ⟨step,hr,_,emission⟩ := Report.checked hf mark
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨i,line,cmd,ht⟩ := selected (C.source hl pos hi) hr
  have ok := (show (tape t).Live (runs t).length from ⟨le_rfl,live t⟩).earlier hi
  have own {j : Nat} {fp sc u b y}
      (ev : (step.own[j]?).bind (·[0]?) = some (.acc ⟨fp,.rmw sc u b y⟩)) (hu : contribution u) :
      At f G t p j a := by
    have named : name a = .own t n j 0 := by rw [ha,(emission.own ev hu).1] <;> rfl
    have atEv : ownAt runs t n j 0 = some (.acc ⟨fp,.rmw sc u b y⟩) := by
      rw [ownAt,hr,Option.bind_some]; exact ev
    exact ⟨n,_,hi,pos,Prog.ev_own hn named atEv⟩
  have bulk {j : Nat} {fp b tx y op}
      (ev : (step.unit[0]?).bind (·[j]?) = some (.signal fp (.mb b tx) y))
      (issue : step.own[0]? = some [.issue op]) :
      ∃ i, At f G t p 0 i ∧ G.issueOf a = some i ∧ G.obj a ∧ G.mbUpdate a := by
    have named : name a = .unit t n 0 j := by rw [ha,(emission.unit ev trivial).1] <;> rfl
    obtain ⟨i,⟨l,o⟩,e,he,eq⟩ := Prog.unit_ev hn named hr ev
    have atEv : ownAt runs t n 0 0 = some (.issue op) := by rw [ownAt,hr]; simp [issue]
    have sig : (⟨l,o⟩ : Access Loc E .unit) = .signal fp (.mb b tx) y := by
      cases o <;> simp [Access.signal,Op.mapR] at eq ⊢
      exact eq
    rw [sig] at e
    exact ⟨i,⟨n,_,hi,pos,Prog.ev_own hn he atEv⟩,by simp [Exec.issueOf,e],
      Exec.obj_unit e,.inl ⟨b,tx,by rw [Exec.upd?,Exec.acc?,e]; rfl⟩⟩
  cases s <;> try contradiction
  all_goals simp only [accepts] at cmd
  all_goals split at cmd <;> try contradiction
  all_goals first
    | (obtain ⟨_,_,_,_,ev⟩ := arrival_stage ht
       exact own ev trivial)
    | (obtain ⟨_,_,_,_,_,_,_,ev,_⟩ := bar_stage ht ok.2
       exact own ev trivial)
    | (obtain ⟨issue,_,_,ev⟩ := commit_stage ht
       exact bulk ev issue)
    | (obtain ⟨issue,ev⟩ := load_stage ht
       obtain ⟨_,_,_,ev⟩ := ev (placed _ _ _ _ _ _ hi line)
       exact bulk ev issue)

private theorem acquired (hl : label t p s) (hs : s.returns = some (w,m))
    (mark : (n,z) ∈ r.marks t) (pos : f.pos t n = p)
    (hq : G.ev q = .own t (t,n) (r.read t n).stage (.acc ⟨(r.read t n).fp,(r.read t n).access⟩)) :
    WaitAt f G t p s q := by
  obtain ⟨step,hr,_,emission⟩ := Report.checked hf mark
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨i,-,cmd,ht⟩ := selected (C.source hl pos hi) hr
  have ok := (show (tape t).Live (runs t).length from ⟨le_rfl,live t⟩).earlier hi
  have read {j : Nat} {fp sc b y}
      (ev : (step.own[j]?).bind (·[0]?) = some (.acc ⟨fp,.read sc (.wait b) y⟩))
      (test : phaseTest b) : At f G t p j q := by
    rw [(emission.waits ev test).1]
    exact ⟨n,_,hi,pos,hq⟩
  cases s <;> try contradiction
  case wait =>
    simp only [accepts] at cmd
    split at cmd <;> try contradiction
    obtain ⟨_,_,_,ev⟩ := parity_stage ht
    exact read ev trivial
  case bar _ _ sync _ _ =>
    cases sync <;> try contradiction
    simp only [accepts] at cmd
    split at cmd <;> try contradiction
    obtain ⟨_,_,_,_,_,_,_,_,ev⟩ := bar_stage ht ok.2
    exact read (ev (by rintro rfl; simp at cmd)) trivial

end Events

/-- Use the same stream and elections that order the cancellation
responses. The coordinate obligations are entirely local to a lane. -/
theorem handoffs (path : Journey g G name tape (fun t => (runs t).length) h win v)
    (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1)) (single : ℓ.cluster = (1,1,1))
    (checked : Checked d g) (hr : (ℓ.prog d).Runs runs)
    (he : (ℓ.prog d).Executes runs G) (adm : G.Admitted)
    (inj : Function.Injective name)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (live : ∀ t, ((tape t).st (runs t).length).fault = false)
    (placed : PlacedLoads tape)
    (C : Coordinates tape f label (predicted (ℓ := ℓ) g win v) (actual tape win)) :
    Handoffs f label G := by
  obtain ⟨r,hf,_,marks,blocks⟩ := projections path hd block single checked hr he adm inj hn live
  constructor
  intro t u p p' s s' w j m seat hl hs reached hc hl' hs' lt
  obtain ⟨n,hi,pos⟩ := reached
  obtain ⟨i,z,ret,seen⟩ := C.wait hl hs hi pos
  obtain ⟨k,send,pin⟩ := C.send hl' hs'
  obtain ⟨T,B⟩ := blocks t.1
  rw [← marks] at seen
  unfold predicted at send
  rw [hc] at send
  obtain ⟨l,y,a,q,hit,ha,hq,edges⟩ := B.hand he adm inj rfl hc ret seen send lt
  have atSender := pin (show (actual tape win u)[k]? = some (l,y) by rw [← marks]; exact hit)
  have sent := posted C hf live hn placed hl' hs' (List.mem_of_getElem? hit) atSender ha
  exact ⟨sent.reached,a,q,sent,acquired C hf live hl hs (List.mem_of_getElem? seen) pos hq,edges⟩

end Lachesis.FA4Clc.Proof.Routing

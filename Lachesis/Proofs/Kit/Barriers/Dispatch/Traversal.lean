import Proofs.Kit.Launch
import Proofs.Kit.Flow.Terms
import Proofs.Kit.Barriers.Close
import Front.Prog
import Proofs.Kit.Protocol.Induction
import Proofs.Kit.Events

/-!
# Ownership of work at a canceled cluster

An initial assignment belongs to the cluster that started. A successful
request belongs to its issuing record, even with multicast. Recover the
owner from the assigned coordinates, including a padded work grid.
-/

namespace Lachesis

namespace Prog

variable {Th Cta Clu L R : Type} (P : Prog Th Cta Clu L R) (runs : Th → List (StepOut L))

def Assigned (c : Clu) : Clu ⊕ (Th × Nat) → Prop
  | .inl a => a = c ∧ P.Started runs c
  | .inr (t,i) => P.Cancels runs t i c

variable {P runs} {c : Clu} {k l : Clu ⊕ (Th × Nat)}

theorem Scheduled.unique (h : P.Scheduled runs) (hk : P.Assigned runs c k)
    (hl : P.Assigned runs c l) : k = l := by
  rcases k with a | ⟨t,i⟩ <;> rcases l with b | ⟨u,j⟩
  · exact congrArg Sum.inl (hk.1.trans hl.1.symm)
  · exact (h.live hk.2 hl).elim
  · exact (h.live hl.2 hk).elim
  obtain ⟨ht,hi⟩ := (h.2.2 u j c hl).1 t i hk
  exact congrArg Sum.inr (Prod.ext ht hi)

end Prog

namespace Front
open Flow

def Inside (g p : Nat × Nat × Nat) :=
  p.1 < g.1 ∧ p.2.1 < g.2.1 ∧ p.2.2 < g.2.2

variable {g p q : Nat × Nat × Nat} {c i : Nat}

theorem Inside.linear (h : Inside g p) :
    linearIndex g p < PTX.vol g ∧ pos g (linearIndex g p) = p := by
  exact ⟨linearIndex_lt h.1 h.2.1 h.2.2,pos_linearIndex h.1 h.2.1⟩

theorem inside_pos (hc : c < PTX.vol g) : Inside g (pos g c) ∧ linearIndex g (pos g c) = c := by
  exact ⟨pos_lt hc,linearIndex_pos _ _⟩

theorem no_cancel {K : Clusters} {r} (yes : r.testBit clcSuccess)
    (h : clcAnswer K r = some none) : False := by
  unfold clcAnswer at h
  dsimp only at h
  rw [yes] at h
  split at h
  · cases h
  rw [if_neg (by decide : ¬(!true) = true)] at h
  split at h <;> cases h

theorem answer_inside {K : Clusters} {r} (h : clcAnswer K r = some (some c)) :
    let p := fun d => bits r (clcField d).1 (clcField d).2
    let t := (p .x,p .y,p .z)
    Inside K.grid t ∧ linearIndex K.grid t = c := by
  unfold clcAnswer at h
  dsimp only at h
  split at h <;> try contradiction
  split at h
  · cases h
  split at h <;> try contradiction
  rename_i ok
  exact ⟨⟨ok.1,ok.2.1,ok.2.2.1⟩,Option.some.inj (Option.some.inj h)⟩

theorem KLaunch.requests {ℓ : KLaunch} {d : KDecoded} {runs}
    (hs : (ℓ.prog d).Scheduled runs)
    {A : Finset ((Fin ℓ.nctas × Fin ℓ.nthreads) × Nat)} {last}
    (ha : ∀ p ∈ A, p ≠ last → ∃ c, (ℓ.prog d).Cancels runs p.1 p.2 c) :
    A.card ≤ ℓ.nctas + 1 := by
  have h (r c : Nat) (h : (ℓ.prog d).answer r = some (some c)) : c ∈ Finset.range ℓ.nctas := by
    obtain ⟨coord,rfl⟩ := answer_inside (K := ℓ.clusters) h
    exact Finset.mem_range.mpr coord.linear.1
  simpa using hs.requests_le h ha

theorem KLaunch.owner {ℓ : KLaunch} {d : KDecoded} {runs} {k l} {a b : Nat}
    (hs : (ℓ.prog d).Scheduled runs)
    (hp : Inside ℓ.grid p) (hq : Inside ℓ.grid q)
    (hk : (ℓ.prog d).Assigned runs (linearIndex ℓ.grid p) k)
    (hl : (ℓ.prog d).Assigned runs (linearIndex ℓ.grid q) l)
    (ha : ℓ.grid.1 ≤ a) (hb : ℓ.grid.2.1 ≤ b)
    (eq : linearIndex (a,b,ℓ.grid.2.2) p = linearIndex (a,b,ℓ.grid.2.2) q) :
    p = q ∧ k = l := by
  have padded {x} (h : Inside ℓ.grid x) : Inside (a,b,ℓ.grid.2.2) x :=
    ⟨h.1.trans_le ha,h.2.1.trans_le hb,h.2.2⟩
  have ep := (padded hp).linear.2
  rw [eq] at ep
  obtain rfl := ep.symm.trans (padded hq).linear.2
  exact ⟨rfl,hs.unique hk hl⟩

end Front

end Lachesis

/-!
## One serial cancellation stream per cluster

Count requests by the phase of their signal. The issuer can change.
Only a one-step control fact is needed. A further issue is after an
acquire of the previous response and has tested it successfully.
This sufficient criterion uses one signal per issue on this stream.
-/

namespace Lachesis.Exec

open Protocol

variable {I : Ids} [I.One] {E W : Type}

def Request (G : Exec I E) (index : I.Th → I.Rec → Nat) (c : I.Clu) (m : Nat) (i : E) : Prop :=
  ∃ t q k r, G.ev i = .own t q k (.issue (.tryCancel r)) ∧ G.clu (G.cta t) = c ∧ index t q = m

def Succeeded (G : Exec I E) (i : E) : Prop :=
  ∃ t q r c, G.ev i = .own t q 0 (.issue (.tryCancel r)) ∧ G.answer r = some (some c)

structure Serial (G : Exec I E) (index : I.Th → I.Rec → Nat) (c : I.Clu)
    (p : Plan W E) (w : W) (k : Nat) : Prop where
  rules : p.Rules G
  seat : k < (p.mode w).slots
  signal : ∀ {m i}, G.Request index c m i → ∃ a, p.arr w m k a ∧ G.issueOf a = some i
  next : ∀ {m i}, G.Request index c (m+1) i →
    ∃ q, p.wait w (m+1) q ∧ G.po q i ∧
      ∀ a, p.arr w m k a → ∃ j, G.issueOf a = some j ∧ G.Request index c m j ∧ G.Succeeded j

namespace Serial

variable {G : Exec I E} {index : I.Th → I.Rec → Nat} {c : I.Clu}
  {p : Plan W E} {w : W} {k m n : Nat} {i j q y : E}
  (S : G.Serial index c p w k) (ha : G.Admitted)

include S

theorem unique (x : G.Request index c m i) (y : G.Request index c m j) : i = j := by
  obtain ⟨a,atA,issuer⟩ := S.signal x
  obtain ⟨b,atB,other⟩ := S.signal y
  cases S.rules.unique atA atB
  exact Option.some.inj (issuer.symm.trans other)

include ha

theorem before (x : G.Request index c m i) (ret : p.wait w n q) (lt : m < n) (po : G.po q y) :
    G.Before i y := by
  obtain ⟨a,atA,issuer⟩ := S.signal x
  obtain ⟨b,atB,prior,_⟩ := ((S.rules.good ha q).wait ret).reached m lt k S.seat
  cases S.rules.unique atA atB
  obtain ⟨_,h⟩ := S.rules.returns ha ⟨_,ret⟩
  exact (show G.Before i a from .single (.inl (.inr (.inl issuer)))).trans
    (prior.trans (.single (.inl (.inl ⟨.inl h.blocks,po,.inl h.acq⟩))))

theorem previous (x : G.Request index c n i) (lt : m < n) :
    ∃ j, G.Request index c m j ∧ G.Succeeded j ∧ G.Before j i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    obtain ⟨q,wait,po,read⟩ := S.next x
    obtain ⟨a,atA,_⟩ := ((S.rules.good ha q).wait wait).reached n (by omega) k S.seat
    obtain ⟨j,_,hj,success⟩ := read a atA
    by_cases eq : m = n
    · subst m
      exact ⟨j,hj,success,S.before ha hj wait lt po⟩
    obtain ⟨b,hb,ok,_⟩ := ih hj (by omega)
    exact ⟨b,hb,ok,S.before ha hb wait lt po⟩

theorem earlier (x : G.Request index c n i) (y : G.Request index c m j) (lt : m < n) :
    G.Succeeded j ∧ G.Before j i := by
  obtain ⟨j',h,success,step⟩ := S.previous ha x lt
  exact S.unique h y ▸ And.intro success step

omit S in
theorem no_retry (index : I.Th → I.Rec → Nat)
    (streams : ∀ {c m i}, G.Request index c m i → ∃ p : Plan W E, ∃ w k,
      G.Serial index c p w k ∧
      ∀ v l d, G.issueOf v = some i → G.WriteOnly v → G.rf v l d → G.IsThread d →
        c = G.cluOf d ∧ ∃ q n, p.wait w n q ∧ m < n ∧ G.po q d) :
    ¬G.RetryCancel := by
  refine no_retry_of_serial index ?_ ?_ ?_
  · intro a t q k r b u s j z h g eq lt
    have cur : G.Request index (G.clu (G.cta t)) (index t q) a := ⟨_,_,_,_,h,rfl,rfl⟩
    obtain ⟨_,_,_,S,_⟩ := streams cur
    exact (S.earlier ha cur ⟨_,_,_,_,g,eq.symm,rfl⟩ lt).2
  · intro a t q k r b u s j z h fail g eq ne
    have first : G.Request index (G.clu (G.cta t)) (index t q) a := ⟨_,_,_,_,h,rfl,rfl⟩
    have other : G.Request index (G.clu (G.cta t)) (index u s) b := ⟨_,_,_,_,g,eq.symm,rfl⟩
    obtain ⟨_,_,_,S,_⟩ := streams first
    rcases Nat.lt_trichotomy (index u s) (index t q) with lt | he | lt
    · exact lt
    · have same := S.unique (he ▸ other) first
      subst b
      cases g.symm.trans h
      exact (ne rfl).elim
    obtain ⟨⟨_,_,_,_,ev,ok⟩,_⟩ := S.earlier ha other first lt
    cases ev.symm.trans h
    cases ok.symm.trans fail
  intro a t q k r v l d ev source wr rf rd
  have x : G.Request index (G.clu (G.cta t)) (index t q) a := ⟨_,_,_,_,ev,rfl,rfl⟩
  obtain ⟨_,_,_,S,cover⟩ := streams x
  obtain ⟨home,_,_,wait,lt,po⟩ := cover v l d source wr rf rd
  exact ⟨home,S.before ha x wait lt po⟩

end Serial

end Lachesis.Exec

/-!
## Charging earlier phases to distinct cancellations

The current request can fail or have an unread reply. A prior phase
counts only through an actual successful record, the unit of the
scheduler's uniqueness rule.
-/

namespace Lachesis

open Exec.Protocol

variable {Th Cta Clu L R W E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {index : Th → Th × Nat → Nat} {c : Clu}
  {p : Plan W E} {w : W} {k m : Nat} {i : E}

namespace Exec.Serial

omit [DecidableEq R] in
theorem bound (S : G.Serial index c p w k) (ha : G.Admitted)
    (hs : P.Scheduled runs) (he : P.ExecutesUpTo runs G)
    {grid : Finset Clu} (all : ∀ r y, P.answer r = some (some y) → y ∈ grid)
    (x : G.Request index c m i) : m ≤ grid.card := by
  classical
  have prev (n : Fin m) : ∃ q : Th × Nat,
      index q.1 q = n.val ∧ ∃ y, P.Cancels runs q.1 q.2 y := by
    obtain ⟨_,⟨_,_,_,_,ev,_,eq⟩,⟨t,q,r,y,issue,yes⟩,_⟩ := S.previous ha x n.isLt
    have id := ev.symm.trans issue
    simp only [Event.own.injEq,Ev.issue.injEq,AsyncOp.tryCancel.injEq] at id
    rw [id.1,id.2.1] at eq
    obtain ⟨_,_,_,hn,_,_,_,_,_,ans⟩ := he
    obtain ⟨b,j,rfl,_,atB⟩ := Prog.own_name hn issue
    exact ⟨(t,b),eq,y,r,j,atB,ans ▸ yes⟩
  choose f mark ok using prev
  have inj : Function.Injective f := by
    intro n j eq
    apply Fin.ext
    rw [← mark n,← mark j,eq]
  have le := hs.cancels_card (I := Finset.univ.image f) all (by
    intro b hb
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hb
    exact ok n)
  simpa [Finset.card_image_of_injective _ inj] using le

end Exec.Serial

end Lachesis

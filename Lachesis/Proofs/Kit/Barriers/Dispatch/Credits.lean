import Proofs.Kit.Protocol.Plan

/-!
# Reconstruct the turns of a mailbox from two barrier counts

Each send fills the mailbox once. Each consumer acknowledges that turn
before the mailbox can be reused. A count shared by all waits of the
same ordinal rules out counting a later turn by execution precedence.
Only the sends up to the requested bound need to be unique.
-/

namespace Lachesis.Flow.Barriers.Mailbox

variable {I : Ids} [I.One] {E K : Type} [Fintype K]

structure Handshake (G : Exec I E) (M : Nat) (ack : K → Nat → E → Prop)
    (send full empty : Nat → E → Prop) : Prop where
  ack_unique : ∀ {l i a b}, ack l i a → ack l i b → a = b
  send_unique : ∀ {i a b}, i < M → send i a → send i b → a = b
  ack_after : ∀ {l i a}, ack l i a → ∀ m, m ≤ i+1 → 0 < m → ∃ q, full m q ∧ G.Before q a
  send_after : ∀ {i a}, send i a → ∀ m, m ≤ i → 0 < m → ∃ q, empty m q ∧ G.Before q a
  empty_count : ∀ {m q}, empty m q → ∃ S : Finset E, Fintype.card K * m ≤ S.card ∧
    ∀ a ∈ S, (∃ l i, ack l i a) ∧ ∀ t, empty m t → G.Before a t ∧ G.Sync a t
  full_count : ∀ {m q}, full m q → ∃ S : Finset E, m ≤ S.card ∧
    ∀ a ∈ S, (∃ i, send i a) ∧ ∀ t, full m t → G.Before a t ∧ G.Sync a t

namespace Handshake

/-- Give each event one of its labels. If each label can belong to only
one event, a set as large as the label space contains every label. -/
private theorem labels {A : Type} [Fintype A] {S : Finset E} (R : A → E → Prop)
    (unique : ∀ {k a b}, R k a → R k b → a = b) (assign : ∀ a ∈ S, ∃ k, R k a) :
    S.card ≤ Fintype.card A ∧ (Fintype.card A ≤ S.card → ∀ k, ∃ a ∈ S, R k a) := by
  classical
  choose key mark using fun a : S => assign a a.property
  have inj : Function.Injective key := by
    intro a b eq
    have ha := mark a
    rw [eq] at ha
    exact Subtype.ext (unique ha (mark b))
  have le := Fintype.card_le_of_injective key inj
  rw [Fintype.card_coe] at le
  refine ⟨le,?_⟩
  intro ge k
  have card := (Fintype.card_coe S).trans (le.antisymm ge)
  obtain ⟨a,rfl⟩ := ((Fintype.bijective_iff_injective_and_card key).mpr ⟨inj,card⟩).2 k
  exact ⟨a,a.property,mark a⟩

variable {G : Exec I E} {M m : Nat} {ack : K → Nat → E → Prop}
  {send full empty : Nat → E → Prop} {q : E}
  (H : Handshake G M ack send full empty)

include H

private theorem send_bound {S : Finset E} (bound : m ≤ M) (early : ∀ a ∈ S, ∃ i < m, send i a) :
    S.card ≤ m ∧ (m ≤ S.card → ∀ i < m, ∃ a ∈ S, send i a) := by
  have h := labels (S := S) (fun i : Fin m => send i.val)
    (fun {i a b} x y => H.send_unique (i.isLt.trans_le bound) x y) (by
      intro a ha
      obtain ⟨i,hi,tx⟩ := early a ha
      exact ⟨⟨i,hi⟩,tx⟩)
  rw [Fintype.card_fin] at h
  exact ⟨h.1,fun ge i hi => h.2 ge ⟨i,hi⟩⟩

/-- A late acknowledgment would already have acquired at least m+1
sends. Each would have to precede the empty wait at m, leaving only
m possible turns for those sends. -/
theorem acks (adm : G.Admitted) (ret : empty m q) (bound : m ≤ M) (l : K) (i : Nat) (lt : i < m) :
    ∃ a, ack l i a ∧ G.Before a q ∧ G.Sync a q := by
  obtain ⟨S,size,seen⟩ := H.empty_count ret
  have early : ∀ a ∈ S, ∃ k : K × Fin m, ack k.1 k.2.val a := by
    intro a ha
    obtain ⟨⟨lane,j,event⟩,before⟩ := seen a ha
    by_cases hj : j < m
    · exact ⟨(lane,⟨j,hj⟩),event⟩
    obtain ⟨r,read,ra⟩ := H.ack_after event (m+1) (by omega) (Nat.succ_pos _)
    obtain ⟨T,enough,sent⟩ := H.full_count read
    have prior : ∀ x ∈ T, ∃ k < m, send k x := by
      intro x hx
      obtain ⟨⟨k,tx⟩,all⟩ := sent x hx
      refine ⟨k,?_,tx⟩
      by_contra late
      obtain ⟨t,wait,tx'⟩ := H.send_after tx m (by omega) (by omega)
      exact adm.time.1 a (((before t wait).1.trans tx').trans ((all r read).1.trans ra))
    exact (Nat.not_succ_le_self m (enough.trans (H.send_bound bound prior).1)).elim
  have complete := (labels (fun k : K × Fin m => ack k.1 k.2.val)
    (fun x y => H.ack_unique x y) early).2
  obtain ⟨a,ha,event⟩ := complete (by simpa only [Fintype.card_prod,Fintype.card_fin] using size)
    (l,⟨i,lt⟩)
  exact ⟨a,event,(seen a ha).2 q ret⟩

/-- A send counted at m cannot have waited on the mailbox's reuse
at m. That wait acquires the last acknowledgment, which in turn has
already waited for the very send being counted. -/
theorem sends [Nonempty K] (adm : G.Admitted) (ret : full m q) (bound : m ≤ M) (i : Nat) (lt : i < m) :
    ∃ a, send i a ∧ G.Before a q ∧ G.Sync a q := by
  obtain ⟨S,size,seen⟩ := H.full_count ret
  have prior : ∀ a ∈ S, ∃ j < m, send j a := by
    intro a ha
    obtain ⟨⟨j,tx⟩,before⟩ := seen a ha
    refine ⟨j,?_,tx⟩
    by_contra late
    obtain ⟨t,wait,ta⟩ := H.send_after tx m (by omega) (by omega)
    obtain ⟨lane⟩ := ‹Nonempty K›
    obtain ⟨b,event,bt,_⟩ := H.acks adm wait bound lane (m-1) (by omega)
    obtain ⟨r,read,rb⟩ := H.ack_after event m (by omega) (by omega)
    exact adm.time.1 a (((before r read).1.trans rb).trans (bt.trans ta))
  obtain ⟨a,ha,tx⟩ := (H.send_bound bound prior).2 size i lt
  exact ⟨a,tx,(seen a ha).2 q ret⟩

#print axioms acks
#print axioms sends

end Handshake
end Lachesis.Flow.Barriers.Mailbox

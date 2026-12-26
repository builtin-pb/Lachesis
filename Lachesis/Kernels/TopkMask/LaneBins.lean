import Kernels.TopkMask.LaneRelease

/-! # Coverage and uniqueness of the 3 × 256 final stores

In the winning CTA, lane b clears bin b of each of the three slots.
Uniqueness follows by identifying the leader seen by each lane, the
lane within its block and the single event in the indexed store.
-/

namespace Lachesis.TopkMask.History
open Front Exec
variable {S : Launches} {H : History S} {κ : Fin S.launches.length}
    {raw fp : List (Option Nat × Loc)} {A : Finset H.E} {phase cta : H.E → Nat}
    {N g d n : Nat} {T : ∀ t, H.Trace t} {F : ∀ t, (T t).Finish}
    {t u : S.Thread} {z w : H.E}

structure Cleared (H : History S) (κ : Fin S.launches.length) (g : Nat)
    (T : ∀ t, H.Trace t) (F : ∀ t, (T t).Finish) (d n : Nat) (t : S.Thread) (z : H.E) : Prop where
  launch : t.1 = κ
  group : t.2.1.val/3 = g
  lane : t.2.2.val = n
  clear : Reset.clears (F t).reply
  event : H.X.ev z = .own t (t,(T t).path.pos ((T t).seq.endPos + ((F t).flagPos+1+d))) 0
    (.acc ⟨stateWord t (4*t.2.2.val + 1024*d),.write .weak 0⟩)

theorem Cleared.word (c : H.Cleared κ g T F d n t z) :
    H.Word z t 0 (3104*g + (4*n + 1024*d)) ∧ H.X.wv z = .num 0 := by
  have h := H.word_of_write (a := 0)
    (o := 3104*(t.2.1.val/3)+(4*t.2.2.val + 1024*d)) c.event
  rwa [c.group,c.lane] at h

namespace Exits
variable (X : H.Exits κ g T F A phase cta N) (P : H.Group κ raw fp A phase cta N)

include X P

theorem cleared (hd : d < 3) (hn : n < 256) : ∃ t z, H.Cleared κ g T F d n t z := by
  obtain ⟨u,hu,gu,_,cu⟩ := X.winner P
  obtain ⟨t,ht,hg,hc,lane⟩ := H.group_thread κ X.valid
    (Nat.mod_lt u.2.1.val (by decide : 0 < 3)) (by omega : n < 1024)
  have ct := X.transfer hu ht (by omega) cu
  have get := (F t).bin_get ct (by omega) hd
  obtain ⟨z,hz⟩ := X.performed ht get (x := .acc
    ⟨stateWord t (4*t.2.2.val + 1024*d),.write .weak 0⟩) rfl
  exact ⟨t,z,ht,hg,lane,ct,hz⟩

end Exits

namespace Group
variable (P : H.Group κ raw fp A phase cta N)
    (winning : ∀ {i j u e}, H.Cleared κ g T F i j u e →
      ∃ a ∈ A, H.X.rv a = .num (3*N-1) ∧ cta a = u.2.1.val%3)

include P winning

theorem same_block {d' n' : Nat}
    (c : H.Cleared κ g T F d n t z) (c' : H.Cleared κ g T F d' n' u w) :
    t.2.1.val = u.2.1.val := by
  obtain ⟨a,ha,ra,ca⟩ := winning c
  obtain ⟨b,hb,rb,cb⟩ := winning c'
  have eq := P.meetings.only_winner H.ok ha hb (ra.trans rb.symm)
  have := ca.symm.trans ((congrArg cta eq).trans cb)
  have := c.group
  have := c'.group
  omega

theorem unique_clear (hd : d < 3) (hn : n < 256)
    (c : H.Cleared κ g T F d n t z) (c' : H.Cleared κ g T F d n u w) : z = w := by
  have same := P.same_block winning c c'
  have eq := thread_inj t (c.launch.trans c'.launch.symm) same (c.lane.trans c'.lane.symm)
  subst u
  have get := (T t).reset_get ((F t).bin_get c.clear (by rw [c.lane]; exact hn) hd)
  obtain ⟨i,hi,_,_,_,_,pos,_⟩ := (T t).cover c.event
  have index := (T t).path.inc.injective pos
  rw [index] at hi
  exact H.one_event ((T t).get hi get) rfl c.event c'.event

end Group
end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.Exits.cleared
#print axioms Lachesis.TopkMask.History.Group.unique_clear

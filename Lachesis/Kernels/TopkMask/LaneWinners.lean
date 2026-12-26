import Kernels.TopkMask.LaneExits

/-! # The last ticket and the clearing block

All three final marks lie in the same three-ticket interval. Their
tickets are distinct. The highest ticket is therefore present and
decides which of the three CTAs clears the state.
-/

namespace Lachesis.TopkMask.History
open Front Exec Classical
variable {S : Launches} {H : History S} {κ : Fin S.launches.length}
    {raw word : List (Option Nat × Loc)} {A : Finset H.E} {phase cta : H.E → Nat}
    {N g : Nat} {T : ∀ t, H.Trace t} {F : ∀ t, (T t).Finish}
    {t u : S.Thread} {a : H.E}

theorem Group.covered {m : Nat} (P : H.Group κ raw word A phase cta N)
    (marks : ∀ c < 3, ∃ a ∈ A, phase a + 1 = m ∧ cta a = c) : 3*m ≤ A.card := by
  choose a h using (show ∀ c : Fin 3, ∃ a ∈ A, phase a + 1 = m ∧ cta a = c.val from
    fun c => marks c c.isLt)
  have low (c) : 3*(m-1) ≤ H.X.rank A (a c) := by
    have := (P.meetings.marks H.ok).phase_of (h c).1
    have := (h c).2.1
    omega
  have fit : (Finset.univ : Finset (Fin 3)).card ≤
      (Finset.range (A.card - 3*(m-1))).card := by
    refine Finset.card_le_card_of_injOn (fun c => H.X.rank A (a c) - 3*(m-1)) ?_ ?_
    · intro c _
      apply Finset.mem_range.mpr
      dsimp only
      have := MbWord.rank_lt_card (h c).1 H.ok
      have := low c
      omega
    · intro c _ d _ eq
      dsimp only at eq
      have := low c
      have := low d
      have same := P.counter.unique H.ok (h c).1 (h d).1 (by omega)
      exact Fin.ext ((h c).2.2.symm.trans ((congrArg cta same).trans (h d).2.2))
  simp at fit
  omega

theorem Group.full (P : H.Group κ raw word A phase cta N)
    (marks : ∀ c < 3, ∃ a ∈ A, phase a + 1 = N ∧ cta a = c) : A.card = 3*N := by
  exact Nat.le_antisymm P.card (P.covered marks)

namespace Exits
variable (X : H.Exits κ g T F A phase cta N) (P : H.Group κ raw word A phase cta N)

include X in
theorem performed {j pc : Nat} {r : Record} {x : Ev (Option Nat × Loc)}
    (ht : t.1 = κ) (hit : (T t).seq.done[j]? = some (pc,r))
    (own : (r.own[0]?).bind (·[0]?) = some x) :
    ∃ e, H.X.ev e = .own t (t,(T t).path.pos ((T t).seq.endPos+j)) 0 x := by
  have get := (T t).reset_get hit
  have live : (T t).seq.endPos+j < (T t).path.count := by
    rw [X.whole t ht]
    exact (List.getElem?_eq_some_iff.mp get).1
  exact X.present t ht ((T t).ownAt_of live get own)

include X P

theorem final_mark (ht : t.1 = κ) (hg : t.2.1.val/3 = g) (lead : t.2.2.val = 0) :
    ∃ a ∈ A, phase a + 1 = N ∧ cta a = t.2.1.val % 3 ∧
      (Reset.clears (F t).reply ↔ H.X.rv a = .num (3*N-1)) := by
  obtain ⟨n,transfer,marks⟩ := X.leader t ht hg lead
  obtain ⟨a,ha⟩ := X.performed ht ((F t).mark_get lead) (x := (F t).markEvent) rfl
  obtain ⟨mem,p,c⟩ := marks _ ha
  refine ⟨a,mem,p,c,?_⟩
  have rv : Loaded 4 (H.X.rv a) (F t).old := by
    rw [rv,acc?,ha]
    exact Val.loads _ _ _
  rw [←n]
  exact P.counter.flag (m := ((T t).seq.atRow (T t).seq.count).phase) H.ok mem (by rw [n]; exact P.small) rv transfer

theorem each (c : Nat) (hc : c < 3) :
    ∃ a ∈ A, phase a + 1 = N ∧ cta a = c := by
  obtain ⟨t,ht,hg,hc,lead⟩ := H.group_thread κ X.valid hc (by decide : 0 < 1024)
  obtain ⟨a,ha,p,h,_⟩ := X.final_mark P ht hg lead
  exact ⟨a,ha,p,h.trans hc⟩

theorem winner : ∃ t : S.Thread, t.1 = κ ∧ t.2.1.val/3 = g ∧
    t.2.2.val = 0 ∧ Reset.clears (F t).reply := by
  have size := P.full (X.each P)
  obtain ⟨_,_,p,_⟩ := X.each P 0 (by decide)
  obtain ⟨a,ha,rank⟩ := P.counter.all_tickets H.ok (3*N-1) (by omega)
  obtain ⟨t,ht,hg,hc,lead⟩ := H.group_thread κ X.valid (P.tag _ ha).2 (by decide : 0 < 1024)
  obtain ⟨b,hb,p',c,iff⟩ := X.final_mark P ht hg lead
  have := (P.meetings.marks H.ok).phase_of ha
  have eq : b = a := P.once b hb a ha (by omega) (c.trans hc)
  refine ⟨t,ht,hg,lead,iff.mpr ?_⟩
  rw [eq,P.counter.reads H.ok ha,rank]

theorem unique (ht : t.1 = κ) (hg : t.2.1.val/3 = g) (lt : t.2.2.val = 0)
    (ct : Reset.clears (F t).reply)
    (hu : u.1 = κ) (hg' : u.2.1.val/3 = g) (lu : u.2.2.val = 0)
    (cu : Reset.clears (F u).reply) : t = u := by
  obtain ⟨a,ha,_,ca,yes⟩ := X.final_mark P ht hg lt
  obtain ⟨b,hb,_,cb,yes'⟩ := X.final_mark P hu hg' lu
  have eq := P.meetings.only_winner H.ok ha hb ((yes.mp ct).trans (yes'.mp cu).symm)
  have := ca.symm.trans ((congrArg cta eq).trans cb)
  exact thread_inj t (ht.trans hu.symm) (by omega) (lt.trans lu.symm)

end Exits
end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.Exits.winner
#print axioms Lachesis.TopkMask.History.Exits.unique

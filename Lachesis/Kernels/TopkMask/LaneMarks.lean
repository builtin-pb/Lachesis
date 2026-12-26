import Kernels.TopkMask.LaneBins
import Kernels.TopkMask.FlagOrder
import Kernels.TopkMask.RangeGlobal

/-! # The ticket observed by a clearing thread

A store after the flag load implies the leader's mark, even when the
execution ends in a stall. The flag transfer identifies the ticket
within any coherent prefix containing that mark. -/

namespace Lachesis.TopkMask.History
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {κ : Fin S.launches.length}
    {raw fp : List (Option Nat × Loc)} {A : Finset H.E} {phase cta : H.E → Nat}
    {N g d n : Nat} {T : ∀ t, H.Trace t} {F : ∀ t, (T t).Finish}
    {t u : S.Thread} {e : H.E} {j k : Nat} {x : Ev (Option Nat × Loc)}

def FinalMarks (H : History S) (κ : Fin S.launches.length) (g : Nat)
    (T : ∀ t, H.Trace t) (F : ∀ t, (T t).Finish)
    (A : Finset H.E) (phase cta : H.E → Nat) (N : Nat) : Prop :=
  ∀ {t : S.Thread} {a : H.E}, t.1 = κ → t.2.1.val / 3 = g → t.2.2.val = 0 →
    H.X.ev a = .own t (t,(T t).path.pos ((T t).seq.endPos+2)) 0 (F t).markEvent →
    ((T t).seq.atRow (T t).seq.count).phase + 1 = N ∧
      a ∈ A ∧ phase a + 1 = N ∧ cta a = t.2.1.val % 3

theorem Trace.Finish.after_read {U : H.Trace t} (G : U.Finish)
    (he : H.X.ev e = .own t (t,U.path.pos (U.seq.endPos+j)) k x)
    (lt : G.flagPos < j) :
    U.seq.endPos+G.flagPos < U.path.count ∧
      ∃ f, H.X.ev f = .own t (t,U.path.pos (U.seq.endPos+G.flagPos)) 0
        (.acc ⟨Reset.flag t,.read .weak .ret (G.reply.1.own 0)⟩) ∧ H.X.po f e := by
  obtain ⟨i,hi,_,_,_,_,pos,_⟩ := U.cover he
  rw [U.path.inc.injective pos] at hi
  have le := Nat.add_lt_add_left lt U.seq.endPos
  exact ⟨le.trans hi, U.prior hi he (.inl le) (U.reset_get G.read_get) (l := 0) rfl⟩

namespace FinalMarks
variable (M : H.FinalMarks κ g T F A phase cta N)
include M

theorem elected (clean : ¬H.X.Failed) (small : 3*N ≤ 318)
    (ht : t.1 = κ) (hg : t.2.1.val/3 = g)
    (hu : u.1 = t.1) (hb : u.2.1.val = t.2.1.val) (lead : u.2.2.val = 0)
    (he : H.X.ev e = .own t (t,(T t).path.pos ((T t).seq.endPos+j)) k x)
    (lt : (F t).flagPos < j) (clear : Reset.clears (F t).reply) :
    ∃ a ∈ A, H.X.ev a = .own u (u,(T u).path.pos ((T u).seq.endPos+2)) 0 (F u).markEvent ∧
      cta a = t.2.1.val%3 ∧
      ∀ (word : List (Option Nat × Loc)) (B : Finset H.E), Counter H.X word B → a ∈ B →
        H.X.rv a = .num (3*N-1) := by
  obtain ⟨_,f,hf,_⟩ := (F t).after_read he lt
  obtain ⟨seen,_,store⟩ := (F u).stored (F t) lead clean hu hb hf
  obtain ⟨a,ha,_⟩ := (T u).prior seen store (.inl (by omega))
    ((T u).reset_get ((F u).mark_get lead)) (k' := 0) (l := 0) (x' := (F u).markEvent) rfl
  obtain ⟨n,mem,_,c⟩ := M (hu.trans ht) (by rw [hb,hg]) lead ha
  refine ⟨a,mem,ha,by rw [c,hb],?_⟩
  intro word B C h
  have transfer := (F u).transfer (F t) lead clean hu hb hf ((F t).reply.2.num 0)
  have rv : Loaded 4 (H.X.rv a) (F u).old := by
    rw [rv,acc?,ha]
    exact Val.loads _ _ _
  rw [←n]
  exact (C.flag (m := ((T u).seq.atRow (T u).seq.count).phase) H.ok h
    (by rw [n]; exact small) rv transfer).mp clear

theorem winning (P : H.Group κ raw fp A phase cta N) (clean : ¬H.X.Failed)
    (c : H.Cleared κ g T F d n t e) :
    ∃ a ∈ A, H.X.rv a = .num (3*N-1) ∧ cta a = t.2.1.val%3 := by
  obtain ⟨u,hu,hb,lead⟩ := H.leader_exists t
  obtain ⟨a,ha,_,pos,ticket⟩ :=
    M.elected clean P.small c.launch c.group hu hb lead c.event (by omega) c.clear
  exact ⟨a,ha,ticket _ _ P.counter ha,pos⟩

theorem exits (clean : ¬H.X.Failed) (valid : g < groups S.launches[κ].ℓ)
    (present : ∀ t : S.Thread, t.1 = κ → H.Present t)
    (whole : ∀ t : S.Thread, t.1 = κ → (T t).path.count = (T t).seq.full.length) :
    H.Exits κ g T F A phase cta N := by
  refine ⟨valid,present,whole,H.uniform_flag clean,?_⟩
  intro t ht hg lead
  have mark := (T t).reset_get ((F t).mark_get lead)
  have read := (T t).reset_get (F t).read_get
  obtain ⟨a,ha⟩ := present t ht ((T t).ownAt_of
    (by rw [whole t ht]; exact (List.getElem?_eq_some_iff.mp mark).1)
    mark (k := 0) (l := 0) (x := (F t).markEvent) rfl)
  obtain ⟨f,hf⟩ := present t ht ((T t).ownAt_of
    (by rw [whole t ht]; exact (List.getElem?_eq_some_iff.mp read).1)
    read (k := 0) (l := 0)
    (x := .acc ⟨Reset.flag t,.read .weak .ret ((F t).reply.1.own 0)⟩) rfl)
  exact ⟨(M ht hg lead ha).1,(F t).transfer (F t) lead clean rfl rfl hf ((F t).reply.2.num 0),
    fun _ h => (M ht hg lead h).2⟩

end FinalMarks
end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.FinalMarks.winning
#print axioms Lachesis.TopkMask.History.FinalMarks.exits

import Kernels.TopkMask.LaneReset

/-! # Acquiring the final meeting before clearing the histogram

The leader's acquire fence falls between the mark and the barrier
which passes its flag to the clearing threads. Every bin store thus
follows an acquire of the last ticket at the final schedule label.
-/

namespace Lachesis.TopkMask.History
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {κ : Fin S.launches.length}
    {raw fp : List (Option Nat × Loc)} {A : Finset H.E} {phase cta : H.E → Nat}
    {N g d n : Nat} {T : ∀ t, H.Trace t} {F : ∀ t, (T t).Finish}
    {t u : S.Thread} {e : H.E}

namespace Trace.Finish
variable {U : H.Trace u} (G : U.Finish)
include G

theorem acquire_get (leader : u.2.2.val = 0) :
    U.seq.done[4]? = some (768,⟨[[.fence (.thread .acquire .gpu)]],[]⟩) := by
  rw [G.eq,Reset.wrote,ite_eq_left leader]
  rfl

theorem acquire_weight (lead : u.2.2.val = 0) : weight (U.seq.done.take 4) = 1 := by
  have q := weight.quiet (r := Action.writes .weak [Reset.flag u] [G.value]) Lane.Quiet.writes 767
  rw [weight.one] at q
  change weight (U.seq.done.take (3+1)) = 1
  rw [weight.next (G.store_get lead),G.write_weight lead,q,Nat.add_zero]

theorem fence_path {V : H.Trace t} (J : V.Finish) (clean : ¬H.X.Failed)
    (hu : u.1 = t.1) (hb : u.2.1.val = t.2.1.val) (lead : u.2.2.val = 0)
    {j : Nat} {x : Ev (Option Nat × Loc)}
    (he : H.X.ev e = .own t (t,V.path.pos (V.seq.endPos+j)) 0 x)
    (lt : J.flagPos < j) (basic : H.X.tcgen05 e = false) :
    ∃ y, H.X.ev y = .own u (u,U.path.pos (U.seq.endPos+4)) 0
      (.fence (.thread .acquire .gpu)) ∧ H.X.BasePath y e := by
  obtain ⟨seen,_,hf,_⟩ := J.after_read he lt
  have le : V.lastBar+1 < H.barIndex t (V.path.pos (V.seq.endPos+j)) := by
    refine lt_of_lt_of_le ?_ (H.barIndex_mono t (V.path.inc (Nat.add_lt_add_left lt V.seq.endPos)).le)
    rw [V.reset_clock clean seen hf J.read_weight (by decide)]
    omega
  obtain ⟨done,y,hy⟩ := U.reset_prior V clean hu hb he le (G.acquire_get lead)
    Lane.Quiet.fence (b := 0) (l := 0) (y := .fence (.thread .acquire .gpu)) rfl
    (G.acquire_weight lead) (by decide)
  have no := U.not_bar done (U.reset_get (G.acquire_get lead)) Lane.Quiet.fence
  refine ⟨y,hy,H.bar_path hy he hu hb ?_ no (tb := basic)⟩
  rwa [U.reset_clock clean done hy (G.acquire_weight lead) (by decide),U.lastBar_eq V hu hb]

end Trace.Finish

theorem FinalMarks.acquired {state count : Nat} {ordinary : Nat → Bool}
    (M : H.FinalMarks κ g T F A phase cta N)
    (P : H.Group κ raw fp A phase cta N) (clean : ¬H.X.Failed)
    (source : raw = (List.range 4).map fun b => (some κ.val,.heap 0 (3104*g+3080+b)))
    (hc : Call state κ.val S.launches[κ])
    (total : N = Radix.meetingsBefore ordinary count + 1)
    (c : H.Cleared κ g T F d n t e) :
    (P.schedule ordinary (some state)).Acquired (5*count) e := by
  obtain ⟨u,hu,hb,lead⟩ := H.leader_exists t
  obtain ⟨a,mem,ha,_,ticket⟩ :=
    M.elected clean P.small c.launch c.group hu hb lead c.event (by omega) c.clear
  obtain ⟨basic,proxy⟩ := state_basic c.event
  obtain ⟨y,hy,path⟩ := (F u).fence_path (F t) clean hu hb lead c.event (by omega) basic
  have call : Call state t.1.val S.launches[t.1] := by obtain rfl := c.launch; exact hc
  refine ⟨proxy,state_address call c.event,5*count,le_rfl,y,Or.inr ?_,path⟩
  have po := H.po ha hy (.inl ((T u).path.inc (by omega)))
  have launch := hu.trans c.launch
  have group := (congrArg (·/3) hb).trans c.group
  unfold Trace.Finish.markEvent at ha
  rw [stateWord,group,congrArg Fin.val launch,←source] at ha
  change H.WinsReset κ raw A (Radix.meeting ordinary (5*count)) y
  rw [Radix.first_meeting]
  refine ⟨a,mem,?_,u,launch,⟨_,_,_,ha⟩,_,_,hy,po⟩
  rw [←total]
  exact ticket _ _ P.counter mem

end Lachesis.TopkMask.History
#print axioms Lachesis.TopkMask.History.FinalMarks.acquired

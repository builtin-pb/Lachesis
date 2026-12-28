import Kernels.FA4Backward.Main.PortBasic
import Kernels.FA4Backward.Main.PortEvent
import Kernels.FA4Backward.Main.Plan
import Kernels.FA4Backward.Main.PulseTagged
import Kernels.FA4Backward.Main.PulseReceipt
import Kernels.FA4Backward.Main.LoadReadTagged
import Kernels.FA4Backward.Main.LoadReadLabel

/-! # Routing the event of a role instruction

A negative label excludes the word even for an asynchronous event.
The first byte of the word determines the destination and offset,
independently of which half of the cluster issued the instruction. -/

namespace Lachesis.Backward.Main.Port
open Front Setup Exec

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {r : Record} {i j m c d p q : Nat} {a : Act} {e : H.E}

theorem same (eq : sharedBytes c p 8 = sharedBytes d q 8) : c = d ∧ p = q := by
  have h := congrArg (fun xs : List Place => xs[0]?) eq
  rw [sharedBytes_get (by decide : 0 < 8),sharedBytes_get (by decide : 0 < 8)] at h
  simpa [FA4Causal.sm_eq] using h

theorem eligible (hp : p ∈ Init.offsets) :
    p ∈ Load.offsets ∨ p ∈ Pulse.offsets := by
  simp [Init.offsets,Load.offsets,Pulse.offsets] at hp ⊢
  omega

theorem not_off {xs : List Nat} (hp : p ∈ xs) (form : shape t a m r)
    (hr : (H.runs t)[i]? = some r) (ev : AtIssue H t i e)
    (flag : key H e = some true) (fp : H.X.fp e = sharedBytes c p 8) (no : Off xs t a) :
    False := by
  have good := performed ev hr (off no form)
  rw [flag,fp] at good
  obtain ⟨_,_,away,eq⟩ := good
  exact away ((same eq).2 ▸ hp)

theorem safe_role (h : Active D t) (form : shape t a m r)
    (inRole : (role D t)[i]? = some a)
    (entry : (actions D t)[(Load.lead D t).length+i]? = some a) :
    Good (· ∈ Init.offsets) 1024 r := by
  rcases Pulse.tagged h inRole with no|label
  · exact action h entry form no
  refine action (xs:=[]) h entry form ?_
  generalize (Load.lead D t).length+i = n at label
  cases label with
  | once | test => exact .poll (by simp)
  | post => exact .signal (by simp)
  | exchange => exact .peer (by simp)
  | commit => exact .report (by simp)

theorem receipt (h : Active D t)
    (emb : (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (entry : (actions D t)[j]? = some a)
    (inRole : (role D t)[i]? = some a) (loc : j = (Load.lead D t).length+i)
    (hr : (H.runs t)[pos t j]? = some r) (form : shape t a m r)
    (ev : AtIssue H t (pos t j) e) (flag : key H e = some true) (hp : p ∈ Init.offsets)
    (fp : H.X.fp e = sharedBytes c p 8) :
    Receipt D H pos t j e c p (plan D H pos).arr (plan D H pos).wait := by
  subst j
  have lo : (prologue D t).length ≤ (Load.lead D t).length+i := by
    rw [Load.lead,List.length_append]
    omega
  rcases eligible hp with ld|pu
  · have label := (Load.tagged h inRole).resolve_left (not_off ld form hr ev flag fp)
    obtain ⟨d,q,_,rec'⟩ := label.receipt emb lo hr form ev (.inl (obj flag))
    obtain ⟨rfl,rfl⟩ := same (fp.symm.trans rec'.fp)
    exact rec'.map (fun ⦃_ _ _ _⦄ h => .inl h) (fun ⦃_ _ _⦄ h => .inl h)
  have label := (Pulse.tagged h inRole).resolve_left (not_off pu form hr ev flag fp)
  obtain ⟨d,q,_,rec'⟩ := label.receipt h lo emb entry hr form ev (.inl (obj flag))
  obtain ⟨rfl,rfl⟩ := same (fp.symm.trans rec'.fp)
  exact rec'.map (fun ⦃_ _ _ _⦄ h => .inr (.inl h)) (fun ⦃_ _ _⦄ h => .inr (.inl h))

end Lachesis.Backward.Main.Port
#print axioms Lachesis.Backward.Main.Port.receipt

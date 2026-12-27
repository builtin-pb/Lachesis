import Kernels.MoeDispatch.Finish.Access
import Kernels.MoeDispatch.Combine.Hit

/-! # Projection onto global accesses, including short dispatches -/

namespace Lachesis.Dispatch.Finish
open Front Exec
open Combine (Hit)

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {i k base j m n : Nat} {a : Data} {e : H.E} {rc : Record}

private theorem field (hk : t.1.val/8%6 = 1) {o v : Nat}
    (hit : Hit H t i k e (Send.field (S:=S) t.1 o 8 v)) : False :=
  hit.param (List.mem_of_getElem? (i:=1) (by rw [H.contract.call,hk]; rfl))

private theorem meeting {pc x : Nat} {v : Told} {ord : Bool} (bad : Bool)
    (hit : Hit H t i k e ⟨rendezvous (S:=S) t m pc x v ord ++ if bad then [[.fail]] else [],[]⟩) :
    False := by
  obtain ⟨st,y,hs,hy,_,b,hb,sp⟩ := hit
  rcases List.mem_append.mp (List.mem_of_getElem? hs) with h|h
  · apply Combine.private_space (t:=t) _ sp
    simp [rendezvous] at h
    rcases h with rfl|rfl <;> simp at hy
    · rcases hy with rfl|rfl <;> obtain rfl := List.mem_singleton.mp hb <;> simp only [History.meet,Combine.Static.internal]
    · subst y
      obtain rfl := List.mem_singleton.mp hb
      simp only [History.meet,Combine.Static.internal]
  cases bad <;> simp at h
  subst st
  obtain rfl := List.mem_singleton.mp hy
  contradiction

private theorem count_access (hk : t.1.val/8%6 = 1)
    (hit : Hit H t i k e rc) (yes : a.bid.chosen)
    (mem : (i,rc) ∈ a.count.records (S:=S) t.1 C (countAt base n t.2.2.val) (t.1.val%8) t.2.2.val) :
    Access H t base n a i k e := by
  rw [Count.records] at mem
  split at mem
  case isFalse => contradiction
  rename_i live
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨_,rfl⟩|⟨pos,rfl⟩|⟨_,rfl⟩|⟨pos,rfl⟩|⟨_,rfl⟩|⟨pos,rfl⟩
  · exact (field hk hit).elim
  · exact .countPhase live yes pos hit.singleton.1 hit.singleton.2
  · exact (field hk hit).elim
  · exact .sent live yes pos hit.singleton.1 hit.singleton.2
  · exact (field hk hit).elim
  · exact .received live yes pos hit.singleton.1 hit.singleton.2

private theorem flag_access (hk : t.1.val/8%6 = 1)
    (hit : Hit H t i k e rc) (yes : a.bid.chosen) (warp : t.2.2.val < 32)
    (mem : (i,rc) ∈ a.flag.records (S:=S) t.1 C (postAt base n t.2.2.val) (t.1.val%8) t.2.2.val) :
    Access H t base n a i k e := by
  simp only [Flag.records,List.mem_append] at mem
  rcases mem with (phase|pair)|acquire
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at phase
    rcases phase with ⟨_,rfl⟩|⟨pos,rfl⟩|⟨_,rfl⟩
    · exact (field hk hit).elim
    · exact .flagPhase warp yes pos hit.singleton.1 hit.singleton.2
    · exact (hit.empty rfl).elim
  · split at pair
    case isFalse => contradiction
    rename_i live
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pair
    rcases pair with ⟨_,rfl⟩|⟨pos,rfl⟩|⟨_,rfl⟩|⟨pos,rfl⟩
    · exact (field hk hit).elim
    · exact .signal live yes pos hit.singleton.1 hit.singleton.2
    · exact (field hk hit).elim
    obtain ⟨st,x,hs,hx,ev,_⟩ := hit
    rcases k with _|_|k
    · cases hs
      obtain rfl := List.mem_singleton.mp hx
      exact .poll live yes pos (.inl ⟨rfl,rfl⟩) ev
    · cases hs
      obtain rfl := List.mem_singleton.mp hx
      exact .poll live yes pos (.inr ⟨rfl,rfl⟩) ev
    · simp [spin] at hs
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp acquire)
    exact (hit.empty rfl).elim

set_option maxRecDepth 6000 in
theorem access (hk : t.1.val/8%6 = 1) (hit : Hit H t i k e rc)
    (mem : (i,rc) ∈ a.records (S:=S) t C base j (t.1.val%8) n t.2.2.val m) :
    Access H t base n a i k e := by
  simp only [Data.records,List.mem_append] at mem
  rcases mem with (start|body)|exit
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp start)
    exact (hit.empty rfl).elim
  case inr =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp exit)
    exact (hit.empty rfl).elim
  rw [Data.body] at body
  split at body
  case isFalse => contradiction
  rename_i warp
  rcases List.mem_append.mp body with bid|win
  · rw [Bid.records] at bid
    rcases List.mem_append.mp bid with ticket|pick
    · rw [arrival] at ticket
      split at ticket
      case isTrue => contradiction
      rename_i live
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ticket
      rcases ticket with ⟨_,rfl⟩|⟨pos,rfl⟩
      · exact (field hk hit).elim
      · exact .done (by omega) (by omega) pos hit.singleton.1 hit.singleton.2
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp pick)
    rw [shuffle] at hit
    split at hit
    · exact (meeting (ord:=false) (m:=m) (pc:=Site.lastWarp) (v:=a.bid.offers)
        (x:=vote n t.2.2.val a.bid.done) false hit).elim
    · exact (meeting (ord:=false) (m:=m) (pc:=Site.lastWarp) (v:=a.bid.offers)
        (x:=vote n t.2.2.val a.bid.done) true hit).elim
  split at win
  case isFalse => contradiction
  rename_i yes
  simp only [List.mem_append] at win
  rcases win with (hand|count)|flag
  · rw [handoff] at hand
    rcases List.mem_append.mp hand with fence|pass
    · split at fence
      case isFalse => contradiction
      obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp fence)
      exact (hit.empty rfl).elim
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp pass)
    exact (meeting (ord:=true) (m:=m+1) (pc:=Site.passCount) (v:=a.warp) (x:=0) false hit).elim
  · exact count_access hk hit yes count
  · exact flag_access hk hit yes warp flag

end Lachesis.Dispatch.Finish
#print axioms Lachesis.Dispatch.Finish.access

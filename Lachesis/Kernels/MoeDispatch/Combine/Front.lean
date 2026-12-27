import Kernels.MoeDispatch.Combine.Hit

/-! # The phase read, release and poll are all the global events up
to the first barrier. -/

namespace Lachesis.Dispatch.Combine
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {i k : Nat} {e : H.E} {r : Record} {f s : Told} {c : Pick}

set_option maxRecDepth 6000 in
theorem front_access (hc : t.1.val/8%6 = 5) (hit : Hit H t i k e r)
    (mem : (i,r) ∈ admission t.1.val ++ grid (S:=S) t.1 (entry t.1.val) ++
      announce (S:=S) t.1 C (t.1.val%8) t.2.1.val t.2.2.val (entry t.1.val+14) f c s) :
    Access H t i k e := by
  rcases List.mem_append.mp mem with start|send
  · rcases List.mem_append.mp start with entry|grid'
    · unfold admission at entry
      split at entry
      · contradiction
      obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp entry)
      exact (hit.empty rfl).elim
    simp only [grid,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at grid'
    rcases grid' with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    all_goals first | exact (hit.scalar hc (by decide)).elim | exact (hit.empty rfl).elim
  unfold announce at send
  split at send
  case isFalse => contradiction
  rename_i warp
  simp only [List.mem_append] at send
  rcases send with ((phase|signal')|spin')|acquire
  · simp only [phaseRead,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at phase
    rcases phase with ⟨_,rfl⟩|⟨pos,rfl⟩
    · exact (hit.field hc).elim
    obtain ⟨k,ev⟩ := hit.singleton
    exact .phase warp pos k ev
  · split at signal'
    case isFalse => contradiction
    rename_i live
    simp only [signal,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at signal'
    rcases signal' with ⟨_,rfl⟩|⟨_,rfl⟩|⟨pos,rfl⟩
    · exact (hit.field hc).elim
    · exact (hit.empty rfl).elim
    obtain ⟨k,ev⟩ := hit.singleton
    exact .signal (v:=reply f c 0 % 2^32) live.2 live.1 pos k ev
  · split at spin'
    case isFalse => contradiction
    rename_i live
    simp only [poll,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at spin'
    rcases spin' with ⟨_,rfl⟩|⟨pos,rfl⟩
    · exact (hit.field hc).elim
    obtain ⟨st,x,hs,hx,ev,_⟩ := hit
    rcases k with _|_|k
    · cases hs
      obtain rfl := List.mem_singleton.mp hx
      exact .poll live pos (.inl ⟨rfl,rfl⟩) ev
    · cases hs
      obtain rfl := List.mem_singleton.mp hx
      exact .poll live pos (.inr ⟨rfl,rfl⟩) ev
    · simp [spin] at hs
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp acquire)
    exact (hit.empty rfl).elim

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.front_access

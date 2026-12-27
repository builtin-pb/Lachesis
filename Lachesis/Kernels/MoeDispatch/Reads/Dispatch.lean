import Kernels.MoeDispatch.Reads.Reader

/-! # Dispatch reads

The first part reads input bytes and reserves tickets. In the
epilogue the last block can read back its rank's send count. It
also uses the phase word twice, and polls the dispatch flags. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Exchange Send

variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends)
    {t : S.Thread} {m b i k : Nat} {e : H.E}
    (rd : H.X.Reads e) (hit : H.X.In e (byte m b)) (hk : t.1.val/8%6=1)
include rd hit

theorem last_load (g : H.Global t i k e) (act : Finish.Access H t (D.plan t hk).triggerAt
    (C.rows (t.1.val/48) (t.1.val%8)) (D.plan t hk).last i k e) :
    D.Load m b e (Area.atByte C.capacity m b) := by
  have hr : t.1.val%8 < 8 := by omega
  cases act with
  | done _ _ _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    rw [Area.at_done hr hy]
    exact .done hr (by unfold At.done; omega) (by rw [Writes,acc?,ev]; rfl)
  | countPhase _ _ _ _ ev | flagPhase _ _ _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    rw [Nat.zero_add,Area.at_clock hr hy]
    exact .phase hr hy fun U cov =>
      Clock.PhaseRead.other (U.clock cov) rfl (.inl hk) ev (D.past hk g)
  | sent lane won pos st ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    rw [Area.at_sent hr lane hy]
    subst i k
    exact .sent (hk:=hk) rfl lane hy rfl won ev
  | poll lane _ _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    rw [Area.at_dispatch hr lane hy]
    exact .dispatch hr lane hy rfl ⟨t,_,_,_,_,ev⟩
  | _ => rename_i ev; simp [Reads,acc?,ev,Op.reads] at rd

include hk in
theorem dispatch_load (g : H.Global t i k e) : D.Load m b e (Area.atByte C.capacity m b) := by
  have hr : t.1.val%8 < 8 := by omega
  have hj := H.contract.bound t.1
  cases D.access hk g with
  | id _ _ _ ev =>
    obtain ⟨rfl,_,_,_⟩ := H.byte_of (H.heap_own ev (Send.input H t.1 hk (by decide : 2 < 4)).memory) hit
    rw [Area.private_at _ _ _ (by decide : 2 < 7)]
    exact .input hj hr (by decide) rfl
  | add _ _ won _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    have hq := rank_lt won.1
    rw [Area.at_sent hr hq hy]
    exact .add hr hq hy rfl (by rw [Writes,acc?,ev]; rfl)
  | @source d v w _ hd _ _ _ _ ev =>
    obtain ⟨rfl,_,_,_⟩ := H.byte_of (H.heap_own ev (Send.input H t.1 hk hd).memory) hit
    rw [Area.private_at _ _ _ (by omega : d < 7)]
    exact .input hj hr (by omega) rfl
  | finish act => exact D.last_load rd hit hk g act
  | _ => rename_i ev; simp [Reads,acc?,ev,Op.reads] at rd

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.dispatch_load

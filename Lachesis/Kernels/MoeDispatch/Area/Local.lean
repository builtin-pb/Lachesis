import Kernels.MoeDispatch.Area.Writer
import Kernels.MoeDispatch.Launch.Ticket

/-! # Writes by the four local launches -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends)
    {t : S.Thread} {m b i k : Nat} {e : H.E}
    (wr : H.X.Writes e) (hit : H.X.In e (byte m b))
include wr hit

theorem prepare_store (hk : t.1.val/8%6=0) (act : Prepare.Access H t i k e) :
    D.Store m b e (Area.atByte C.capacity m b) := by
  obtain ⟨hb,hu⟩ := H.prepare_dims t hk
  have hr : t.1.val%8 < 8 := by omega
  have idx : t.1.val=Dispatch.launch (t.1.val/48) 0 (t.1.val%8) := by unfold Dispatch.launch; omega
  have keep := act
  cases act with
  | previous _ _ _ _ _ _ ev | phase _ _ _ _ _ ev => simp [Writes,acc?,ev,Op.writes] at wr
  | advance _ _ lane pos step _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    subst i k
    rw [Nat.zero_add,Area.at_clock hr hy]
    apply Store.tick (i:=2*(t.1.val/48))
    refine ⟨t,by rw [prepare_at]; exact idx,by omega,lane,?_⟩
    rw [tickAt,ite_eq_left (show 2*(t.1.val/48)%2=0 by omega)]
    exact ⟨_,ev⟩
  | done _ _ _ _ _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    rw [Area.at_done hr hy]
    exact .reset ⟨_,t,i,k,idx,keep,ev⟩
  | sent _ _ _ _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    rw [Area.at_sent hr hu hy]
    exact .sent hu hy rfl (.inl ⟨_,t,i,k,idx,keep,ev⟩)
  | received _ _ _ _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    rw [Area.at_count hr hu hy]
    exact .count (.inl ⟨hk,keep⟩)

theorem stage_store (hk : t.1.val/8%6=4) (act : Stage.Access H t i k e) :
    D.Store m b e (Area.atByte C.capacity m b) := by
  have hr : t.1.val%8 < 8 := by omega
  have keep := act
  cases act with
  | advance _ _ zero pos step _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    subst i k
    rw [Nat.zero_add,Area.at_clock hr hy]
    apply Store.tick (i:=2*(t.1.val/48)+1)
    refine ⟨t,by rw [stage_at]; unfold Dispatch.launch; omega,zero.1,zero.2,?_⟩
    rw [tickAt,ite_eq_right (show (2*(t.1.val/48)+1)%2≠0 by omega)]
    exact ⟨_,ev⟩
  | send _ _ _ _ _ _ _ _ _ _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    rw [Area.at_returns hr (by omega)]
    exact .returns ev rfl (.inr ⟨hk,keep⟩)
  | _ => rename_i ev; simp [Writes,acc?,ev,Op.writes] at wr

theorem expert_store (hk : t.1.val/8%6=3) (act : Expert.Access H t i k e) :
    D.Store m b e (Area.atByte C.capacity m b) := by
  have hr : t.1.val%8 < 8 := by omega
  have keep := act
  cases act with
  | send _ _ _ _ _ _ ev =>
    split at ev
    next direct =>
      obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
      rw [Area.at_returns hr (by omega)]
      exact .returns ev rfl (.inl ⟨hk,keep⟩)
    next staged =>
      have name : (C.tensors (t.1.val/48) (t.1.val%8) (t.1.val/8%6))[1]? = some 5 := by
        simp [hk,Calls.tensors,staged]
      obtain ⟨rfl,_,_,_⟩ := H.at_tensor ev name hit
      rw [Area.private_at _ _ _ (by decide : 5 < 7)]
      exact .staging hk rfl keep
  | _ => rename_i ev; simp [Writes,acc?,ev,Op.writes] at wr

theorem sanitize_store (hk : t.1.val/8%6=2) (act : Sanitize.Access H t i k e) :
    D.Store m b e (Area.atByte C.capacity m b) := by
  have hr : t.1.val%8 < 8 := by omega
  have keep := act
  cases act with
  | clear _ _ live _ a ha d hd _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    have bound := (H.contract.valid.step _ (H.contract.bound t.1)).2.1
    have hi := (array_byte (c:=C.capacity) (p:=2) (by decide) live
      (by change 16*a+4*d+y < 32; omega : 16*a+4*d+y < width 2)).2
    change _ + _*32 + _ < At.array C.capacity (C.slots (t.1.val/48)) 3 at hi
    have lim := At.array_le (c:=C.capacity) (m:=C.slots (t.1.val/48)) (by decide : 3 ≤ 4) le_rfl
    have lo := At.payload_le C.capacity (C.slots (t.1.val/48)) 2
    rw [At.payload_end] at lim
    rw [Area.at_payload hr (by omega) (by rw [At.payload_end]; omega)]
    exact .payload (by omega) (by rw [At.payload_end]; omega) ev (.inr ⟨hk,rfl,keep⟩)
  | _ => rename_i ev; simp [Writes,acc?,ev,Op.writes] at wr

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.sanitize_store

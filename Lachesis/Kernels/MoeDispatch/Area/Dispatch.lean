import Kernels.MoeDispatch.Area.Writer
import Kernels.MoeDispatch.Send.Cover
import Kernels.MoeDispatch.Launch.Ticket

/-! # All writes in dispatch

The data writes may target arbitrary occupied slots at this point.
For control words, identify the exact update or announcing lane. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Exchange Send
variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends)
    {t : S.Thread} {m b i k : Nat} {e : H.E}
    (wr : H.X.Writes e) (hit : H.X.In e (byte m b)) (hk : t.1.val/8%6=1)
include wr hit

theorem last_store (act : Finish.Access H t (D.plan t hk).triggerAt
    (C.rows (t.1.val/48) (t.1.val%8)) (D.plan t hk).last i k e) :
    D.Store m b e (Area.atByte C.capacity m b) := by
  have hr : t.1.val%8 < 8 := by omega
  have keep := act
  cases act with
  | done lane live pos stage ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    rw [Area.at_done hr hy]
    subst i k
    exact .done (hk:=hk) rfl lane live ⟨_,ev⟩
  | received lane _ _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev lane hit
    rw [Area.at_count lane hr hy]
    exact .count (.inr ⟨hk,keep⟩)
  | signal lane chosen pos stage ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev lane hit
    rw [Area.at_dispatch lane hr hy]
    subst i k
    exact .dispatch (j:=t.1.val/48) hy rfl
      ⟨hr,lane,t,hk,by unfold Dispatch.launch; omega,rfl,chosen,_,ev⟩
  | _ => rename_i ev; simp [Writes,acc?,ev,Op.writes] at wr

include hk in
theorem dispatch_store (g : H.Global t i k e) : D.Store m b e (Area.atByte C.capacity m b) := by
  have hr : t.1.val%8 < 8 := by omega
  have idx : t.1.val=Dispatch.launch (t.1.val/48) 1 (t.1.val%8) := by unfold Dispatch.launch; omega
  have cap := H.contract.valid.step _ (H.contract.bound t.1)
  have act := D.access hk g
  have keep := act
  cases act with
  | id _ _ _ ev | source _ _ _ _ _ _ ev => simp [Writes,acc?,ev,Op.writes] at wr
  | add _ _ won _ stage ev =>
    obtain ⟨rfl,z,hz,rfl⟩ := H.at_buffer ev hr hit
    have hq := rank_lt won.1
    rw [Area.at_sent hr hq hz]
    subst k
    exact .sent hq hz rfl (.inr ⟨_,t,i,_,idx,D.past hk g,ev⟩)
  | @map o v live lane which stage ev =>
    obtain ⟨rfl,z,hz,rfl⟩ := H.at_buffer ev hr hit
    have off : o=At.ranks ∨ o=At.indices C.capacity := which.imp And.left And.left
    have row : t.2.1.val < C.capacity := by
      have := (H.kernel_dims t hk).1
      have := (cap.2.2.1 _ hr).trans cap.2.1
      omega
    rw [Area.at_map hr off row lane hz]
    subst k
    exact .map live rfl lane which hz rfl ev
  | @send w hw d v s q y live same blk lane hd hv hs pos go peer hq ticket hy stage ev =>
    obtain ⟨rfl,z,hz,rfl⟩ := H.at_buffer ev hq hit
    have lim := Send.within (C:=C) hr hd hy
    obtain ⟨le,_⟩ := vecOffset hd (iteration.mp hv)
    have start := At.payload_le C.capacity (C.slots (t.1.val/48)) d
    have last : At.array C.capacity (C.slots (t.1.val/48)) (d+1) ≤
        At.array C.capacity (C.slots (t.1.val/48)) 4 := At.array_le hd le_rfl
    have low : At.payload C.capacity ≤ Send.offset C (t.1.val/48) (t.1.val%8) d y :=
      start.trans (Nat.le_add_right _ _)
    have end_le := cap.2.1
    rw [At.payload_end] at last
    rw [Area.at_payload hq (by omega) (by rw [At.payload_end]; omega)]
    exact .payload (by omega) (by rw [At.payload_end]; omega) ev (.inl ⟨hk,keep⟩)
  | finish ep => exact D.last_store wr hit hk ep

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.dispatch_store

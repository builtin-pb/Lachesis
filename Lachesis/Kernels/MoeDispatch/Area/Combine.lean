import Kernels.MoeDispatch.Area.Writer
import Kernels.MoeDispatch.Combine.StaticWrites
import Kernels.MoeDispatch.Meet.Across
import Kernels.MoeDispatch.Meet.Local

/-! # Combine writes before its replies are known

We need only the announcement and the identity of the output
allocation. The address within that allocation is immaterial for
all the earlier map, ticket and phase reads. -/

namespace Lachesis.Dispatch.History
open Front Exec Exchange Combine

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {m b i k : Nat} {e : H.E} (R : H.Ready)
include R

theorem Ready.early (hk : t.1.val/8%6=5) (P : H.Prefix t (fun _ => True)) : Static.Early P := by
  intro i k x a lo he
  rcases R with all | accept
  · apply through_selection (all t) hk P i lo
    obtain ⟨n,j,eq,ho⟩ := H.own he
    obtain rfl : i = n := (Prod.mk.inj eq).2
    obtain ⟨_,hr,_⟩ := Option.bind_eq_some_iff.mp ho
    exact (List.getElem?_eq_some_iff.mp hr).1
  exact (P.aligned checks_none.guard (accept _ _ P) P.agrees_none).seen he

theorem Ready.post {j s r} (ha : Announced H j s r e) :
    H.X.fp e = globalBytes r (At.combine C.capacity s) 4 := by
  obtain ⟨hs,hr,t,idx,blk,rfl,y,ev⟩ := ha
  have hk : t.1.val/8%6=5 := by unfold Dispatch.launch at idx; omega
  have rank : t.1.val%8=s := by unfold Dispatch.launch at idx; omega
  obtain ⟨P⟩ := H.of_issued t (fun _ => True)
  obtain ⟨p⟩ := prelude P (fun _ _ _ _ => trivial) hk
  have small : t.2.2.val < 32 := by omega
  have lo : entry t.1.val+14+17 < Static.limit (S:=S) t := by
    simp [Static.limit,Combine.checkAt,acquireAt,pollStart,blk,small,hr]
  have at_ := R.early hk P lo ev
  obtain ⟨n,l,eq,h⟩ := H.own ev
  obtain rfl : entry t.1.val+14+17 = n := (Prod.mk.inj eq).2
  rw [ownAt,P.agree _ at_,Option.bind_some,p.store hr blk] at h
  cases l <;> simp at h
  subst y
  rw [← rank]
  exact H.buffer_fp ev hr

theorem Sends.combine_store (D : H.Sends) (wr : H.X.Writes e) (hit : H.X.In e (byte m b))
    (hk : t.1.val/8%6=5) (g : H.Global t i k e) : D.Store m b e (Area.atByte C.capacity m b) := by
  obtain ⟨P⟩ := H.of_issued t (fun _ => True)
  rcases Static.writes (R.early hk P) hk g wr with sig|⟨o,v,he⟩
  · obtain ⟨rfl,y,hy,rfl⟩ := H.byte_of (R.post sig) hit
    rw [Area.at_combine sig.2.1 sig.1 hy]
    exact .combine hy rfl sig
  · have hp : (C.tensors (t.1.val/48) (t.1.val%8) (t.1.val/8%6))[0]? = some 6 := by rw [hk]; rfl
    obtain ⟨rfl,_,_,_⟩ := H.at_tensor he hp hit
    rw [Area.private_at _ _ _ (by decide : 6 < 7)]
    exact .output hk rfl g

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.Sends.combine_store

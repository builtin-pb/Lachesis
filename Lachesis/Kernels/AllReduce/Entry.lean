import Kernels.AllReduce.Actions
import Kernels.AllReduce.Code

/-! # The extra start instruction

Follow the start wait and back-edge only if the launch has predecessors. Both paths enter the decoded body at zero with its special registers. -/

namespace Lachesis.AllReduce
open Front Flow

abbrev Actions := List (Nat × Record)

def entry (k : Nat) : Nat := if k < 8 then 0 else 2
def admission (k : Nat) : Actions := if k < 8 then [] else [(0,⟨[[.asyncWait .start]],[]⟩)]
def initial (xs : List Nat) : Regs := xs.zipIdx.map Prod.swap

private theorem initial_knows {s : State} {xs : List Nat}
    (h : ∀ r, s.regs r = xs[r]?) : Knows s (initial xs) := by
  intro x y hx
  have hm : (x,y) ∈ initial xs := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hx
    rw [eq]
    simp
  obtain ⟨⟨v,i⟩,hv,eq⟩ := List.mem_map.mp hm
  cases eq
  rw [h]
  exact List.mk_mem_zipIdx_iff_getElem?.mp hv

namespace History.Prefix
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} (P : H.Prefix t)

theorem beginAt {xs : List Nat} (hs : ∀ r, (S.prog.env t).start.regs r = xs[r]?) :
    P.toTrack.Walk 0 (entry t.1.val) 0 0 (AllReduce.initial xs) (admission t.1.val) := by
  have h := initial_knows hs
  unfold admission entry
  split
  next hlt =>
    refine ⟨.nil,?_⟩
    rw [P.start]
    exact ⟨(H.start t).trans (ite_eq_left hlt),rfl,h,trivial⟩
  next hge =>
    have pc := (H.start t).trans (ite_eq_right hge)
    have l₀ : (S.prog.env t).code[(P.state 0).pc]? = some (none,.asyncWait .start) := by
      rw [P.start,pc,H.code,ite_eq_right hge,List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    have l := P.took l₀ ⟨.all,.all,_,_,rfl⟩
    obtain ⟨_,_,eq⟩ := l
    have eq₀ : some ((⟨[[.asyncWait .start]],[]⟩ : Record),(P.state 0).adv) = _ := eq
    obtain ⟨hr₀,hz₀⟩ := Prod.mk.inj (Option.some.inj eq₀)
    have l₁ : (S.prog.env t).code[(P.state 1).pc]? = some (none,.bra 0) := by
      rw [← hz₀, P.start]
      change _[(S.prog.env t).start.pc + 1]? = _
      rw [pc,H.code,ite_eq_right hge,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      rfl
    obtain ⟨_,_,eq⟩ := P.took l₁ ⟨.all,.all,_,_,rfl⟩
    have eq₁ : some ((⟨[],[]⟩ : Record),{P.state 1 with pc := 0}) = _ := eq
    obtain ⟨hr₁,hz₁⟩ := Prod.mk.inj (Option.some.inj eq₁)
    refine ⟨.silent (.act .nil (fun he => by cases l₀.symm.trans he) hr₀.symm)
      (fun he => by cases l₁.symm.trans he) hr₁.symm,?_⟩
    change At _ (P.state (1+1)) _ _ _
    rw [← hz₁,← hz₀,P.start]
    exact ⟨rfl,rfl,h,trivial⟩

theorem push_entry (hk : t.1.val % 16 < 8) :
    let n := C.rows.getD (t.1.val/16) 0
    P.toTrack.Walk 0 (entry t.1.val) 0 0
      (AllReduce.initial [t.2.1.val/n,128,t.2.2.val,t.2.1.val%n,7,n]) (admission t.1.val) :=
  P.beginAt (H.push_regs t hk)

theorem norm_entry (hk : 8 ≤ t.1.val % 16) :
    P.toTrack.Walk 0 (entry t.1.val) 0 0
      (AllReduce.initial [t.2.1.val,896,t.2.2.val,0,0,C.rows.getD (t.1.val/16) 0,1,1,1,0,0,1])
      (admission t.1.val) :=
  P.beginAt (H.norm_regs t hk)

end History.Prefix
end Lachesis.AllReduce

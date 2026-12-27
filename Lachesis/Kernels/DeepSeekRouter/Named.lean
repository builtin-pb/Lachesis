import Kernels.DeepSeekRouter.Slots
import Kernels.MoeDispatch.Meeting

/-! # The common prefix of every warp collective -/

namespace Lachesis.Router.Meet
open Front Exec Warp

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {allow : Record → Prop} {P : H.Prefix t allow}
    {i m n a pc : Nat} {u : Told} {l : Location} {rs : Actions}
    {r : Record} {rest : List (List (Ev Location))}

structure Named (t : S.Thread) (m pc a : Nat) (u : Told) (r : Record) : Prop where
  tail : ∃ es, r = ⟨Dispatch.rendezvous (S := S) t m pc a u ++ es,[]⟩ ∧
    ∀ st ∈ es, ∀ l o ins, Ev.meet l o ins ∉ st

namespace Named

theorem ballot (t : S.Thread) (m pc a : Nat) (u : Told) :
    Named (S := S) t m pc a u (Dispatch.ballot (S := S) t m pc a u) := ⟨[],rfl,by simp⟩

theorem failed (t : S.Thread) (m pc a : Nat) (u : Told) :
    Named (S := S) t m pc a u (Dispatch.ballot (S := S) t m pc a u).fail :=
  ⟨[[.fail]],rfl,by simp⟩

theorem barrier (t : S.Thread) (m pc : Nat) (u : Told) :
    Named (S := S) t m pc 0 u (Dispatch.barrier (S := S) t m pc u) := by
  refine ⟨barEvs ((S.prog.env t).bar 0) (0,none) 0 (S.prog.env t).ctaSize (weight (S.prog.env t))
    true (u.own 2) (u.own 3),rfl,?_⟩
  intro st hs
  simp [barEvs] at hs
  rcases hs with rfl|rfl <;> simp

variable (h : Named (S := S) t m pc a u r)
include h

theorem first : First r ((S.prog.env t).meet full m) ⟨pc,a⟩ u.ins := by
  obtain ⟨_,rfl,_⟩ := h.tail
  rfl

theorem only (l o ins) (hm : MeetR r l o ins) :
    l = (S.prog.env t).meet full m ∧ o = ⟨pc,a⟩ ∧ ins = u.ins := by
  obtain ⟨tail,rfl,none⟩ := h.tail
  obtain ⟨st,hs,hx⟩ := hm.mem
  rcases List.mem_append.mp hs with hs|hs
  · simp [Dispatch.rendezvous] at hs
    rcases hs with rfl|rfl <;> simp at hx
    exact hx
  exact (none st hs _ _ _ hx).elim

theorem good (ok : allow r) : Follows (S := S) t.1 allow r := by
  obtain ⟨_,rfl,_⟩ := h.tail
  refine ⟨?_,?_,ok⟩
  · rintro _ _ _ _ _ _ _ eq; cases eq
  · rintro _ _ _ eq; cases eq

theorem found (p : P.toTrack.Path 0 n rs) (hit : (i,r) ∈ rs) (ok : allow r) :
    Found P m pc a :=
  Found.of_record p hit (h.good ok) h.first (by
    intro l o ins hm
    obtain ⟨eq,s,_⟩ := h.only l o ins hm
    exact ⟨eq,s⟩)

theorem stages :
    r.own[0]? = some [.meet ((S.prog.env t).meet full m) ⟨pc,a⟩ u.ins,
        .acc ⟨[(S.prog.env t).meet full m],.rmw .weak .rendezvousArrive none (u.own 0)⟩] ∧
    r.own[1]? = some [.acc ⟨[(S.prog.env t).meet full m],
        .read .weak (.wait (.reached ((S.prog.env t).peers full))) (u.own 1)⟩] := by
  obtain ⟨_,rfl,_⟩ := h.tail
  exact ⟨rfl,rfl⟩

end Named
end Lachesis.Router.Meet

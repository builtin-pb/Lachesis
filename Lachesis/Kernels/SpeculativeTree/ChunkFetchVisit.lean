import Kernels.SpeculativeTree.ChunkFetchSafety
import Kernels.SpeculativeTree.ChunkLocalAccess
import Kernels.SpeculativeTree.FineSlotNumeric

/-! # The shared accesses of a fully aligned final thread -/
namespace Lachesis.SpeculativeTree.Fine
open Front Exec
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {H : History S programs n calls}
    {P : Plans H} {e a : H.E} {t u : S.Thread} {ht : t.1.val%3 = 2}
    {i k j m : Nat} {d : Cell} {op : Op Empty .thread}

abbrev Complete (P : Plans H) : Prop :=
  ∀ t : S.Thread, ∀ ht : t.1.val%3 = 2, (P.atThread t ht).lane.cut = (H.runs t).length

namespace Complete
variable (full : Complete P)
include full

theorem before (t : S.Thread) (p : Nat) : Before P t p := by
  intro u hu hk e i k y he _ _
  obtain ⟨i',_,eq,h⟩ := H.own he
  obtain rfl : i = i' := (Prod.mk.inj eq).2
  obtain ⟨_,hr,_⟩ := Option.bind_eq_some_iff.mp h
  rw [full u hu]
  exact (List.getElem?_eq_some_iff.mp hr).1

theorem onIndex (t : S.Thread) : OnIndex P t := by
  constructor
  · intro u hu hk hb e i k y he bar _
    exact full.before t (H.barIndex u i + 1) hu hk he (Nat.lt_succ_self _) (.inl bar)
  intro u hu hk e i k a he wr l hl hit
  obtain ⟨_,_,rfl⟩ := AllReduce.sharedBytes.mem.mp hl
  have h : a.op.writes := by simpa [Exec.Writes,acc?,he,Warp.writes_mapR] using wr
  exact full.before t (H.barIndex u i + 1) hu hk he (Nat.lt_succ_self _)
    (.inr ⟨_,rfl,h,_,_,_,_,hit⟩)

end Complete

structure Visit (P : Plans H) (e : H.E) (t : S.Thread) (ht : t.1.val%3 = 2)
    (i k : Nat) (d : Cell) (op : Op Empty .thread) : Prop where
  ev : H.X.ev e = .own t (t,i) k (.acc ⟨d.fp t,op⟩)
  no : ¬H.barAt t i
  action : let x := calls (t.1.val/3)
           let y := (P.atThread t ht).d.y
           Out x t y (H.barIndex t i) d op ∨
             (∃ a, op = .read .weak .ret a) ∧ Need x t y (H.barIndex t i) d

theorem Visit.not_bar {x : Access Location Empty .thread}
    (he : H.X.ev e = .own t (t,i) k (.acc x)) (hl : Chunk.LocalByte x) : ¬H.barAt t i := by
  rintro ⟨pc,m,y,hr⟩
  obtain ⟨n,_,h,hit⟩ := H.own he
  obtain rfl : n = i := (Prod.mk.inj h.symm).2
  rw [ownAt,hr] at hit
  simp only [Option.bind_some] at hit
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hit
  have local_ : Chunk.Touch (Dispatch.Bar.arrival (S.prog.env t) pc m y) :=
    ⟨st,List.mem_of_getElem? hs,x,List.mem_of_getElem? hx,hl⟩
  simp [Chunk.Touch,Dispatch.Bar.arrival,syncEvs,meetEv,barEvs,Chunk.LocalByte,
    Dispatch.History.meet,Dispatch.History.bar] at local_

end Lachesis.SpeculativeTree.Fine

import Kernels.SpeculativeTree.FineOrder
import Kernels.SpeculativeTree.FineProposals
import Kernels.SpeculativeTree.ChunkPath

/-! # Place the sentinel, proposals and load in the barrier order -/

namespace Lachesis.SpeculativeTree.History
open Front Exec
open FinalShared (dynName)
open Fine (index)
open CoarseStage (crossing)

variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t u : S.Thread} {x : Batch} {z r a : H.E}
  {i j c k : Nat}

theorem index_not_bar {op}
    (he : H.X.ev a = .own t (t,i) 0 (.acc ⟨FinalShared.bytes t dynName 2048,op⟩)) : ¬H.barAt t i := by
  rintro ⟨pc,m,v,hr⟩
  obtain ⟨i',l,h,ho⟩ := H.own he
  obtain rfl : i = i' := (Prod.mk.inj h).2
  rw [ownAt,hr] at ho
  match l with
  | 0 => cases ho
  | 1 =>
    have h : some (1:Nat) = some 4 := congrArg (Option.map (fun x : Ev (Option Nat × Loc) => x.fp.length)) ho
    contradiction
  | _+2 => cases ho

theorem min_before_read {w y}
    (h : H.X.ev z = .own t (t,i) 0 (.acc ⟨FinalShared.bytes t dynName 2048,.write .weak w⟩))
    (h' : H.X.ev r = .own u (u,j) 0 (.acc ⟨FinalShared.bytes u dynName 2048,.read .weak .ret y⟩))
    (hk : t.1 = u.1) (hb : t.2.1.val = u.2.1.val)
    (ord : H.barIndex t i < H.barIndex u j) : H.X.Cause z r := by
  refine H.bar_cause h h' hk hb ord (index_not_bar h) (by simp [tcgen05,h]) (by simp [tcgen05,h'])
    (by simp [proxy,h]) (by simp [proxy,h']) ?_
  simp [address,h,h',Ev.fp,FinalShared.bytes,hb,hk]

theorem min_won (hc : crossing x t.2.1.val = some c)
    (send : ∀ v < 1024, ∀ l < 4, Fine.changeAt x t.2.1.val c (Chunk.base c v+l) →
      ∃ a, H.MinAction t a (Chunk.base c v+l))
    (hi : index x t.2.1.val ≠ x.vocab) :
    ∃ a, H.MinAction t a (index x t.2.1.val) := by
  obtain ⟨h1,h2,h3⟩ := Fine.index_attained hc hi
  let i := index x t.2.1.val
  have eq : Chunk.base c ((i-4096*c)/4) + i%4 = i := by unfold Chunk.base i;omega
  have h := send ((i-4096*c)/4) (by unfold i;omega) (i%4) (by omega) (by rw [eq];exact h3)
  rw [eq] at h
  exact h

theorem min_order {v : S.Thread} {w y q h}
    (h0 : H.X.ev z = .own t (t,i) 0 (.acc ⟨FinalShared.bytes t dynName 2048,.write .weak w⟩))
    (ha : H.X.ev a = .own v (v,k) 0 (.acc ⟨FinalShared.bytes v dynName 2048,
      .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.min 32 true)) [q] 4) (some .ret) h⟩))
    (hr : H.X.ev r = .own u (u,j) 0 (.acc ⟨FinalShared.bytes u dynName 2048,.read .weak .ret y⟩))
    (hk : t.1 = u.1) (hb : t.2.1.val = u.2.1.val)
    (hk' : v.1 = u.1) (hb' : v.2.1.val = u.2.1.val)
    (lo : H.barIndex t i < H.barIndex v k) (hi : H.barIndex v k < H.barIndex u j) :
    H.MinAction u a q ∧ H.X.Cause z a ∧ H.X.Cause a r := by
  refine ⟨⟨v,(v,k),0,h,?_⟩,?_,?_⟩
  · simpa only [FinalShared.bytes,hk',hb'] using ha
  · refine H.bar_cause h0 ha (hk.trans hk'.symm) (hb.trans hb'.symm) lo (index_not_bar h0)
      (by simp [tcgen05,h0]) (by simp [tcgen05,ha]) (by simp [proxy,h0]) (by simp [proxy,ha]) ?_
    simp [address,h0,ha,Ev.fp,FinalShared.bytes,hb,hk,hb',hk']
  · refine H.bar_cause ha hr hk' hb' hi (index_not_bar ha) (by simp [tcgen05,ha]) (by simp [tcgen05,hr])
      (by simp [proxy,ha]) (by simp [proxy,hr]) ?_
    simp [address,ha,hr,Ev.fp,FinalShared.bytes,hb',hk']

end Lachesis.SpeculativeTree.History

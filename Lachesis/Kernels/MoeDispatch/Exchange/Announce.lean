import Kernels.MoeDispatch.Exchange.Record
import Kernels.MoeDispatch.Exchange.Phase
import Kernels.MoeDispatch.Combine.Announce

/-! # The first eight lanes of each combine CTA

All read phase and wait. Block zero sends first. These actions are
still located in shorter prefixes, where the barrier or even the first
phase read may be absent from the admitted execution. -/

namespace Lachesis.Dispatch.Combine.Prelude
open Front Exec Exchange

variable {S : Launches} {C : Calls} {H : History S C}
    {t : S.Thread} {allow : Record → Prop} {P : H.Prefix t allow}
    {r n x u : Nat} (p : Prelude P r n x u)
include p

theorem waited : P.recd (entry t.1.val+13) = ⟨[[.asyncWait .grid]],[]⟩ := by
  apply fun hm => (p.front.path.record hm).2.2
  simp [grid]

theorem phase (hu : u < 8) :
    (P.recd (entry t.1.val+14+5)).own[0]? = some
      [.acc ⟨heapBytes t.1.val r 0 4,.read .weak .ret (p.f.own 0)⟩] := by
  have name := (p.front.path.record (k := entry t.1.val+14+5)
    (r := readVec (heapVec t.1.val r 0 4 1) .weak p.f) (by
      simp [announce,show u < 32 by omega,phaseRead])).2.2
  rw [name]
  rfl

theorem alias_fence (hu : u < 8) (hx : x = 0) :
    P.recd (entry t.1.val+14+17) = ⟨[[.fence .aliased]],[]⟩ := by
  apply fun hm => (p.front.path.record hm).2.2
  simp [announce,show u < 32 by omega,hx,hu,signal]

omit p in
private theorem store_singleton (k q o z : Nat) :
    (writeVec (heapVec k q o 4 1) (.strong .release .sys) 4 [z]).own[0]? = some
      [.acc ⟨heapBytes k q o 4,.write (.strong .release .sys) (z%2^32)⟩] := by
  simp only [heapVec,show List.range 1 = [0] from rfl,List.map_cons,List.map_nil,Nat.zero_mul,Nat.add_zero]
  rfl

theorem store (hu : u < 8) (hx : x = 0) :
    (P.recd (entry t.1.val+14+18)).own[0]? = some
    [.acc ⟨heapBytes t.1.val u (At.combine C.capacity r) 4,
      .write (.strong .release .sys) (reply p.f p.c 0%2^32)⟩] := by
  have name := (p.front.path.record (k := entry t.1.val+14+18)
    (r := writeVec (heapVec t.1.val u (At.combine C.capacity r) 4 1) (.strong .release .sys) 4 [reply p.f p.c 0])
    (by simp [announce,show u < 32 by omega,hx,hu,signal])).2.2
  rw [name]
  exact store_singleton _ _ _ _

theorem spin_at (hu : u < 8) :
    P.recd (pollStart x u (entry t.1.val+14)+8) =
      spin (heapBytes t.1.val r (At.combine C.capacity u) 4) (reply p.f p.c 0) p.s := by
  apply fun hm => (p.front.path.record hm).2.2
  simp [announce,show u < 32 by omega,hu,poll]

theorem acquire (hu : u < 8) :
    P.recd (acquireAt x u (entry t.1.val+14)) = ⟨[[.fence (.thread .acquire .sys)]],[]⟩ := by
  apply fun hm => (p.front.path.record hm).2.2
  simp [announce,show u < 32 by omega]

theorem phase_value (hu : u < 8) (K : Clock H) (pa : P.Aligned)
    {j : Nat} (hr : r < 8) (idx : t.1.val = launch j 5 r)
    {e i k y} (he : H.X.ev e = .own t (t,i) k y) (lt : entry t.1.val+14+5 < i) :
    reply p.f p.c 0 = tag C.before (2*j+1) := by
  obtain ⟨a,ha,_⟩ := previous pa he lt (p.phase hu)
  have tag := K.phase (i:=2*j+1) hr (.inl (by rwa [Exchange.combine])) ha
    (past pa ha (by omega) p.waited)
  rw [reply,tag,Val.loaded]
  exact Nat.mod_eq_of_lt (tag_lt _ _)

end Lachesis.Dispatch.Combine.Prelude

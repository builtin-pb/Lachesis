import Kernels.FA4SplitContext.MapEnds
import Kernels.FA4SplitContext.MapAcquired
import Kernels.FA4SplitContext.MapResume
import Kernels.FA4SplitContext.MapReads

/-! # Descriptor state at a prefix ending just before a V copy -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {b x i j k n h q m : Nat}
  {z : State} {w r e : H.E} {l : Location}
  {P : Combine.Path H t (active c p f t b) z 89547}

theorem snapshot (L : Lane H t b) (present : H.Present t) (emptyPost : P.post = [])
    {y : Entry Location} (hit : (active c p f t b)[P.done.length]? = some y)
    (low : 1191 ≤ y.pc) (high : y.pc < 1303)
    (ends : Ends H.X (slot c p.ℓ t.2.1.val 0 128) n) :
    f.ℓ.mapOf n = some (c.view .v (c.k (b+1))) := by
  have ne : b ≠ 4294967295 := by have := L.host; have := H.contract.batch_le; omega
  obtain ⟨i,j,B⟩ := bands (c:=c) (p:=p) L.editor ne
  obtain ⟨g,hg,lt,_⟩ := acquired B ne hit low high
  have in_range := hg.trans lt
  obtain ⟨_,hr,_,rfl,_⟩ := Combine.ran P in_range B.publish
  obtain ⟨e,ev⟩ := present (k:=0) (j:=0) (x:=.fence (.tmapRelease none))
    (i:=P.along.pos (j+11)) (by rw [ownAt,hr]; rfl)
  obtain ⟨w,here⟩ := edit_prior (n:=9) (P:=P) B (.inl ⟨in_range,rfl⟩) ev (by decide) (by omega)
  refine EditAt.ends L ?_ B here ends
  intro r at_ _
  have len := congrArg List.length P.steps_eq
  rw [emptyPost,List.append_nil] at len
  exact (Nat.lt_irrefl _ ((List.getElem?_eq_some_iff.mp at_).1.trans_eq len)).elim

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.snapshot

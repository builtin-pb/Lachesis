import Kernels.SpeculativeTree.ChunkAttended

/-! # Every completed full-mask meeting received every entry -/
namespace Lachesis.SpeculativeTree.Meet
open Front Warp
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    {H : History S programs n calls} {t : S.Thread} {i m : Nat}
    {r : Record} {l : Location} {o : Offer} {ins : Offers}

theorem Posted.covered (h : Posted (S:=S) t o.arg r)
    (seen : ∀ ⦃k j x⦄, ownAt H.runs t i k j = some x → ∃ e, H.X.ev e = .own t (t,i) k x)
    (hr : (H.runs t)[i]? = some r)
    (hit : (r.own[0]?).bind (·[0]?) = some (.meet l o ins))
    (loc : l = (S.prog.env t).meet full m)
    (nr : r ≠ refused l o ins) : r.fails = false ∧ ∀ q, (ins q).isSome := by
  obtain ⟨_,hw,ok,_⟩ := h l o ins ⟨0,0,hit⟩
  obtain ⟨sem,v,μ,wait,m',loc'⟩ := hw nr
  have eq := loc'.symm.trans loc
  simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at eq
  obtain rfl : μ = full := eq.2.2.2.1
  have posted : ownAt H.runs t i 0 0 = some (.meet l o ins) := by rw [ownAt,hr]; exact hit
  rw [H.peers] at wait
  obtain ⟨e,he⟩ := seen (k:=1) (j:=0)
    (x:=.acc ⟨[l],.read sem (.wait (.reached 32)) v⟩) (by rw [ownAt,hr]; exact wait)
  rw [loc] at he
  suffices all : ∀ q, (ins q).isSome from ⟨ok nr all,all⟩
  intro q
  obtain ⟨a,_,b,_,_,x,y,_,_,_,lane,-,ho⟩ := H.lane_joined he q
  rw [← loc] at ho
  have lane' : (S.prog.env a).lane = q := Fin.ext (by simpa [Env.lane,History.env_tid] using lane)
  rw [(H.issued.2.1 t i 0 0 _ o ins posted q x).mpr ⟨a,b,0,0,y,ho,lane'⟩]
  rfl

end Lachesis.SpeculativeTree.Meet

import Kernels.SpeculativeTree.ChunkReached

/-! # The last gather implies agreement on every shuffle and reduction -/
namespace Lachesis.SpeculativeTree.Chunk
open Front Exec Warp
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {H : History S programs n calls}
  {t : S.Thread} {j k m : Nat}

theorem Plan.offered (Q : Plan H t) (hm : m < 15)
    (cut : meetAt (calls (t.1.val/3)) t 15 < Q.lane.cut) :
    ownAt H.runs t (meetAt (calls (t.1.val/3)) t m) 0 0 =
      some (.meet ((S.prog.env t).meet full m) ⟨site m,Q.d.offer m⟩ (Q.d.told m).ins) := by
  have lt : m < 16 := by omega
  have before := Meet.ordered Q.walk (Q.meet_at lt).1
    (a:=full) (o:=⟨site m,Q.d.offer m⟩) (x:=(Q.d.told m).ins) ⟨0,0,Q.offer lt⟩
    (Q.meet_at (by decide : 15 < 16)).1 (b:=full)
    (p:=⟨site 15,Q.d.offer 15⟩) (y:=(Q.d.told 15).ins) ⟨0,0,Q.offer (by decide)⟩ hm
  rw [ownAt,Q.lane.agree _ (before.trans cut)]
  exact Q.offer lt

theorem matched (ok : Through H t.1.val) (ht : t.1.val%3 = 1)
    {e : H.E} {y} (he : H.X.ev e = .own t (t,j) k y)
    (lt : 4 < H.barIndex t j) (tb : H.X.tcgen05 e = false) :
    Matched (blockTrace H t ht) := by
  intro u hu m hm hb l
  have mlt : m < 15 := by
    by_contra! h
    obtain rfl : m = 15 := by omega
    cases hb
  let p := fun u => view H (member t u) ht
  have sent (v : Nat) := (p v).offered mlt ((p v).last (u:=t) ok rfl rfl he lt tb)
  let v := 32*(u/32)+l.val
  have hv : v < 1024 := by unfold v; omega
  have at_v := member_val H ht hv
  have at_u := member_val H ht hu
  have loc : (S.prog.env (member t v)).meet full m = (S.prog.env (member t u)).meet full m := by
    rw [History.meet,History.meet,at_v,at_u,show v/32 = u/32 by unfold v; omega]
    rfl
  have lane : (S.prog.env (member t v)).lane = l := by
    apply Fin.ext
    simp only [Env.lane,History.env_tid,at_v]
    unfold v
    omega
  have at_ := sent v
  rw [loc] at at_
  exact (H.issued.2.1 _ _ _ _ _ _ _ (sent u) l _).mpr ⟨_,_,_,_,_,at_,lane⟩

end Lachesis.SpeculativeTree.Chunk
#print axioms Lachesis.SpeculativeTree.Chunk.matched

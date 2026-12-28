import Kernels.FA4SplitContext.SoftOrigin

/-! # The object proof common to all low shared words

A protocol has to identify the writers and label their phase and seat.
Neither previous labels nor any assumption of successful progress are
needed for initialization, exact overlap and atomicity. -/
namespace Lachesis.FA4SplitContext.Tile.Low
open Front Flow Exec W15 Ring2
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x o : Nat}
  {W : Type} {P : Plan W H.E} {w : W}

theorem word (F : Frame H) (G : H.Barriers (secondIndex H)) (ok : slot o)
    (value : (P.mode w 0).state 0 ∅ = .mbar (MbState.fresh (site o).2.val))
    (uses : ∀ e, P.Arr w e ∨ P.Wait w e →
      H.X.fp e = shared x o 8 ∧ H.X.Reads e ∧ H.X.obj e)
    (label : ∀ e, Sender H x o e → P.Earlier H.X e → P.Arr w e)
    (active : P.Active w ∨ ∃ e, H.X.fp e = shared x o 8 ∧ H.X.Reads e ∧ H.X.obj e) :
    ∃ z, H.X.fp z = shared x o 8 ∧ P.Word H.X w z := by
  let l := (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) o)
  have mem : l ∈ shared x o 8 :=
    List.mem_map.mpr ⟨0,by simp,rfl⟩
  obtain ⟨a,fp,rd,ob⟩ := active.elim (fun ⟨a,ha⟩ => ⟨a,uses a ha⟩) id
  have hit : H.X.In a l := by rw [In,fp]; exact mem
  obtain ⟨_,z,init,_⟩ := read F G ok rd (.inl ob) mem hit
  have saved := init
  obtain ⟨t,i,ht,hx,ev⟩ := init
  have fresh := shared_fp ev
  have loc : ∀ l, H.X.In z l ↔ l ∈ shared x o 8 := by intro y; rw [In,fresh]
  have same : ∀ e, P.Arr w e ∨ P.Wait w e → H.X.SameFp e z := by
    intro e h y
    rw [loc,In,(uses _ h).1]
  refine ⟨z,fresh,⟨⟨l,(loc l).mpr mem⟩,?_,?_,?_,?_,?_,
      fun e h => same e (.inl h),fun e h => same e (.inr h),?_⟩⟩
  · rw [Writes,acc?,ev]; rfl
  · rw [Exec.Reads,acc?,ev]; intro h; cases h
  · rw [wv,acc?,ev,value]; rfl
  · rintro e wr ⟨y,he,hz⟩ prev
    by_cases init : H.X.IsInit e
    · exact .inl ⟨init,not_init_own ev⟩
    rcases write F ok wr init ((loc y).mp hz) he with h|h
    · exact .inr (.inl (unique F h saved))
    exact .inr (.inr (label _ h prev))
  · intro e hr hs eq _
    obtain ⟨_,b,hb,ca⟩ := read F G ok hr hs mem ((eq l).mpr ((loc l).mpr mem))
    rw [unique F hb saved] at ca
    exact .inr ca
  intro e he b hr hs eq _
  have obj' := (read F G ok hr hs mem ((eq l).mpr ((loc l).mpr mem))).1
  exact .inr ⟨(uses _ (.inl he)).2.2,obj',fun y => (same _ (.inl he) y).trans (eq y).symm⟩

end Lachesis.FA4SplitContext.Tile.Low
#print axioms Lachesis.FA4SplitContext.Tile.Low.word

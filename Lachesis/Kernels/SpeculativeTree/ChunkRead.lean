import Kernels.SpeculativeTree.ChunkPermit
import Kernels.SpeculativeTree.FinalSharedLoad

/-! # A vector load of four consecutive target or draft words -/

namespace Lachesis.SpeculativeTree.Chunk
open Front Flow

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls) (ht : t.1.val%3 = 1)
  {T : LaneTrack (calls (t.1.val/3)) t}
  {j pc x y z w : Nat} {regs : Regs} {rs : List (Nat × Record)} {addr : Src Reg}
  {a : Tensor}

include H ht

theorem loadFour (ha : a = .target ∨ a = .draft)
    (active : base (chunk (calls (t.1.val/3)) t) t.2.2.val < (calls (t.1.val/3)).vocab)
    (P : T.Walk 0 j pc 0 regs rs)
    (hp : Nat.blt pc 293 = true)
    (hc : chunkText.line pc = (none,.ld .weak (.sp .global) 4 [x,y,z,w] addr))
    (had : let X := calls (t.1.val/3)
      opd 0 regs addr = some (X.addr a (arrayIndex X (batch X t) (chunk X t) t.2.2.val))) :
    let X := calls (t.1.val/3)
    let b := batch X t
    let c := chunk X t
    let u := t.2.2.val
    let f := fun i => token X b a (base c u + i)
    T.Walk 0 (j+1) (pc+1) 0 ((w,f 3)::(z,f 2)::(y,f 1)::(x,f 0)::regs)
      (rs ++ [(j,fourRead (S:=S) X t a (arrayIndex X b c u) (tokens X b c u a))]) := by
  intro X b c u f
  let i := arrayIndex X b c u
  have h := H.chunk_text (t:=t) ht
  obtain ⟨hb,hc',hu⟩ := bounds H ht
  have hv : base c u+3 < X.vocab := ((H.inputs t.1).vector_lt hc' hu).2 active
  have mem := H.elements_four t a i ha (index_lt (H.inputs t.1) hb hc' hu active ha)
    (index_aligned (H.inputs t.1) b c u)
  dsimp only at had
  have step (v : Told) (p : Pick) : Instr.step (S.prog.env t) (T.state j) v p
        (.ld .weak (.sp .global) 4 [x,y,z,w] addr) =
      some (fourRead (S:=S) X t a i v.own,
        (((((T.state j).set x (reply v p 0)).set y (reply v p 1)).set z
          (reply v p 2)).set w (reply v p 3)).adv) := by
    simp only [Instr.step,loadStep,P.here.kn.opd h had,Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.length_nil,show 0+1+1+1+1 = 4 from rfl]
    rw [mem]
    rfl
  let v₀ := {Told.all with own := tokens X b c u a}
  have l := P.here.fetch h hp hc
  have chosen := T.prefer j ⟨_,_,valid_of l (step v₀ .all),four_ok H ht a ha active⟩
  obtain ⟨v,p,hs⟩ := T.took l ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step v p)))
  rw [hr] at chosen
  have good := chosen.2.2.four active a ha _ rfl
  have eq (k : Nat) (hk : k < 4) : reply v p k = f k := by
    have lt : f k < 2^32 := token_lt H ht (by change base c u + k < X.vocab; omega) a
    rw [reply,good _ hk]
    exact Nat.mod_eq_of_lt lt
  have recEq : fourRead (S:=S) X t a i v.own = fourRead (S:=S) X t a i (tokens X b c u a) := by
    let g := tokens X b c u a
    have toFour (r : Nat → Val) : fourRead (S:=S) X t a i r =
        fourRead (S:=S) X t a i (fun k => [r 0,r 1,r 2,r 3].getD k .leftover) := rfl
    rw [toFour v.own,toFour (tokens X b c u a),good 0 (by decide),good 1 (by decide),
      good 2 (by decide),good 3 (by decide)]
  refine ⟨P.path.act (P.live h hp) (hr.trans recEq),?_⟩
  rw [hz,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]
  exact ((((P.here.set _ _).set _ _).set _ _).set _ _).next

end Lachesis.SpeculativeTree.Chunk

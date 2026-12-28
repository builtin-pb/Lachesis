import Kernels.SpeculativeTree.ChunkAddress
import Kernels.SpeculativeTree.FineStart

/-! # The two vector reads of the crossing chunk. As in Chunk.loadFour
the last lane in the vector updates the most recent register. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open Chunk (base row path arrayIndex token tokens weights fourRead)
open FinalShared (dynName scalarName read write)
open CoarseStage (best pref scaled crossing limit)

variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
  (H : History S programs n calls)
  {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
  {j k m c : Nat} {x : Batch}

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {pc a₀ a₁ a₂ a₃ : Nat} {regs : Regs} {rs : List (Nat × Record)} {addr : Src Reg}
  {a : Tensor}

def VectorReads (x : Batch) (t : S.Thread) (c : Nat) (allow : Record → Prop) : Prop :=
  let b := t.2.1.val
  let u := t.2.2.val
  base c u < x.vocab → ∀ a : Tensor, a = .target ∨ a = .draft →
    ∀ f, allow (fourRead (S:=S) x t a (arrayIndex x b c u) f) ↔
      ∀ i < 4, f i = tokens x b c u a i

include H

theorem loadFour (ht : t.1.val%3 = 2) (hc' : c < (calls (t.1.val/3)).chunks)
    (ok : VectorReads (S:=S) (calls (t.1.val/3)) t c allow)
    (ha : a = .target ∨ a = .draft)
    (active : base c t.2.2.val < (calls (t.1.val/3)).vocab)
    (P : T.Walk k j pc 2 regs rs)
    (hp : Nat.blt pc 681 = true)
    (hc : finalText.line pc = (none,.ld .weak (.sp .global) 4 [a₀,a₁,a₂,a₃] addr))
    (had : let X := calls (t.1.val/3)
      opd 0 regs addr = some (X.addr a (arrayIndex X t.2.1.val c t.2.2.val))) :
    let X := calls (t.1.val/3)
    let b := t.2.1.val
    let u := t.2.2.val
    let f := fun i => token X b a (base c u + i)
    T.Walk k (j+1) (pc+1) 2 ((a₃,f 3)::(a₂,f 2)::(a₁,f 1)::(a₀,f 0)::regs)
      (rs ++ [(j,fourRead (S:=S) X t a (arrayIndex X b c u) (tokens X b c u a))]) := by
  intro X b u f
  let i := arrayIndex X b c u
  have h := H.final_text (t:=t) ht
  obtain ⟨hb,hu⟩ := (H.thread_lt t).2.2 ht
  have hv : base c u+3 < X.vocab := ((H.inputs t.1).vector_lt hc' hu).2 active
  have mem := H.elements_four t a i ha (Chunk.index_lt (H.inputs t.1) hb hc' hu active ha)
    (Chunk.index_aligned (H.inputs t.1) b c u)
  dsimp only at had
  have step (v : Told) (p : Pick) : Instr.step (S.prog.env t) (T.state j) v p
        (.ld .weak (.sp .global) 4 [a₀,a₁,a₂,a₃] addr) =
      some (fourRead (S:=S) X t a i v.own,
        (((((T.state j).set a₀ (reply v p 0)).set a₁ (reply v p 1)).set a₂
          (reply v p 2)).set a₃ (reply v p 3)).adv) := by
    simp only [Instr.step,loadStep,P.here.kn.opd h had,Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.length_nil]
    rw [mem]
    rfl
  let v₀ := {Told.all with own := tokens X b c u a}
  have l := P.here.fetch h hp hc
  have allowed : Follows (S:=S) t.1 allow (fourRead (S:=S) X t a i v₀.own) := by
    refine ⟨?_,?_,(ok active _ ha _).mpr (fun _ _ => rfl)⟩
    · intro _ _ _ _ _ _ _ e
      have := congrArg (fun (r : Record) => (r.own.headD []).length) e
      exact Nat.noConfusion (show 3 = 0 by exact Nat.succ.inj this)
    · intro _ _ _ e; cases e
  have chosen := T.prefer j ⟨_,_,valid_of l (step v₀ .all),allowed⟩
  obtain ⟨v,p,hs⟩ := T.took l ⟨.all,.all,_,_,step _ _⟩
  obtain ⟨hr,hz⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans (step v p)))
  rw [hr] at chosen
  have good := (ok active _ ha _).mp chosen.2.2
  have eq (k : Nat) (hk : k < 4) : reply v p k = f k := by
    have lt : f k < 2^32 := by
      have hx := H.inputs t.1
      have hp := (Chunk.path_info hx hb).1
      have hm : base c u + k < X.vocab := by omega
      dsimp only [f,token]
      split
      · rw [hx.target _ hb _ hp _ hm]
        exact (H.input_word t.1 .target (X.cell b (path X b).stop (base c u+k))
          (by simp) (Batch.cell_lt hb hp hm)).2
      · decide
    rw [reply,good _ hk]
    exact Nat.mod_eq_of_lt lt
  have recEq : fourRead (S:=S) X t a i v.own = fourRead (S:=S) X t a i (tokens X b c u a) := by
    have toFour (r : Nat → Val) : fourRead (S:=S) X t a i r =
        fourRead (S:=S) X t a i (fun k => [r 0,r 1,r 2,r 3].getD k .leftover) := rfl
    rw [toFour v.own,toFour (tokens X b c u a),good 0 (by decide),good 1 (by decide),
      good 2 (by decide),good 3 (by decide)]
  refine ⟨P.path.act (P.live h hp) (hr.trans recEq),?_⟩
  rw [hz,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]
  exact ((((P.here.set _ _).set _ _).set _ _).set _ _).next

end Lachesis.SpeculativeTree.Fine

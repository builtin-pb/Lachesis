import Kernels.SpeculativeTree.CoarseStageBits
import Kernels.SpeculativeTree.FinalSharedAccess
import Kernels.SpeculativeTree.FinalSharedLoad

/-! # Thread zero's copies and add steps, shared by all five loops -/

namespace Lachesis.SpeculativeTree.CoarseStage
open Front Flow
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 2)
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    (ok : Reads (S:=S) (calls (t.1.val/3)) t allow) (lead : t.2.2.val = 0)
    {k j pc s c p l d q : Nat} {r : Regs} {a : Src Reg} {rs : List (Nat × Record)}

include H ht ok lead

theorem fetch (P : T.Walk k j pc 1 r rs) (hp : Nat.blt pc 292 = true)
    (hl : finalText.line pc = (none,.ld .weak (.sp .shared) 4 [l] a))
    (ha : opd 0 r a = some (1036+2048*s+4*c))
    (hs : s < 3) (hc : c < (calls (t.1.val/3)).chunks) :
    let x := calls (t.1.val/3)
    T.Walk k (j+1) (pc+1) 1 ((l,plane x t.2.1.val s c)::r) (rs ++ [(j,fetched x t s c)]) := by
  have hx := H.inputs t.1
  exact FinalShared.load P (H.final_text ht) (Nat.blt_eq.mpr (lt_of_lt_of_le (Nat.blt_eq.mp hp) (by decide))) hl ha
    (FinalShared.plane H ht hs (hc.trans_le hx.width.2.2))
    (plane_lt hx.chunks.2.2.2 _ _ hs _) (ok.copied lead s hs c hc)

theorem loadAdd (P : T.Walk k j pc 1 r rs) (hp : Nat.blt (pc+1) 292 = true)
    (hl : finalText.line pc = (none,.ld .weak (.sp .shared) 4 [l] a))
    (hd : finalText.line (pc+1) = (none,.alu Chunk.add d [.reg p,.reg l]))
    (ha : opd 0 r a = some (1036+2048*s+4*c))
    (hprev : ((l,plane (calls (t.1.val/3)) t.2.1.val s c)::r).lookup p =
      some (pref (calls (t.1.val/3)) t.2.1.val c))
    (hs : s < 2) (hc : c < (calls (t.1.val/3)).chunks) :
    let x := calls (t.1.val/3)
    T.Walk k (j+2) (pc+2) 1
      ((d,pref x t.2.1.val (c+1))::(l,plane x t.2.1.val s c)::r)
      (rs ++ [(j,fetched x t s c)]) := by
  have hlt := Nat.blt_eq.mp hp
  have h := H.final_text (t:=t) ht
  have P := fetch H (t:=t) ht ok lead P (Nat.blt_eq.mpr (by omega)) hl ha (by omega) hc
  let x := calls (t.1.val/3)
  let b := t.2.1.val
  have inputs : vals 0 ((l,plane x b s c)::r) [.reg p,.reg l] =
      some [pref x b c,plane x b s c] := by
    change vals 0 ((l,plane (calls (t.1.val/3)) t.2.1.val s c)::r) _ = _
    simp [vals,opd,hprev,x,b]
  obtain ⟨v,hv,P⟩ := P.any h (Nat.blt_eq.mpr (lt_of_lt_of_le hlt (by decide))) hd inputs rfl (AluOp.exists_gives_f32 .add .rn false false _)
  rw [sum_exact hs hv] at P
  exact P

end Lachesis.SpeculativeTree.CoarseStage

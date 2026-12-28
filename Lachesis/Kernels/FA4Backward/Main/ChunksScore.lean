import Kernels.FA4Backward.Main.Chunks

/-! # K × Q and V × G

The two sites in the prologue and the two in the loop have the same
nine initial assignments, then four new assignments per next issue.
Only the packed descriptors and their low halves are replaced. -/

namespace Lachesis.Backward.Main.Chunks
open Front Setup Script Lachesis.Flow
open FA4Causal (descK)

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

variable {S : Launches} {D : Setup S} {t : S.Thread} {b : Regs}
  {p d v a o dst : Nat}

/-- The register triple is broadcast once, before the loop. -/
def scoreRegs (p a o dst : Nat) : Regs :=
  if p = 787 ∨ p = 1006 then [(673,descK a),(675,descK o),(677,dst)]
  else [(712,descK a),(714,descK o),(717,dst)]

def scoreArgs (p a o dst : Nat) : Regs :=
  (if p = 787 then 661 else if p = 860 then 700 else if p = 1006 then 803 else 850,0) ::
    scoreRegs p a o dst

def score (D : Setup S) (t : S.Thread) (p a o dst : Nat) : List Act :=
  eight D t p (Product.score t a o dst)

theorem scores (h : Active D t) (he : block t%2 = 0)
    (site : p = 787 ∧ d = 679 ∨ p = 860 ∧ d = 719 ∨
      p = 1006 ∧ d = 804 ∨ p = 1109 ∧ d = 851)
    (ha : a = 17408 ∨ a = 50176) (ho : o = 1024 ∨ o = 115712)
    (hd : dst = 0 ∨ dst = 256)
    (hb : Live d b) (args : Keeps b (scoreArgs p a o dst)) :
    Span t p (p+46) v v b b 1 (score D t p a o dst) := by
  intro n m log f done cont
  rw [score,Chunks.split,show p+46-p = 46 by omega]
  refine expose hb args ?_
  rcases site with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    refine election h rfl rfl ?_
    intro u
    iterate 9 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.score_mma he ha ho hd (i:=0) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    iterate 4 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.score_mma he ha ho hd (i:=1) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    iterate 4 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.score_mma he ha ho hd (i:=2) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    iterate 4 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.score_mma he ha ho hd (i:=3) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    iterate 4 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.score_mma he ha ho hd (i:=4) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    iterate 4 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.score_mma he ha ho hd (i:=5) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    iterate 4 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.score_mma he ha ho hd (i:=6) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    iterate 4 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
    refine h.score_mma he ha ho hd (i:=7) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro _ _
    exact Go.sel (restore hb args 39 rfl rfl) (cont _)

end Lachesis.Backward.Main.Chunks

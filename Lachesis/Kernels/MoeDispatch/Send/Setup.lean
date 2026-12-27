import Kernels.MoeDispatch.Send.Destination

/-! # Set up the four unrolled destination stores

The payload count is exactly four. The large loop over groups of
eight pointers and the tail of one or two pointers are both skipped. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

def prepared (m n r u z q y : Nat) : Regs :=
  [(53,y),(76,rowIndex r m y),(79,0),(124,tableBase q),(125,tableBase q+32),
   (126,532512),(129,1024+8*u),(130,0)] ++ routing m n r u z

variable {S : Launches} {t : S.Thread} {good : Record → Prop} {T : Track (S.prog.env t) good}
    {i r n m z u q y : Nat}

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem setup (h : OfText (S.prog.env t) kernelText.line Site.kernelEnd 0)
    (hpair : pairOK q y) (hm : m ≤ 16384) (hr : r < 8) (hu : u < 8)
    (p : T.Walk i i 100 4 (reserved m n r u z q y) []) :
    T.Walk i (i+21) 201 4 (prepared m n r u z q y) [] := by
  have hb := base_lt hpair
  have p := p.alu (ns := [4,1]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 0) h rfl rfl rfl
  have p := p.alu (ns := [r,m]) (w := r*m) h rfl rfl rfl rfl rfl (wideSigned (by omega) (by omega))
  have p := p.alu (ns := [y]) (w := extends32 y) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [r*m,extends32 y]) (w := rowIndex r m y) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [4,7]) (w := 4) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [4,8]) (w := 1) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 1) h rfl rfl rfl
  rw [ite_eq_right (by decide : (1:Nat) ≠ 0)] at p
  have p := p.alu (ns := [4,0]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 0) h rfl rfl rfl
  have p := p.alu (ns := [q,32]) (w := signedRank q) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [524288,signedRank q]) (w := tableBase q) h rfl rfl rfl rfl rfl
    (base_add hpair)
  have p := p.alu (ns := [tableBase q,32]) (w := tableBase q+32) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns := [524288,8224]) (w := 532512) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [u,3]) (w := 8*u) h rfl rfl rfl rfl rfl
    (by rw [a_shl (P := 8) rfl]; omega)
  have p := p.alu (ns := [1024]) (w := 1024) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [1024,8*u]) (w := 1024+8*u) h rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns := [4,3]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [4,4]) (w := 0) h rfl rfl rfl rfl rfl rfl
  have p := p.branch (w := 0) h rfl rfl rfl
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.setup

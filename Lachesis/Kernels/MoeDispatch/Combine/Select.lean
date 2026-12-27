import Kernels.MoeDispatch.Combine.Prelude
import Kernels.MoeDispatch.Meeting

/-! # The CTA handoff after all eight waits

Every lane encounters the same barrier first. On a rank with no rows
the next branch exits without ever loading an output pointer. -/

namespace Lachesis.Dispatch.Combine
open Front Flow

def preserved (x u y : Nat) : Regs :=
  [(2,256),(4,7168),(10,x),(11,14336),(15,u),(44,y)]

def selected (x u y : Nat) : Regs :=
  (42,ind (31 < u))::(8,rowBytes)::(9,262144)::preserved x u y

variable {C : Calls} {S : Launches} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)} {i j r n x u : Nat}

theorem empty (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (meet : AllowsMeet allow) (p : T.Walk i i Site.combineBar 0 (atBar 0 x u) []) :
    ∃ v, T.Walk i (i+3) (S.prog.env t).code.length 1 []
      [(i,barrier (S:=S) t 0 Site.combineBar v),(i+2,⟨[[.exit]],[]⟩)] := by
  obtain ⟨v,p⟩ := p.barSync h rfl rfl meet
  have p := p.branch (w:=1) h rfl rfl rfl
  rw [ite_eq_right (by decide : (1:Nat) ≠ 0)] at p
  exact ⟨v,p.exit h rfl rfl⟩

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1500000 in
theorem select (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (ok : AllowsParams (S:=S) t.1 allow) (meet : AllowsMeet allow)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hn : n ≠ 0) (hu : u < 256)
    (p : T.Walk i i Site.combineBar 0 (atBar n x u) []) :
    ∃ v, T.Walk i (i+5) 59 1 (selected x u (C.tensor j r 6))
      [(i,barrier (S:=S) t 0 Site.combineBar v),(i+3,field (S:=S) t.1 0 (C.tensor j r 6))] := by
  subst r j
  obtain ⟨v,p⟩ := p.barSync h rfl rfl meet
  have p := p.branch (w:=ind (n=0)) h rfl rfl rfl
  rw [ite_eq_left (ind_zero hn)] at p
  have p := p.alu (ns:=[u,31]) (w:=ind (31 < u)) h rfl rfl rfl rfl rfl
    (by rw [a_gtu,Nat.mod_eq_of_lt (by decide : 31 < 2^32),Nat.mod_eq_of_lt (by omega)])
  have p := read_field H h ok hc p rfl rfl rfl rfl (by decide) (table H t.1 hc).output
  have p := p.alu (ns:=[C.tensor (t.1.val/48) (t.1.val%8) 6])
    (w:=C.tensor (t.1.val/48) (t.1.val%8) 6) h rfl rfl rfl rfl rfl rfl
  exact ⟨v,p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩

end Lachesis.Dispatch.Combine

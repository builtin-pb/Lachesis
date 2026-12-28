import Kernels.MoeDispatch.Combine.Prelude

/-! # Selecting the map warp

An empty rank exits immediately after the exchange. Every thread
of a live block loads its output base. Warp one takes the map path. -/

namespace Lachesis.Dispatch.Combine
open Front Flow

def preserved (x u y : Nat) : Regs :=
  [(2,256),(4,7168),(10,x),(11,14336),(15,u),(43,y)]

def selected (x u y : Nat) : Regs :=
  (45,ind (u/32 ≠ 1))::(8,rowBytes)::(9,262144)::preserved x u y

variable {C : Calls} {S : Launches} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)} {i j r n x u : Nat}

theorem empty (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (p : T.Walk i i Site.combineCheck 0 (atCheck 0 x u) []) :
    T.Walk i (i+2) (S.prog.env t).code.length 0 [] [(i+1,⟨[[.exit]],[]⟩)] := by
  have p := p.branch (w:=1) h rfl rfl rfl
  rw [ite_eq_right (by decide : (1:Nat) ≠ 0)] at p
  exact p.exit h rfl rfl

private theorem warp_mask : ∀ u : Fin 256,
    AluOp.apply (.and 32) [u.val,992] = u.val/32*32 := by decide +kernel

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1500000 in
theorem select (H : History S C)
    (h : OfText (S.prog.env t) combineText.line Site.combineEnd 0)
    (ok : AllowsParams (S:=S) t.1 allow)
    (hc : t.1.val/8%6 = 5) (hr : t.1.val%8 = r) (hj : t.1.val/48 = j)
    (hn : n ≠ 0) (hu : u < 256)
    (p : T.Walk i i Site.combineCheck 0 (atCheck n x u) []) :
    T.Walk i (i+5) 58 0 (selected x u (C.tensor j r 6))
      [(i+1,field (S:=S) t.1 0 (C.tensor j r 6))] := by
  subst r j
  have p := p.branch (w:=ind (n=0)) h rfl rfl rfl
  rw [ite_eq_left (ind_zero hn)] at p
  have p := read_field H h ok hc p rfl rfl rfl rfl (by decide) (table H t.1 hc).output
  have p := p.alu (ns:=[C.tensor (t.1.val/48) (t.1.val%8) 6])
    (w:=C.tensor (t.1.val/48) (t.1.val%8) 6) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[u,992]) (w:=u/32*32) h rfl rfl rfl rfl rfl (warp_mask ⟨u,hu⟩)
  have p := p.alu (ns:=[u/32*32,32]) (w:=ind (u/32 ≠ 1)) h rfl rfl rfl rfl rfl
    (by rw [setp_s32 (by omega) (by decide)]; simp [Cmp.test,ind]; split_ifs <;> omega)
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.Dispatch.Combine

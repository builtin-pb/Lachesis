import Kernels.AllReduce.Norm.MathResidual

/-! # Addressing and packing the two results of a lane -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

/-- Registers in execution order, high pair first. -/
def quad (a b c d k : ℕ) : ℕ :=
  let hi := cat 16 d c
  let lo := cat 16 b a
  [hi,lo,cat 32 hi lo].getD k 0

theorem quad_values (a b c d : ℕ) : PackFour a b c d
    (quad a b c d 1) (quad a b c d 0) (quad a b c d 2) :=
  ⟨(gives_apply rfl).mpr rfl,(gives_apply rfl).mpr rfl,(gives_apply rfl).mpr rfl⟩

def prenormed (V : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k<134 then V k else
  if k<137 then quad (V 120) (V 121) (V 126) (V 127) (k-134)
  else quad (V 108) (V 109) (V 114) (V 115) (k-137)

variable {S : Launches} {C : Calls} {t : S.Thread} {j r n x u a d s q z i m : ℕ}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1)}
    {V : ℕ → ℕ} {f g : VectorRead}

theorem result_address (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    {y : Arr} (hy : y.Written) {sp : Win} (hw : sp = .sp .global ∨ sp = .generic)
    (hx : x<n) (hu : u<896) :
    let b := C.place (C.tensor j r y)
    let p := b+(14336*x+16*u)
    AluOp.apply (.setp .eq 64 false) [b,0] = 0 ∧ p < 2^64 ∧
      (S.prog.env t).elems sp 8 2 p = some (heapVec t.1.val (9+y.nth) (14336*x+16*u) 8 2) := by
  let b := C.place (C.tensor j r y)
  have h := hl.tensor_at (H.admits t.1) y
  have size : y.size n = 14336*n := by rcases hy with rfl|rfl <;> rfl
  have bound := h.bound
  rw [size] at bound
  have he : 14336*x+16*u+16 ≤ 14336*n := by omega
  obtain ⟨al,nonzero⟩ := H.contract.aligned.2.2 (C.tensor j r y)
  refine ⟨?_,by omega,H.elems_heap t hw h (by decide) (by omega) (by rw [size]; omega)⟩
  rw [a_eq]
  exact ind_zero (by omega)

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

theorem leave_residual (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    (h : OfText (S.prog.env t) normText.line Site.normEnd 0)
    (hi : n≤2048) (hx : x<n) (hu : u<896)
    (p : T.Walk i (i+18) 118 m (added V (atRows n x u a d s q z)) (inputs t.1.val x u i f g)) :
    T.Walk i (i+32) 132 m (added V (atRows n x u a d s q z))
      (rowActs (S:=S) t.1 C j r x u i f g (prenormed V)) := by
  let b := C.place (C.tensor j r .prenormed)
  let o := 14336*x+16*u
  let Y := prenormed V
  obtain ⟨nonzero,bound,mem⟩ := result_address (y:=.prenormed) H hl (.inr rfl) (.inl rfl) hx hu
  have p := p.field (x:=128) (o:=8) (n:=8) H h rfl rfl rfl (.inr rfl) rfl (by decide) hl.written.2
  have p := p.alu (ns:=[b,0]) (w:=0) h rfl rfl rfl rfl rfl nonzero
  have p := p.branch (w:=0) h rfl rfl rfl
  rw [ite_eq_left rfl] at p
  have p := p.alu (ns:=[b]) (w:=b) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[7168,x,8*u]) (w:=7168*x+8*u) h rfl rfl rfl rfl rfl
    (by rw [a_mad,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns:=[7168*x+8*u,2]) (w:=o) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide)]; omega)
  have p := p.alu (ns:=[b,o]) (w:=b+o) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt bound)
  have p := p.alu (ns:=[V 126,V 127]) (w:=Y 134) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[V 120,V 121]) (w:=Y 135) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[Y 135,Y 134]) (w:=Y 136) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[V 114,V 115]) (w:=Y 137) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[V 108,V 109]) (w:=Y 138) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[Y 138,Y 137]) (w:=Y 139) h rfl rfl rfl rfl rfl rfl
  have p := p.put (xs:=[Y 139,Y 136]) h rfl rfl
    (show some (ofInt 64 (↑(b+o)+0)) = some (b+o) from
      congrArg some (ofInt_add (by omega) bound)) rfl mem
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

end Lachesis.AllReduce.Norm

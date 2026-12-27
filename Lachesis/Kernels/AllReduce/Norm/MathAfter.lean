import Kernels.AllReduce.Norm.MathWeight

/-! # PC 306–371 of the norm

The output pointer is nonzero and the lane's two 64-bit stores are
in bounds. Combining the three segments gives the register facts for
all of the row arithmetic. -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread} {j r n x u a d s q z i m : ℕ}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1)}
    {P W F Y : ℕ → ℕ} {f g w : VectorRead}

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

private theorem leave_output (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    (h : OfText (S.prog.env t) normText.line Site.normEnd 0)
    (hi : n≤2048) (hx : x<n) (hu : u<896)
    (p : T.Walk i (i+53) 359 m (weighted Y ((16,7168)::(38,8*u)::atGrid n x u a d s q z)) (scaleActs (S:=S) t.1 x u i w)) :
    T.Walk i (i+66) Site.normGrid m (atGrid n x u a d s q z)
      (outActs (S:=S) t.1 C j r x u i w (result P W w F Y)) := by
  let b := C.place (C.tensor j r .output)
  let o := 14336*x+16*u
  let R := result P W w F Y
  obtain ⟨nonzero,bound,mem⟩ := result_address (y:=.output) H hl (.inl rfl) (.inr rfl) hx hu
  have p := p.field (x:=378) (o:=0) (n:=8) H h rfl rfl rfl (.inr rfl) rfl (by decide) hl.written.1
  have p := p.alu (ns:=[b,0]) (w:=0) h rfl rfl rfl rfl rfl nonzero
  have p := p.branch (w:=0) h rfl rfl rfl
  rw [ite_eq_left rfl] at p
  have p := p.alu (ns:=[7168,x,8*u]) (w:=7168*x+8*u) h rfl rfl rfl rfl rfl
    (by rw [a_mad,Nat.mod_eq_of_lt (by omega)])
  have p := p.alu (ns:=[7168*x+8*u,2]) (w:=o) h rfl rfl rfl rfl rfl
    (by rw [a_wide (by omega) (by decide)]; omega)
  have p := p.alu (ns:=[b,o]) (w:=b+o) h rfl rfl rfl rfl rfl (Nat.mod_eq_of_lt bound)
  have p := p.alu (ns:=[Y 372,Y 377]) (w:=R 383) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[Y 360,Y 365]) (w:=R 384) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[R 384,R 383]) (w:=R 385) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[Y 348,Y 353]) (w:=R 386) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[Y 336,Y 341]) (w:=R 387) h rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns:=[R 387,R 386]) (w:=R 388) h rfl rfl rfl rfl rfl rfl
  have p := p.put (xs:=[R 388,R 385]) h rfl rfl
    (show some (ofInt 64 (↑(b+o)+0)) = some (b+o) from
      congrArg some (ofInt_add (by omega) bound)) rfl mem
  exact p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)

private theorem complete (rows : Rows f g P) (eq : W 95=P 95)
    (first : WarpAdds W 95 280 294) (second : WarpAdds W 301 305 278)
    (scale : NormScale (factors P W w F)) (weights : ∀ k<4, WeightPair (result P W w F Y) k) :
    NormData (result P W w F Y) := by
  refine ⟨?_,?_,?_,?_,rows.high,rows.low,?_,?_,?_,?_,?_,?_,?_,
    weights 0 (by decide),weights 1 (by decide),weights 2 (by decide),weights 3 (by decide),
    quad_values (Y 360) (Y 365) (Y 372) (Y 377),quad_values (Y 336) (Y 341) (Y 348) (Y 353)⟩
  · cases rows.pairs 0 (by decide); constructor <;> assumption
  · cases rows.pairs 1 (by decide); constructor <;> assumption
  · cases rows.pairs 2 (by decide); constructor <;> assumption
  · cases rows.pairs 3 (by decide); constructor <;> assumption
  · cases rows.squares 0 (by decide); constructor <;> assumption
  · cases rows.squares 1 (by decide); constructor <;> assumption
  · cases rows.squares 2 (by decide); constructor <;> assumption
  · cases rows.squares 3 (by decide); constructor <;> assumption
  · refine ⟨?_,first.add8,first.add4,first.add2,first.add1⟩
    change Plus (P 95) (W 280) (W 282)
    rw [←eq]; exact first.add16
  · cases second; constructor <;> assumption
  · cases scale; constructor <;> assumption

theorem after (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    (h : OfText (S.prog.env t) normText.line Site.normEnd 0)
    (hn : 8 ≤ t.1.val%16) (hi : n≤2048) (hx : x<n) (hu : u<896) (block : t.2.1.val=x)
    (rows : Rows f g P) (eq : W 95=P 95)
    (first : WarpAdds W 95 280 294) (second : WarpAdds W 301 305 278)
    (p : T.Walk i i 306 m ((278,W 278)::across n x u a d s q z P) []) :
    ∃ (w : VectorRead) (R : ℕ → ℕ), NormData R ∧ (∀ k<163, R k=P k) ∧ (∀ k, 278≤k → k<318 → R k=W k) ∧
      (∀ l<4, R (325+l)=w.get l) ∧ T.Walk i (i+66) Site.normGrid m (atGrid n x u a d s q z)
        (outActs (S:=S) t.1 C j r x u i w R) := by
  obtain ⟨w,F,sc,p⟩ := scale (W:=W) H hl h hn hu block rows p
  obtain ⟨Y,weights,p⟩ := weight (W:=W) h p
  refine ⟨w,_,complete rows eq first second sc weights,?_,?_,?_,
    leave_output H hl h hi hx hu p⟩
  · intro k hk
    simp only [result,factors,ite_eq_left (by omega : k<330),ite_eq_left hk]
  · intro k lo hi
    simp only [result,factors,ite_eq_left (by omega : k<330),ite_eq_right (by omega : ¬ k<163),ite_eq_left hi]
  · intro k hk; interval_cases k <;> rfl

#print axioms after

end Lachesis.AllReduce.Norm

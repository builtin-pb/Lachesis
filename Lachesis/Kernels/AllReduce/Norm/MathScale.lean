import Kernels.AllReduce.Norm.MathShape
import Proofs.Kit.ApproxTotal

/-! # The final scale and the fourth shared vector load, PC 306–314 -/

namespace Lachesis.AllReduce
open Front Lachesis.Flow Lachesis.Float

/-- An approximate instruction can always issue. Record the particular
result chosen, including when the numerical rule leaves it arbitrary. -/
private theorem approximate {L : Type} {e : Env Reg L} {good : StepOut L → Prop} {T : Track e good}
    {i j pc m x : ℕ} {b : Regs} {rs : List (ℕ × StepOut L)} {g : Fn}
    {as : List (Src Reg)} {ns : List ℕ} (p : T.Walk i j pc m b rs)
    (h : OfText e normText.line Site.normEnd 0) (live : Nat.blt pc Site.normEnd = true)
    (hc : normText.line pc = (none,.approx g true x as))
    (hv : vals 0 b as = some ns) (hl : as.length = g.arity) :
    ∃ v, Holds g true ns v ∧ T.Walk i (j+1) (pc+1) m ((x,v)::b) rs := by
  have read := p.here.kn.opds h hv
  have can : Can e (T.state j) (.approx g true x as) := by
    let pick : Pick :=
      { num := fun _ => 0, approx := fun fn ftz vs => some ⟨_,(holds_total fn ftz vs).choose_spec⟩ }
    refine ⟨.all,pick,⟨[],[]⟩,((T.state j).set x (holds_total g true ns).choose).adv,?_⟩
    simp [Instr.step,read,hl,guard,pick]
  obtain ⟨_,c,step⟩ := T.took (p.here.fetch h live hc) can
  simp [Instr.step,read,hl,guard,Option.bind_eq_some_iff] at step
  obtain ⟨v,got,eq,hz⟩ := step
  have holds : Holds g true ns v := by
    cases hx : c.approx g true ns with
    | none => rw [hx] at got; cases got
    | some r =>
      rw [hx] at got
      have same : r.val = v := Option.some.inj got
      exact same ▸ r.property
  refine ⟨v,holds,p.path.silent (p.live h live) eq.symm,?_⟩
  rw [← hz]; exact (p.here.set _ _).next

namespace Norm

variable {S : Launches} {C : Calls} {t : S.Thread} {j r n x u a d s q z i m : ℕ}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1)}
    {P W : ℕ → ℕ} {f g : VectorRead}

/-- P is the prefix up to the sum of squares, W the warp reductions,
F the conversion, division, addition and reciprocal square root. -/
def factors (P W : ℕ → ℕ) (w : VectorRead) (F : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k<163 then P k else if k<318 then W k else
  if k=322 then epsilon else if k<325 then F k else if k<329 then w.get (k-325) else 0

def atScale (n x u a d s q z : ℕ) (P : ℕ → ℕ) (w : VectorRead) (F : ℕ → ℕ) : Regs :=
  [(324,F 324),(325,w.get 0),(326,w.get 1),(327,w.get 2),(328,w.get 3),(329,0)] ++
    across n x u a d s q z P

def scaleActs (κ : Fin S.launches.length) (x u i : ℕ) (w : VectorRead) : Actions :=
  [(i+4,argumentRead (S:=S) κ 592 4 (.num epsilon)),
   (i+7,readVec (sharedVec κ.val x rowName (28672+16*u) 4 4) .weak w.told),
   (i+8,argumentRead (S:=S) κ 596 4 (.num 0))]

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

theorem scale (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    (h : OfText (S.prog.env t) normText.line Site.normEnd 0)
    (hn : 8 ≤ t.1.val%16) (hu : u<896) (block : t.2.1.val=x)
    (rows : Rows f g P)
    (p : T.Walk i i 306 m ((278,W 278)::across n x u a d s q z P) []) :
    ∃ w F, NormScale (factors P W w F) ∧
      T.Walk i (i+9) 315 m (atScale n x u a d s q z P w F) (scaleActs (S:=S) t.1 x u i w) := by
  subst x
  have p := p.alu (ns:=[8*u,7168]) (w:=0) h rfl rfl rfl rfl rfl
    (by rw [a_geu]; exact ind_zero (by omega))
  obtain ⟨v320,h320,p⟩ := p.float (ns:=[7168]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v321,h321,p⟩ := approximate (ns:=[W 278,v320]) p h rfl rfl rfl rfl
  have p := p.branch (w:=0) h rfl rfl rfl
  rw [ite_eq_left rfl] at p
  have p := p.field (x:=322) (o:=592) (n:=4) H h rfl rfl rfl (.inl rfl)
    rfl (by decide) hl.epsilon.1
  obtain ⟨v323,h323,p⟩ := p.float (ns:=[v321,epsilon]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v324,h324,p⟩ := approximate (ns:=[v323]) p h rfl rfl rfl rfl
  obtain ⟨v,c,p⟩ := p.read4 h rfl rfl
    (show some (ofInt 32 (↑(1280+(28672+16*u))+0)) = some (1280+(28672+16*u)) from
      congrArg some (ofInt_add (by omega) (by omega)))
    (H.row_vec t hn (by omega) (by omega))
  have p := p.field (x:=329) (o:=596) (n:=4) H h rfl rfl rfl (.inl rfl)
    rfl (by decide) hl.epsilon.2
  let F := fun k => [v320,v321,epsilon,v323,v324].getD (k-320) 0
  refine ⟨⟨v,c⟩,F,⟨rows.size,?_,h321,rfl,h323,h324,rfl⟩,
    p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
  rw [show factors P W ⟨v,c⟩ F 16 = 7168 from rows.size]; exact h320

end Norm
end Lachesis.AllReduce

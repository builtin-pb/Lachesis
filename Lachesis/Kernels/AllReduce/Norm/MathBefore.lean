import Kernels.AllReduce.Norm.MathStore

/-! # PC 100–155 of the norm

The prenormed output is sent first. The following twenty-four
instructions square the same numbers and accumulate to register 95. -/

namespace Lachesis.AllReduce.Norm
open Front Lachesis.Flow

variable {S : Launches} {C : Calls} {t : S.Thread} {j r n x u a d s q z i m : ℕ}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1)}
    {V : ℕ → ℕ} {f g : VectorRead}

set_option maxRecDepth 6000
set_option maxHeartbeats 1700000

private theorem squares (h : OfText (S.prog.env t) normText.line Site.normEnd 0)
    (res : Residual f g V)
    (p : T.Walk i (i+32) 132 m (added V (atRows n x u a d s q z))
        (rowActs (S:=S) t.1 C j r x u i f g (prenormed V))) :
    ∃ P, Rows f g P ∧ T.Walk i (i+56) 156 m ((95,P 95)::across n x u a d s q z P)
      (rowActs (S:=S) t.1 C j r x u i f g P) := by
  obtain ⟨v140,h140,p⟩ := p.float (ns:=[V 108]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v141,h141,p⟩ := p.float (ns:=[v140,v140]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v142,h142,p⟩ := p.float (ns:=[v141,0]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v143,h143,p⟩ := p.float (ns:=[V 109]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v144,h144,p⟩ := p.float (ns:=[v143,v143]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v145,h145,p⟩ := p.float (ns:=[v142,v144]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v146,h146,p⟩ := p.float (ns:=[V 114]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v147,h147,p⟩ := p.float (ns:=[v146,v146]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v148,h148,p⟩ := p.float (ns:=[v145,v147]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v149,h149,p⟩ := p.float (ns:=[V 115]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v150,h150,p⟩ := p.float (ns:=[v149,v149]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v151,h151,p⟩ := p.float (ns:=[v148,v150]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v152,h152,p⟩ := p.float (ns:=[V 120]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v153,h153,p⟩ := p.float (ns:=[v152,v152]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v154,h154,p⟩ := p.float (ns:=[v151,v153]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v155,h155,p⟩ := p.float (ns:=[V 121]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v156,h156,p⟩ := p.float (ns:=[v155,v155]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v157,h157,p⟩ := p.float (ns:=[v154,v156]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v158,h158,p⟩ := p.float (ns:=[V 126]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v159,h159,p⟩ := p.float (ns:=[v158,v158]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v160,h160,p⟩ := p.float (ns:=[v157,v159]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v161,h161,p⟩ := p.float (ns:=[V 127]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v162,h162,p⟩ := p.float (ns:=[v161,v161]) h rfl rfl rfl rfl (by decide)
  obtain ⟨v95,h95,p⟩ := p.float (ns:=[v160,v162]) h rfl rfl rfl rfl (by decide)
  let P (k : ℕ) := if k=16 then 7168 else if k=95 then v95 else if k<140 then prenormed V k else
    [v140,v141,v142,v143,v144,v145,v146,v147,v148,v149,v150,v151,
     v152,v153,v154,v155,v156,v157,v158,v159,v160,v161,v162].getD (k-140) 0
  refine ⟨P,⟨rfl,?_,?_,?_,quad_values (V 120) (V 121) (V 126) (V 127),
      quad_values (V 108) (V 109) (V 114) (V 115),?_⟩,
    p.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial)⟩
  · intro k hk; have e := res.sum k hk; interval_cases k <;> exact e
  · intro k hk; have e := res.residual k hk; interval_cases k <;> exact e
  · intro k hk
    have hr := res.pairs k hk
    interval_cases k <;> cases hr <;> constructor <;> assumption
  · intro k hk; interval_cases k
    · exact ⟨h140,h141,h142,h143,h144,h145⟩
    · exact ⟨h146,h147,h148,h149,h150,h151⟩
    · exact ⟨h152,h153,h154,h155,h156,h157⟩
    · exact ⟨h158,h159,h160,h161,h162,h95⟩

theorem before (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    (h : OfText (S.prog.env t) normText.line Site.normEnd 0)
    (hn : 8 ≤ t.1.val%16) (hi : n≤2048) (hx : x<n) (hu : u<896) (block : t.2.1.val=x)
    (p : T.Walk i i 100 m (atRows n x u a d s q z) []) :
    ∃ f g P, Rows f g P ∧ T.Walk i (i+56) 156 m ((95,P 95)::across n x u a d s q z P)
      (rowActs (S:=S) t.1 C j r x u i f g P) := by
  obtain ⟨f,g,V,res,p⟩ := residual H h hn hu block p
  exact ⟨f,g,squares h res (leave_residual H hl h hi hx hu p)⟩

#print axioms before

end Lachesis.AllReduce.Norm

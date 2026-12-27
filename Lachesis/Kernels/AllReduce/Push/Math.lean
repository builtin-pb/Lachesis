import Kernels.AllReduce.Push.MathAdd

/-! # PC 398–605 and 618–625 of the push

The eight packed halves depend only on the rounded sums. Their
deterministic packing can be computed before the address check.
The later walk identifies register 581 with that computation. -/

namespace Lachesis.AllReduce.Push
open Front Lachesis.Flow
open Poll (lookup_ne lookup_head)

def narrowed (R : ℕ → ℕ) (b : Regs) : Regs :=
  normalized 542 (fun k => R (542+k)) b

variable {L : Type} {e : Env Reg L} {good : StepOut L → Prop} {T : Track e good}
    {i j m : ℕ} {b b' : Regs} {rs : List (ℕ × StepOut L)}
    {V : ℕ → ℕ → ℕ} {R : ℕ → ℕ}

private theorem packed (b : Regs) : ∃ R, Snapshot b 550 R ∧ PushPack R := by
  let Y (z : ℕ) := (b.lookup z).getD 0
  let pair (z : ℕ) := cat 16 (sent (Y (z+1))) (sent (Y z))
  let w := cat 32 (pair 544) (pair 542)
  let v := cat 64 (pair 546) w
  let u := cat 96 (pair 548) v
  let R (z : ℕ) := if z<577 then Y z else if z=581 then u else pair (542+2*(z-577))
  refine ⟨R,fun z hz => ite_eq_left (by omega : z<577),?_⟩
  constructor
  · exact (gives_apply rfl).mpr rfl
  · exact (gives_apply rfl).mpr rfl
  · exact (gives_apply rfl).mpr rfl
  · exact (gives_apply rfl).mpr rfl
  · exact ⟨pair 542,w,v,(gives_apply rfl).mpr rfl,(gives_apply rfl).mpr rfl,
      (gives_apply rfl).mpr rfl,(gives_apply rfl).mpr rfl⟩

theorem math (h : OfText e text.line Site.pushEnd 0) (p : T.Walk i j 398 m b rs)
    (hv : ∀ q<8, ∀ d<4, b.lookup (136+4*q+d) = some (V q d))
    (keep : ∀ x v, b'.lookup x = some v → x < 342 ∧ b.lookup x = some v) :
    ∃ k R, T.Walk i k 606 m (narrowed R b') rs ∧ PushData R ∧ PushNarrow R ∧ PushPack R ∧
      (∀ q<8, ∀ d<4, R (136+4*q+d) = V q d) ∧ k ≤ j+208 := by
  obtain ⟨c,w,defs,proved⟩ := add h p hv
  obtain ⟨R,view,pack⟩ := packed c
  obtain ⟨data,narrow⟩ := proved R view
  have raw (k : ℕ) (hk : k<8) : c.lookup (542+k) = some (R (542+k)) := by
    obtain ⟨v,hv⟩ := defs.new (542+k) (by omega) (by omega)
    rw [view _ (by omega),hv]; rfl
  obtain ⟨k,p,len⟩ := normalize (b':=b') h w (.inr ⟨rfl,rfl⟩) raw narrow.lt (by
    intro x v hit
    obtain ⟨lo,eq⟩ := keep x v hit
    exact ⟨by omega,(defs.old _ lo).trans eq⟩)
  refine ⟨k,R,p,data,narrow,pack,?_,len⟩
  intro q hq d hd
  rw [view _ (by omega),defs.old _ (by omega),hv _ hq _ hd]; rfl

theorem pack (h : OfText e text.line Site.pushEnd 0) (p : T.Walk i j 618 m b rs)
    (pack : PushPack R) (hv : ∀ k<8, b.lookup (542+k) = some (sent (R (542+k))))
    (keep : ∀ x v, b'.lookup x = some v → x < 577 ∧ b.lookup x = some v) :
    T.Walk i (j+8) 626 m ((581,R 581)::b') rs := by
  have val (k : ℕ) (lo : 542 ≤ k) (hi : k < 550) : b.lookup k = some (sent (R k)) := by
    have := hv (k-542) (by omega)
    rwa [show 542+(k-542)=k by omega] at this
  have p := p.alu (ns:=[sent (R 542),sent (R 543)]) (w:=R 577) h rfl rfl
    (by simp (disch:=decide) only [vals,opd,val]) rfl rfl ((gives_apply rfl).mp pack.p0).symm
  have p := p.alu (ns:=[sent (R 544),sent (R 545)]) (w:=R 578) h rfl rfl
    (by simp (disch:=decide) only [vals,opd,lookup_ne,val]) rfl rfl ((gives_apply rfl).mp pack.p1).symm
  have p := p.alu (ns:=[sent (R 546),sent (R 547)]) (w:=R 579) h rfl rfl
    (by simp (disch:=decide) only [vals,opd,lookup_ne,val]) rfl rfl ((gives_apply rfl).mp pack.p2).symm
  have p := p.alu (ns:=[sent (R 548),sent (R 549)]) (w:=R 580) h rfl rfl
    (by simp (disch:=decide) only [vals,opd,lookup_ne,val]) rfl rfl ((gives_apply rfl).mp pack.p3).symm
  obtain ⟨u,v,w,a,f,g,r⟩ := pack.pack
  have p := p.alu (ns:=[R 577]) (w:=u) h rfl rfl rfl rfl rfl ((gives_apply rfl).mp a).symm
  have p := p.alu (ns:=[u,R 578]) (w:=v) h rfl rfl rfl rfl rfl ((gives_apply rfl).mp f).symm
  have p := p.alu (ns:=[v,R 579]) (w:=w) h rfl rfl rfl rfl rfl ((gives_apply rfl).mp g).symm
  have p := p.alu (ns:=[w,R 580]) (w:=R 581) h rfl rfl rfl rfl rfl ((gives_apply rfl).mp r).symm
  refine p.select ?_
  intro x v hit
  by_cases eq : x=581
  · subst x; rw [lookup_head] at hit ⊢; exact hit
  rw [lookup_ne eq] at hit
  obtain ⟨lt,hw⟩ := keep x v hit
  iterate 8 rw [lookup_ne (by omega)]
  exact hw

#print axioms math
#print axioms pack

end Lachesis.AllReduce.Push

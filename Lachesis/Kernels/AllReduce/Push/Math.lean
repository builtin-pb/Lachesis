import Kernels.AllReduce.Push.MathAdd

/-! # PC 413–620 and 633–640 of the push

The eight packed halves depend only on the rounded sums. Their
deterministic packing can be computed before the address check.
The later walk identifies register 595 with that computation. -/

namespace Lachesis.AllReduce.Push
open Front Lachesis.Flow
open Poll (lookup_ne lookup_head)

def narrowed (R : ℕ → ℕ) (b : Regs) : Regs :=
  normalized 556 (fun k => R (556+k)) b

variable {L : Type} {e : Env Reg L} {good : StepOut L → Prop} {T : Track e good}
    {i j m : ℕ} {b b' : Regs} {rs : List (ℕ × StepOut L)}
    {V : ℕ → ℕ → ℕ} {R : ℕ → ℕ}

private theorem packed (b : Regs) : ∃ R, Snapshot b 564 R ∧ PushPack R := by
  let Y (z : ℕ) := (b.lookup z).getD 0
  let pair (z : ℕ) := cat 16 (sent (Y (z+1))) (sent (Y z))
  let w := cat 32 (pair 558) (pair 556)
  let v := cat 64 (pair 560) w
  let u := cat 96 (pair 562) v
  let R (z : ℕ) := if z<591 then Y z else if z=595 then u else pair (556+2*(z-591))
  refine ⟨R,fun z hz => ite_eq_left (by omega : z<591),?_⟩
  constructor
  · exact (gives_apply rfl).mpr rfl
  · exact (gives_apply rfl).mpr rfl
  · exact (gives_apply rfl).mpr rfl
  · exact (gives_apply rfl).mpr rfl
  · exact ⟨pair 556,w,v,(gives_apply rfl).mpr rfl,(gives_apply rfl).mpr rfl,
      (gives_apply rfl).mpr rfl,(gives_apply rfl).mpr rfl⟩

theorem math (h : OfText e text.line Site.pushEnd 0) (p : T.Walk i j 413 m b rs)
    (hv : ∀ q<8, ∀ d<4, b.lookup (150+4*q+d) = some (V q d))
    (keep : ∀ x v, b'.lookup x = some v → x < 356 ∧ b.lookup x = some v) :
    ∃ k R, T.Walk i k 621 m (narrowed R b') rs ∧ PushData R ∧ PushNarrow R ∧ PushPack R ∧
      (∀ q<8, ∀ d<4, R (150+4*q+d) = V q d) ∧ k ≤ j+208 := by
  obtain ⟨c,w,defs,proved⟩ := add h p hv
  obtain ⟨R,view,pack⟩ := packed c
  obtain ⟨data,narrow⟩ := proved R view
  have raw (k : ℕ) (hk : k<8) : c.lookup (556+k) = some (R (556+k)) := by
    obtain ⟨v,hv⟩ := defs.new (556+k) (by omega) (by omega)
    rw [view _ (by omega),hv]; rfl
  obtain ⟨k,p,len⟩ := normalize (b':=b') h w (.inr ⟨rfl,rfl⟩) raw narrow.lt (by
    intro x v hit
    obtain ⟨lo,eq⟩ := keep x v hit
    exact ⟨by omega,(defs.old _ lo).trans eq⟩)
  refine ⟨k,R,p,data,narrow,pack,?_,len⟩
  intro q hq d hd
  rw [view _ (by omega),defs.old _ (by omega),hv _ hq _ hd]; rfl

theorem pack (h : OfText e text.line Site.pushEnd 0) (p : T.Walk i j 633 m b rs)
    (pack : PushPack R) (hv : ∀ k<8, b.lookup (556+k) = some (sent (R (556+k))))
    (keep : ∀ x v, b'.lookup x = some v → x < 591 ∧ b.lookup x = some v) :
    T.Walk i (j+8) 641 m ((595,R 595)::b') rs := by
  have val (k : ℕ) (lo : 556 ≤ k) (hi : k < 564) : b.lookup k = some (sent (R k)) := by
    have := hv (k-556) (by omega)
    rwa [show 556+(k-556)=k by omega] at this
  have p := p.alu (ns:=[sent (R 556),sent (R 557)]) (w:=R 591) h rfl rfl
    (by simp (disch:=decide) only [vals,opd,val]) rfl rfl ((gives_apply rfl).mp pack.p0).symm
  have p := p.alu (ns:=[sent (R 558),sent (R 559)]) (w:=R 592) h rfl rfl
    (by simp (disch:=decide) only [vals,opd,lookup_ne,val]) rfl rfl ((gives_apply rfl).mp pack.p1).symm
  have p := p.alu (ns:=[sent (R 560),sent (R 561)]) (w:=R 593) h rfl rfl
    (by simp (disch:=decide) only [vals,opd,lookup_ne,val]) rfl rfl ((gives_apply rfl).mp pack.p2).symm
  have p := p.alu (ns:=[sent (R 562),sent (R 563)]) (w:=R 594) h rfl rfl
    (by simp (disch:=decide) only [vals,opd,lookup_ne,val]) rfl rfl ((gives_apply rfl).mp pack.p3).symm
  obtain ⟨u,v,w,a,f,g,r⟩ := pack.pack
  have p := p.alu (ns:=[R 591]) (w:=u) h rfl rfl rfl rfl rfl ((gives_apply rfl).mp a).symm
  have p := p.alu (ns:=[u,R 592]) (w:=v) h rfl rfl rfl rfl rfl ((gives_apply rfl).mp f).symm
  have p := p.alu (ns:=[v,R 593]) (w:=w) h rfl rfl rfl rfl rfl ((gives_apply rfl).mp g).symm
  have p := p.alu (ns:=[w,R 594]) (w:=R 595) h rfl rfl rfl rfl rfl ((gives_apply rfl).mp r).symm
  refine p.select ?_
  intro x v hit
  by_cases eq : x=595
  · subst x; rw [lookup_head] at hit ⊢; exact hit
  rw [lookup_ne eq] at hit
  obtain ⟨lt,hw⟩ := keep x v hit
  iterate 8 rw [lookup_ne (by omega)]
  exact hw

#print axioms math
#print axioms pack

end Lachesis.AllReduce.Push

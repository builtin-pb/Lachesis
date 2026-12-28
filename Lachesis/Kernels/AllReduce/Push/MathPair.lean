import Kernels.AllReduce.Push.MathNormalize

/-! # Each pair of addends

All 32 instances follow the same five instructions. The first rank
adds to zero. Every other rank reads two sums written one rank earlier.
Register definitions inside this segment never overwrite one another. -/

namespace Lachesis.AllReduce
open Front Lachesis.Flow Lachesis.Float
open Poll (lookup_ne lookup_head)

/-- Below n, R records the values written so far. -/
def Snapshot (b : Regs) (n : ℕ) (R : ℕ → ℕ) : Prop :=
  ∀ z < n, R z = (b.lookup z).getD 0

/-- Appending a range of consecutive definitions to a register list. -/
structure Defined (b c : Regs) (x y : ℕ) : Prop where
  old : ∀ z < x, c.lookup z = b.lookup z
  new : ∀ z, x ≤ z → z < y → ∃ v, c.lookup z = some v

variable {b c d : Regs} {x y z : ℕ} {R : ℕ → ℕ}

theorem Defined.before (h : Defined b c x y) (le : x ≤ y) (s : Snapshot c y R) :
    Snapshot b x R := fun u hu => by rw [s u (by omega), h.old u hu]

theorem Defined.join (h : Defined b c x y) (k : Defined c d y z) (le : x ≤ y) :
    Defined b d x z where
  old _ hu := (k.old _ (hu.trans_le le)).trans (h.old _ hu)
  new u lo hi := by
    by_cases lt : u < y
    · rw [k.old _ lt]; exact h.new _ lo lt
    exact k.new _ (by omega) hi

namespace Push

private def previous (q y : ℕ) : Src Reg := if q=0 then .imm 0 else .reg y

private theorem pair_text {q d : ℕ} (hq : q<8) (hd : d<4) :
    let p := 413+20*q+5*d
    let x := 356+24*q+6*d
    let z := 335+24*q+6*d
    text.line p = (none,.unpack 16 [x,x+1] (.reg (150+4*q+d))) ∧
    text.line (p+1) = (none,.alu (.fcvt (.flt bf16) f32 1 1 .rn false false false)
      (x+2) [.reg x]) ∧
    text.line (p+2) = (none,.alu (.flt .add f32 1 .rn true false)
      (x+3) [.reg (x+2),previous q z]) ∧
    text.line (p+3) = (none,.alu (.fcvt (.flt bf16) f32 1 1 .rn false false false)
      (x+4) [.reg (x+1)]) ∧
    text.line (p+4) = (none,.alu (.flt .add f32 1 .rn true false)
      (x+5) [.reg (x+4),previous q (z+2)]) := by
  interval_cases q <;> interval_cases d <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

variable {L : Type} {e : Env Reg L} {good : StepOut L → Prop} {T : Track e good}
    {i j m q t v : ℕ} {rs : List (ℕ × StepOut L)}

private theorem add_src {k : ℕ} (hx : k < x) (s : q≠0 → ∃ u, b.lookup k = some u)
    (old : ∀ z < x, c.lookup z = b.lookup z) :
    opd 0 c (previous q k) = some (if q=0 then 0 else (b.lookup k).getD 0) := by
  by_cases h : q=0
  · simp [previous,h,opd]
  obtain ⟨u,hu⟩ := s h
  simp [previous,h,opd,old _ hx,hu]

set_option maxHeartbeats 800000 in
theorem add_pair (h : OfText e text.line Site.pushEnd 0) (hq : q < 8) (ht : t < 4)
    (p : T.Walk i j (413+20*q+5*t) m b rs) (hv : b.lookup (150+4*q+t) = some v)
    (init : ∀ z, 356 ≤ z → z < 356+24*q+6*t → ∃ u, b.lookup z = some u) :
    ∃ c, T.Walk i (j+5) (413+20*q+5*t+5) m c rs ∧
      Defined b c (356+24*q+6*t) (356+24*q+6*t+6) ∧
      ∀ R, Snapshot c (356+24*q+6*t+6) R → AddPair R q t := by
  obtain ⟨l0,l1,l2,l3,l4⟩ := pair_text hq ht
  let x := 356+24*q+6*t
  let z := 335+24*q+6*t
  let lo := if q=0 then 0 else (b.lookup z).getD 0
  let hi := if q=0 then 0 else (b.lookup (z+2)).getD 0
  have live (k : ℕ) (hk : k≤4) : Nat.blt (413+20*q+5*t+k) Site.pushEnd = true :=
    Nat.blt_eq.mpr (by unfold Site.pushEnd; omega)
  have p := p.unpack h (live 0 (by decide)) l0 hv
  obtain ⟨a,wa,p⟩ := p.float (ns:=[bits v 0 16]) h (live 1 (by decide)) l1
    (by simp (disch:=omega) only [vals,opd,lookup_ne,lookup_head]) rfl (by decide)
  obtain ⟨s,ad,p⟩ := p.float (ns:=[a,lo]) h (live 2 (by decide)) l2
    (by
      simp only [vals]
      rw [add_src (b:=b) (x:=x) (by omega) (fun _ => init _ (by omega) (by omega))
        (by intro y hy; iterate 3 rw [lookup_ne (by omega)])]; simp only [opd,lookup_head]; rfl) rfl (by decide)
  obtain ⟨a',wa',p⟩ := p.float (ns:=[bits v 16 16]) h (live 3 (by decide)) l3
    (by simp (disch:=omega) only [vals,opd,lookup_ne,lookup_head]) rfl (by decide)
  obtain ⟨s',ad',p⟩ := p.float (ns:=[a',hi]) h (live 4 (by decide)) l4
    (by
      simp only [vals]
      rw [add_src (b:=b) (x:=x) (by omega) (fun _ => init _ (by omega) (by omega))
        (by intro y hy; iterate 5 rw [lookup_ne (by omega)])]; simp only [opd,lookup_head]; rfl) rfl (by decide)
  let c : Regs := (x+5,s')::(x+4,a')::(x+3,s)::(x+2,a)::(x+1,bits v 16 16)::(x,bits v 0 16)::b
  have defs : Defined b c x (x+6) := by
    constructor
    · intro u hu
      unfold c; iterate 6 rw [lookup_ne (by omega)]
    · intro u hu hu'
      obtain ⟨k,hk,rfl⟩ : ∃ k < 6, u=x+k := ⟨u-x,by omega,by omega⟩
      interval_cases k <;> simp (disch:=omega) only [c,lookup_ne,lookup_head,Nat.add_zero,
        exists_eq',Option.some.injEq]
  refine ⟨c,p,defs,?_⟩
  intro R hr
  have old := defs.before (by omega) hr
  have input : R (150+4*q+t) = v := by rw [old _ (by omega),hv]; rfl
  have out (k : ℕ) (hk : k<6) : R (x+k) = (c.lookup (x+k)).getD 0 := hr _ (by omega)
  have e0 := out 0 (by decide)
  have e1 := out 1 (by decide)
  have e2 := out 2 (by decide)
  have e3 := out 3 (by decide)
  have e4 := out 4 (by decide)
  have e5 := out 5 (by decide)
  simp (disch:=omega) only [c,lookup_ne,lookup_head,Nat.add_zero,Option.getD_some] at e0 e1 e2 e3 e4 e5
  have l := old z (by omega)
  have r := old (z+2) (by omega)
  have prior : 337+24*q+6*t = z+2 := by omega
  have eqs : 357+24*q+6*t=x+1 ∧ 358+24*q+6*t=x+2 ∧ 359+24*q+6*t=x+3 ∧
      360+24*q+6*t=x+4 ∧ 361+24*q+6*t=x+5 := by omega
  obtain ⟨o1,o2,o3,o4,o5⟩ := eqs
  constructor
  · exact e0.trans (by rw [input])
  · rw [o1,e1,input]
  · rw [o2,e2,show 356+24*q+6*t=x by rfl,e0]; exact wa
  · rw [o2,o3,e2,e3,show 335+24*q+6*t=z by rfl,l]; exact ad
  · rw [o1,o4,e1,e4]; exact wa'
  · rw [o4,o5,e4,e5,prior,r]; exact ad'

end Push
end Lachesis.AllReduce

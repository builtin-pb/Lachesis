import Kernels.DeepSeekRouter.Cluster.Scan

/-! # The five up-shuffles

The flag is separate from the offered number. An out-of-range source
selects this lane and clears the flag. If the source made no offer, the
record carries the failure and both destinations are unconstrained. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {allow : Record → Prop} {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i : Nat}

namespace Segment

variable {j m pc c W : Nat} {b : Regs} {rs : Events} {d r z : Nat}

theorem repeatValue (p : Segment T i j pc m c b rs) (hv : b.lookup d = some z) :
    Segment T i j pc m c ((d,z)::b) rs := by
  refine ⟨⟨p.path,p.here.pc,p.here.mt,?_,trivial⟩,p.phase⟩
  intro a y h
  apply p.here.kn
  by_cases eq : a = d
  · subst a
    simp only [List.lookup_cons_self] at h
    exact hv.trans h
  rw [AllReduce.Poll.lookup_ne eq] at h
  exact h

theorem conditional {s : Shot} {x : Nat} {a : Src Reg}
    (p : Segment T i j pc m c b rs) (h : OfText (S.prog.env t) cluster.line 2254 W)
    (hp : Nat.blt pc 2254 = true)
    (hc : cluster.line pc = (some (r,true),.alu (.add 32) d [.reg d,a]))
    (hr : b.lookup r = some s.predicate) (hd : b.lookup d = some s.word)
    (ha : opd W b a = some x) :
    Segment T i (j+1) (pc+1) m c ((d,s.after x)::b) rs := by
  by_cases yes : s.predicate = 0
  · rw [Shot.after,ite_eq_left yes]
    exact (p.next h hp hc (hr.trans (congrArg some yes))).repeatValue hd
  rw [Shot.after,ite_eq_right yes]
  exact p.enabled (ns := [s.word,x]) h hp hc hr (by simp [yes])
    (by simp only [vals,ha]; simp only [opd,hd]) rfl rfl rfl

theorem up {x n a k d p : Nat}
    (q : Segment T i j (1017+4*n) (5+n) 3 b rs)
    (h : OfText (S.prog.env t) cluster.line 2254 W)
    (ha : ScanOffers (S := S) t allow) (hn : n < 5)
    (hs : cluster.line (1017+4*n) = (none,.shfl .up d p (.reg a) (.reg k) (.reg 781) (.reg 782)))
    (hc : cluster.line (1017+4*n+1) = (some (p,true),.alu (.add 32) d [.reg d,.reg a]))
    (hx : b.lookup a = some x) (hk : b.lookup k = some (2^n))
    (hz : b.lookup 781 = some 0) (hm : b.lookup 782 = some full)
    (hd : a ≠ d) (hp : a ≠ p) (dp : d ≠ p) :
    ∃ s : Shot, s.correct t allow n x ∧
      Segment T i (j+2) (1017+4*n+2) (5+n+1) 3
        ((d,s.after x)::(p,s.predicate)::(d,s.word)::b) (rs ++ [(j,s.record t n x)]) := by
  obtain ⟨y,ok⟩ := ha n hn (x%2^32)
  obtain ⟨u,v,z,hg,ht,q⟩ := q.shuffle (x := x) (k := 2^n) (n := 0) (y := y) h
    (Nat.blt_eq.mpr (by omega)) hs hx hk hz hm ok
  let s : Shot := ⟨u,v,z⟩
  refine ⟨s,⟨hg,ht⟩,q.conditional (s := s) h (Nat.blt_eq.mpr (by omega)) hc
    (by simp [s]) (by rw [AllReduce.Poll.lookup_ne dp]; simp [s]) ?_⟩
  change ((p,z)::(d,v)::b).lookup a = some x
  rwa [AllReduce.Poll.lookup_ne hp,AllReduce.Poll.lookup_ne hd]

end Segment

def sweepRegs (t : S.Thread) (k : KLaunch) (d : Contribution) (h : Nat → Nat) (z : Nat) : Regs :=
  (801,z)::(779,tid t%32)::scanIn t k d h

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1100000 in
theorem upsweep (H : History g S A B) (ht : t.1.val = 1)
    (ha : ScanOffers (S := S) t allow) (d : Contribution) (h : Nat → Nat)
    (p : Segment T i i 1017 5 3 (scanStart t A.ℓ d h) []) :
    let x := rounded A.ℓ (partialSum h 8)
    ∃ u : Nat → Shot, (∀ n < 5, (u n).correct t allow n (swept x u n)) ∧
      Segment T i (i+19) 1036 10 3 (sweepRegs t A.ℓ d h (swept x u 5)) (sweepEvents t i x u) := by
  have hw := text H ht
  let x := rounded A.ℓ (partialSum h 8)
  obtain ⟨s₀,h₀,p⟩ := p.up (n := 0) (x := x) hw ha (by decide) rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide)
  let x₁ := s₀.after x
  have p := p.alu (ns := [x₁]) (w := x₁) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [2]) (w := 2) hw rfl rfl rfl rfl rfl rfl
  obtain ⟨s₁,h₁,p⟩ := p.up (n := 1) (x := x₁) hw ha (by decide) rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide)
  let x₂ := s₁.after x₁
  have p := p.alu (ns := [x₂]) (w := x₂) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [4]) (w := 4) hw rfl rfl rfl rfl rfl rfl
  obtain ⟨s₂,h₂,p⟩ := p.up (n := 2) (x := x₂) hw ha (by decide) rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide)
  let x₃ := s₂.after x₂
  have p := p.alu (ns := [x₃]) (w := x₃) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [8]) (w := 8) hw rfl rfl rfl rfl rfl rfl
  obtain ⟨s₃,h₃,p⟩ := p.up (n := 3) (x := x₃) hw ha (by decide) rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide)
  let x₄ := s₃.after x₃
  have p := p.alu (ns := [x₄]) (w := x₄) hw rfl rfl rfl rfl rfl rfl
  have p := p.alu (ns := [16]) (w := 16) hw rfl rfl rfl rfl rfl rfl
  obtain ⟨s₄,h₄,p⟩ := p.up (n := 4) (x := x₄) hw ha (by decide) rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide)
  have p := p.alu (ns := [s₄.after x₄]) (w := s₄.after x₄) hw rfl rfl rfl rfl rfl rfl
  let u : Nat → Shot := fun | 0 => s₀ | 1 => s₁ | 2 => s₂ | 3 => s₃ | _ => s₄
  refine ⟨u,?_,p.keep (sweepRegs t A.ℓ d h (swept x u 5)) ?_⟩
  · intro n hn
    interval_cases n
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  by_cases act : slot t < 8*rows A.ℓ <;>
    simp only [sweepRegs,scanStart,scanIn,totals,Contribution.retained,act,↓reduceIte] <;>
    repeat' first | refine ⟨rfl,?_⟩ | trivial

end Lachesis.Router.Cluster

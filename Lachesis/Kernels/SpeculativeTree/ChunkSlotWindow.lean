import Kernels.SpeculativeTree.ChunkSlot
import Kernels.SpeculativeTree.FinePhasePrior

/-! # Locate each shared store between consecutive barriers -/
namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (crossing)
variable {S : Launches} {t : S.Thread} {x : Batch} {d : Trace}
    {p q : Plan} {i j k l c ph y : Nat} {rs : List (Nat × Record)} {ok : Record → Prop}

def Ends (x : Batch) (t : S.Thread) (p : Plan) (ph j : Nat) : Prop :=
  ∃ m pc, Slot (S:=S) t p j m pc none ∧ countBars x t.2.1.val (t.2.2.val/32) m = ph

structure Window (x : Batch) (t : S.Thread) (p : Plan) (ph i : Nat) : Prop where
  after : ph = 0 ∨ ∃ j, j < i ∧ Ends x t p (ph-1) j
  before : ∃ j, i < j ∧ Ends x t p ph j

theorem Window.earlier (h : Window x t p ph i) : Window x t (p.add k ok rs) ph i := by
  obtain ⟨l,hl,m,pc,s,e⟩ := h.before
  refine ⟨?_,l,hl,m,pc,s.earlier,e⟩
  rcases h.after with e|⟨j,hj,m,a,r,e⟩
  · exact .inl e
  · exact .inr ⟨j,hj,m,a,r.earlier,e⟩

theorem Ends.earlier (h : Ends x t p ph i) : Ends x t (p.add k ok rs) ph i := by
  obtain ⟨m,pc,s,e⟩ := h
  exact ⟨m,pc,s.earlier,e⟩

theorem Window.between (a : Ends x t p ph j) (b : Ends x t p (ph+1) k)
    (lo : j < i) (hi : i < k) : Window x t p (ph+1) i :=
  ⟨.inr ⟨j,lo,a⟩,k,hi,b⟩

theorem Ends.copy {a : CoarseStage.Trace} (fit : a.Fits x t) :
    Ends x t (coarsePlan a x t) 0 (CoarseStage.first x t) :=
  ⟨_,_,copySlot fit,by simp [countBars]⟩

theorem Ends.publish {a : CoarseStage.Trace} :
    Ends x t (coarsePlan a x t) 1 a.second :=
  ⟨_,_,publishSlot _,by simp [countBars]⟩

theorem Ends.subtotal {a u} (hc : crossing x t.2.1.val = some c) :
    Ends x t (reduced p x t c y a u) 2 (p.count+(frontSteps x t c-1)) :=
  ⟨_,_,subtotalBar,by simp [countBars,hc]⟩

theorem Ends.total {a u} (hc : crossing x t.2.1.val = some c) :
    Ends x t (reduced p x t c y a u) 3 (p.count+frontSteps x t c+(totalSteps t-1)) :=
  ⟨_,_,totalBar,by simp [countBars,hc]⟩

theorem Ends.lane {a u} (hc : crossing x t.2.1.val = some c) :
    Ends x t (scanned p x t c a u) 4 (p.count+56) :=
  ⟨_,_,laneBar,by simp [countBars,hc]⟩

theorem Ends.warp {a u} (hc : crossing x t.2.1.val = some c) :
    Ends x t (scanned p x t c a u) 5 (p.count+57+(warpSteps t-1)) := by
  refine ⟨_,_,warpBar,?_⟩
  rcases warps_cases t with ⟨_,h,g⟩|⟨_,h,g⟩ <;> simp [countBars,hc,h,g]

theorem Ends.flag {a u} (hc : crossing x t.2.1.val = some c) :
    Ends x t (compared p x t c a u) 6 (p.count+20) := by
  refine ⟨_,_,flagBar,?_⟩
  rcases warps_cases t with ⟨_,h,g⟩|⟨_,h,g⟩ <;> simp [countBars,hc,h,g]

theorem Ends.edge {a u} (hc : crossing x t.2.1.val = some c) :
    Ends x t (compared p x t c a u) 7 (p.count+21+(edgeSteps t-1)) := by
  refine ⟨_,_,edgeBar,?_⟩
  rcases warps_cases t with ⟨_,h,g⟩|⟨_,h,g⟩ <;> simp [countBars,hc,h,g]

theorem Ends.proposal {a} (hc : crossing x t.2.1.val = some c) :
    Ends x t (proposed p x t c a) 8 (p.count+(minSteps x t c-1)) := by
  refine ⟨_,_,proposalBar,?_⟩
  rcases warps_cases t with ⟨_,h,g⟩|⟨_,h,g⟩ <;> simp [countBars,hc,h,g]

theorem Ends.candidate {a u} (hc : crossing x t.2.1.val = some c) (miss : index x t.2.1.val = x.vocab) :
    Ends x t (fallbackPlan p x t c a u) 9 (p.count+(candidateSteps t-1)) := by
  refine ⟨_,_,candidateBar miss,?_⟩
  rcases warps_cases t with ⟨_,h,g⟩|⟨_,h,g⟩ <;> simp [countBars,hc,h,g,miss]

theorem Ends.maximum {a u} (hc : crossing x t.2.1.val = some c) (miss : index x t.2.1.val = x.vocab) :
    Ends x t (fallbackPlan p x t c a u) 10 (p.count+candidateSteps t+(totalSteps t-1)) := by
  refine ⟨_,_,maxBar miss,?_⟩
  rcases warps_cases t with ⟨_,h,g⟩|⟨_,h,g⟩ <;> simp [countBars,hc,h,g,miss]

variable {n : Nat} {calls : Nat → Batch} {H : History S programs n calls}

theorem Follow.window (Q : Follow H t) (hi : i < Q.lane.cut)
    (w : Window (calls (t.1.val/3)) t (Q.d.plan (calls (t.1.val/3)) t) ph i) :
    H.barIndex t i = ph ∧ ¬H.barAt t i := by
  obtain ⟨j,hj,m,pc,s,e⟩ := w.before
  have upper := (Q.bySlot hi.le hj.le s).trans_eq e
  have lower : ph ≤ H.barIndex t i := by
    rcases w.after with rfl|⟨l,hl,a,b,u,h⟩
    · exact Nat.zero_le _
    have := Q.afterSlot hi.le hl u
    omega
  have eq := le_antisymm upper lower
  exact ⟨eq,fun hb => hj.ne (Q.sameSlot hi hb s (eq.trans e.symm))⟩

end Lachesis.SpeculativeTree.Fine

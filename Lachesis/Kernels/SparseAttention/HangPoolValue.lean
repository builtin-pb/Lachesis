import Kernels.SparseAttention.HangPoolOrder
import Proofs.Kit.Allocator.History

/-! # The allocator has a unique predecessor at each read -/

namespace Lachesis.SparseAttention.History.Pool
open Front Exec Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {c n : Nat} {x y : H.E}

theorem first (p : H.Pool c 0 x) : H.X.rv x = .tmem [.init] := by
  have m := p.mode
  refine H.ok.read_initial m.1 m.2.2.2.2.2.1 ⟨.alloc c 1,by simp [Exec.In,m.2.2.2.1]⟩ rfl
    (fun {y l} hy hl hl' => ?_) fun {y l} _ hy hl hl' ne => ?_
  · obtain rfl : l = .alloc c 1 := by simpa [Exec.In,m.2.2.2.1] using hl'
    obtain ⟨l,v,hw⟩ := hy
    obtain rfl : Loc.alloc c 1 = l := by simpa [Exec.In,Exec.fp,hw] using hl
    obtain ⟨_,hz⟩ := H.initial (.alloc c 1)
    rw [Exec.wv,H.graph.init_unique hw hz,hz]
    rfl
  · obtain rfl : l = .alloc c 1 := by simpa [Exec.In,m.2.2.2.1] using hl'
    obtain ⟨n,q⟩ := pool hy hl
    rcases Nat.eq_zero_or_pos n with rfl|pos
    · exact (ne (q.unique p)).elim
    · exact p.forward q pos

theorem after {w : Val} (p : H.Pool c n x) (q : H.Pool c (n+1) y)
    (val : H.X.wv x = w) (obj : w.obj = true) : H.X.rv y = w := by
  have m := p.mode
  have m' := q.mode
  rw [← val]
  refine H.ok.read_last m'.1 m'.2.2.2.2.2.1 m.2.1 m.2.2.2.2.2.1
    (m.2.2.2.1.trans m'.2.2.2.1.symm)
    (.inl ⟨by rw [val]; exact obj,by rw [m'.2.2.2.1]; simp⟩)
    (p.ne q (by omega)) (p.forward q (by omega)) fun {z l} _ hz hl hl' ny nx => ?_
  obtain rfl : l = .alloc c 1 := by simpa [Exec.In,m'.2.2.2.1] using hl'
  obtain ⟨j,r⟩ := pool hz hl
  rcases lt_trichotomy j n with lt|rfl|gt
  · exact .inl (r.forward p lt)
  · exact (nx (r.unique p)).elim
  rcases (show n+1 ≤ j from gt).eq_or_lt with rfl|lt
  · exact (ny (r.unique q)).elim
  · exact .inr (q.forward r lt)

def held : Nat → Val
  | 0 => .tmem [⟨TmemState.init.sizes.set 0 16,16⟩]
  | 1 => .tmem [⟨TmemState.init.sizes.set 0 16,0⟩]
  | _ => .tmem [⟨(TmemState.init.sizes.set 0 16).set 0 0,0⟩]

theorem granted (p : H.Pool c 0 x) :
    (∀ op ∈ H.X.acc? x, op.2.defined) ∧ H.X.wv x = held 0 := by
  have value := p.first
  cases p with
  | @grant t i v q _ hw hl hc hr ev legal =>
    have read : v.own 2 = .tmem [.init] := by
      simpa [rv,acc?,ev,Op.mapR,Op.rv?] using value
    rw [read] at legal
    have fit := legal rfl
    simp only [Val.fits,List.all_cons,List.all_nil,Bool.and_true] at fit
    unfold TmemState.fits at fit
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fit
    have base : q.num 0 = 0 := by have : allocUnits = 16 := rfl; omega
    rw [read,base] at ev
    exact ⟨by simp [acc?,ev,Op.mapR]; rfl,by simp only [wv,acc?,ev]; rfl⟩

theorem released (p : H.Pool c 1 x) :
    (∀ op ∈ H.X.acc? x, op.2.defined) ∧ H.X.wv x = held 1 := by
  obtain ⟨_,q⟩ := p.prior
  have value := q.after p q.granted.2 rfl
  cases p with
  | @release t i v r _ hw hl hc hr shape ev =>
    have read : v.own 2 = held 0 := by
      simpa [rv,acc?,ev,Op.mapR,Op.rv?] using value
    rw [read] at ev
    exact ⟨by simp [acc?,ev,Op.mapR]; rfl,by simp only [wv,acc?,ev]; rfl⟩

theorem returned (p : H.Pool c 2 x) :
    (∀ op ∈ H.X.acc? x, op.2.defined) ∧ H.X.wv x = held 2 := by
  obtain ⟨_,q⟩ := p.prior
  have value := q.after p q.released.2 rfl
  cases p with
  | @free t i m v r _ hw hl hc hr shape last ev =>
    have read : v.own 2 = held 1 := by
      simpa [rv,acc?,ev,Op.mapR,Op.rv?] using value
    rw [read] at ev
    exact ⟨by simp [acc?,ev,Op.mapR]; rfl,by simp only [wv,acc?,ev]; rfl⟩

theorem value (p : H.Pool c n x) :
    (∀ op ∈ H.X.acc? x, op.2.defined) ∧ H.X.wv x = held n := by
  have bound : n = 0 ∨ n = 1 ∨ n = 2 := by cases p <;> simp
  rcases bound with rfl|rfl|rfl
  · exact p.granted
  · exact p.released
  · exact p.returned

end Lachesis.SparseAttention.History.Pool
#print axioms Lachesis.SparseAttention.History.Pool.value

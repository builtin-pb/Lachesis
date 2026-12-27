import Kernels.DeepSeekRouter.Producer.Groups

/-! # One trip through the expert loop

Each trip has four high/low pairs, interleaved with four private stores.
The shift past the fourth winner is deferred to the loop header. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}
    {T : LaneTrack (S := S) t} {i j m n pad : Nat} {rs : Acts}

private theorem cut0 (x y : Nat) :
    AluOp.apply (.and 1) [0,AluOp.apply (.setp .eq 64 true) [x,y]] = 0 := by
  rw [eq_signed (.inr rfl),a_eq]; unfold ind; split <;> rfl

private theorem cut4 (x y : Nat) :
    AluOp.apply (.and 1) [1,AluOp.apply (.setp .eq 64 true) [x,y]] =
    AluOp.apply (.setp .eq 64 false) [x,y] := by
  rw [eq_signed (.inr rfl),a_eq]; unfold ind; split <;> rfl

theorem pass0 (q : Quad) (p : W T g i j 354 15 (loopRegs t 0 0 pad q) rs) :
    W T g i (j+7) 361 15 (passRegs t 0 pad q) rs := by
  producer_alu p 3
  have p := p.pin (cut0 0 q.a)
  producer_alu p 4
  exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem pass4 (q : Quad) (w : Nat) (hp : pad < 2^64)
    (p : W T g i j 428 23 (endRegs t 0 pad w q) rs) :
    W T g i (j+12) 361 23 (passRegs t 4 pad (q.next w pad hp)) rs := by
  producer_alu p 4
  have p := p.branch rfl site_ok rfl
  producer_alu p 3
  have p := p.pin (cut4 w q.a)
  producer_alu p 4
  exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem pass (H : History g S a b) (ht : t.1.val = 0)
    (hn : n = 0 ∨ n = 4) (q : Quad) (hp : pad < 2^64)
    (p : W T g i j 361 m (passRegs t n pad q) rs) :
    ∃ u : Pass, W T g i (j+67) 428 (m+8) (endRegs t n pad u.d.winner (u.after3 q pad hp))
      (rs ++ u.events (S:=S) g t j n m q pad hp) := by
  have p := p.unpack rfl site_ok rfl
  producer_alu p 1
  obtain ⟨u,p⟩ := p.reduce rfl rfl rfl rfl site_ok site_ok site_ok site_ok
    (by decide) rfl rfl (Key.parts_split q.head_lt)
  producer_alu p 6
  have p := p.pin u.value_eq.symm
  have p := p.store rfl site_ok (by rcases hn with rfl|rfl <;> rfl) rfl
    (local_bytes H ht (p:=n+0) (by omega))
  rw [Nat.mod_eq_of_lt (show u.value < 2^(8*4) from Nat.lt_trans u.value_lt (by decide))] at p
  producer_alu p 1
  have p := p.pin (eq_signed (.inr rfl))
  producer_alu p 4
  let q₁ := q.next u.winner pad hp
  have p := p.unpack rfl site_ok rfl
  producer_alu p 1
  obtain ⟨v,p⟩ := p.reduce rfl rfl rfl rfl site_ok site_ok site_ok site_ok
    (by decide) rfl rfl (Key.parts_split q₁.head_lt)
  producer_alu p 6
  have p := p.pin v.value_eq.symm
  have p := p.store rfl site_ok (by rcases hn with rfl|rfl <;> rfl) rfl
    (local_bytes H ht (p:=n+1) (by omega))
  rw [Nat.mod_eq_of_lt (show v.value < 2^(8*4) from Nat.lt_trans v.value_lt (by decide))] at p
  producer_alu p 1
  have p := p.pin (eq_signed (.inr rfl))
  producer_alu p 4
  let q₂ := q₁.next v.winner pad hp
  have p := p.unpack rfl site_ok rfl
  producer_alu p 1
  obtain ⟨w,p⟩ := p.reduce rfl rfl rfl rfl site_ok site_ok site_ok site_ok
    (by decide) rfl rfl (Key.parts_split q₂.head_lt)
  producer_alu p 6
  have p := p.pin w.value_eq.symm
  have p := p.store rfl site_ok (by rcases hn with rfl|rfl <;> rfl) rfl
    (local_bytes H ht (p:=n+2) (by omega))
  rw [Nat.mod_eq_of_lt (show w.value < 2^(8*4) from Nat.lt_trans w.value_lt (by decide))] at p
  producer_alu p 1
  have p := p.pin (eq_signed (.inr rfl))
  producer_alu p 4
  let q₃ := q₂.next w.winner pad hp
  have p := p.unpack rfl site_ok rfl
  producer_alu p 1
  obtain ⟨x,p⟩ := p.reduce rfl rfl rfl rfl site_ok site_ok site_ok site_ok
    (by decide) rfl rfl (Key.parts_split q₃.head_lt)
  producer_alu p 6
  have p := p.pin x.value_eq.symm
  have p := p.store rfl site_ok (by rcases hn with rfl|rfl <;> rfl) rfl
    (local_bytes H ht (p:=n+3) (by omega))
  rw [Nat.mod_eq_of_lt (show x.value < 2^(8*4) from Nat.lt_trans x.value_lt (by decide))] at p
  refine ⟨⟨u,v,w,x⟩,?_⟩
  simp only [Pass.events,saved,← List.append_assoc]
  exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.Router.Producer

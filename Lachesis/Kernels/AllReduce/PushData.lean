import Kernels.AllReduce.NormPack
import Kernels.AllReduce.Ring.Pack

/-! # Register facts for the two stores in the push

R takes registers 150–181 after their last reload and 556–563 before
the sign check. Word offsets are in 32-bit units. -/

namespace Lachesis.AllReduce
open Lachesis.Float

/-- The same branch before the unicast and multicast stores. -/
theorem sent_of_branch {x p y : ℕ} (hx : x < 2^16)
    (hp : (AluOp.setp .ne 16 false).gives [x,32768] p)
    (branch : (p ≠ 0 ∧ y = x) ∨ (p = 0 ∧ ∃ t, AluOp.mov.gives [0] t ∧ Narrow t y)) :
    y = sent x := by
  have h : p = 0 ↔ x = 2^15 := by
    simp [AluOp.gives,AluOp.unspec,AluOp.lanes,AluOp.apply,Cmp.on,Cmp.test] at hp
    split at hp <;> omega
  rcases branch with ⟨hn,rfl⟩ | ⟨hz,t,ht,hy⟩
  · exact (ite_eq_right (mt h.mpr hn)).symm
  · have ht' : t = 0 := beq_iff_eq.mp (show (t == 0) = true from ht)
    subst t
    rw [sent,ite_eq_left (h.mp hz)]
    exact beq_iff_eq.mp (show (y == 0) = true from hy)

/-- One 32-bit input of rank q. PC 413 + 20q + 5j. -/
structure AddPair (R : ℕ → ℕ) (q j : ℕ) : Prop where
  x0 : R (356+24*q+6*j) = bits (R (150+4*q+j)) 0 16
  x1 : R (357+24*q+6*j) = bits (R (150+4*q+j)) 16 16
  wide0 : Widen (R (356+24*q+6*j)) (R (358+24*q+6*j))
  add0 : Plus (R (358+24*q+6*j)) (if q=0 then 0 else R (335+24*q+6*j)) (R (359+24*q+6*j))
  wide1 : Widen (R (357+24*q+6*j)) (R (360+24*q+6*j))
  add1 : Plus (R (360+24*q+6*j)) (if q=0 then 0 else R (337+24*q+6*j)) (R (361+24*q+6*j))

structure AddRank (R : ℕ → ℕ) (q : ℕ) : Prop where
  pair0 : AddPair R q 0
  pair1 : AddPair R q 1
  pair2 : AddPair R q 2
  pair3 : AddPair R q 3

structure PushData (R : ℕ → ℕ) : Prop where
  rank0 : AddRank R 0
  rank1 : AddRank R 1
  rank2 : AddRank R 2
  rank3 : AddRank R 3
  rank4 : AddRank R 4
  rank5 : AddRank R 5
  rank6 : AddRank R 6
  rank7 : AddRank R 7
  add0 : Plus (R 527) 0 (R 548)
  add1 : Plus (R 529) 0 (R 549)
  add2 : Plus (R 533) 0 (R 550)
  add3 : Plus (R 535) 0 (R 551)
  add4 : Plus (R 539) 0 (R 552)
  add5 : Plus (R 541) 0 (R 553)
  add6 : Plus (R 545) 0 (R 554)
  add7 : Plus (R 547) 0 (R 555)

/-- The raw rounded results of PC 581–588. -/
structure PushNarrow (R : ℕ → ℕ) : Prop where
  round0 : Narrow (R 548) (R 556)
  round1 : Narrow (R 549) (R 557)
  round2 : Narrow (R 550) (R 558)
  round3 : Narrow (R 551) (R 559)
  round4 : Narrow (R 552) (R 560)
  round5 : Narrow (R 553) (R 561)
  round6 : Narrow (R 554) (R 562)
  round7 : Narrow (R 555) (R 563)

/-- Four words, then their assembly into register 595 at PC 637–640. -/
structure PushPack (R : ℕ → ℕ) : Prop where
  p0 : (AluOp.pack 16).gives [sent (R 556),sent (R 557)] (R 591)
  p1 : (AluOp.pack 16).gives [sent (R 558),sent (R 559)] (R 592)
  p2 : (AluOp.pack 16).gives [sent (R 560),sent (R 561)] (R 593)
  p3 : (AluOp.pack 16).gives [sent (R 562),sent (R 563)] (R 594)
  pack : ∃ u v w, AluOp.mov.gives [R 591] u ∧ (AluOp.pack 32).gives [u,R 592] v ∧
    (AluOp.pack 64).gives [v,R 593] w ∧ (AluOp.pack 96).gives [w,R 594] (R 595)

variable {R : ℕ → ℕ}

theorem PushNarrow.get (h : PushNarrow R) (k : ℕ) (hk : k < 8) : Narrow (R (548+k)) (R (556+k)) := by
  interval_cases k
  · exact h.round0
  · exact h.round1
  · exact h.round2
  · exact h.round3
  · exact h.round4
  · exact h.round5
  · exact h.round6
  · exact h.round7

theorem PushNarrow.lt (h : PushNarrow R) (k : ℕ) (hk : k < 8) : R (556+k) < 2^16 :=
  (h.get k hk).lt

/-- Each word is full regardless of the bits used as the input to Narrow. -/
theorem PushPack.full (p : PushPack R) (h : PushNarrow R) (i : ℕ) (hi : i < 4) :
    bits (R 595) (32*i) 32 < 2^32 ∧ bits (R 595) (32*i) 32 ≠ 2^31 := by
  obtain ⟨u,v,w,h0,h1,h2,h3⟩ := p.pack
  have a := Word.pair p.p0 h.round0.lt h.round1.lt
  have b := Word.pair p.p1 h.round2.lt h.round3.lt
  have c := Word.pair p.p2 h.round4.lt h.round5.lt
  have d := Word.pair p.p3 h.round6.lt h.round7.lt
  exact Word.packed_full h0 h1 h2 h3 ⟨a.1,a.2.1⟩ ⟨b.1,b.2.1⟩ ⟨c.1,c.2.1⟩ ⟨d.1,d.2.1⟩ hi

theorem PushPack.get (p : PushPack R) (h : PushNarrow R) (k : ℕ) (hk : k < 8) :
    bits (bits (R 595) (32*(k/2)) 32) (16*(k%2)) 16 = sent (R (556+k)) := by
  obtain ⟨u,v,w,h0,h1,h2,h3⟩ := p.pack
  have a := Word.pair p.p0 h.round0.lt h.round1.lt
  have b := Word.pair p.p1 h.round2.lt h.round3.lt
  have c := Word.pair p.p2 h.round4.lt h.round5.lt
  have d := Word.pair p.p3 h.round6.lt h.round7.lt
  rw [Word.pack h0 h1 h2 h3 a.1 b.1 c.1 d.1 (show k/2 < 4 by omega)]
  interval_cases k
  · exact a.2.2.1
  · exact a.2.2.2
  · exact b.2.2.1
  · exact b.2.2.2
  · exact c.2.2.1
  · exact c.2.2.2
  · exact d.2.2.1
  · exact d.2.2.2

end Lachesis.AllReduce

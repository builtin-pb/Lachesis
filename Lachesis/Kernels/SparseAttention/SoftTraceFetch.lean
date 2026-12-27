import Kernels.SparseAttention.SoftTraceSite

/-! # From two Tensor Memory reads to the 32 paired scores -/

namespace Lachesis.SparseAttention.Tree.Trace
open Front Soft
variable {k : KLaunch} {t : Thread k} {m n r i j : Nat} {xs : List Tree.Item}

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option pp.maxSteps 250

private theorem fetch {next : (Nat → Nat) → (Nat → Nat) → Tree}
    (tr : Trace m (softFetch t i next) xs n .done) :
    ∃ pre ys f g, xs = pre ++ ys ∧ pre.length = 6 ∧ Fetched t m pre f g ∧ Available t i m pre ∧
      Trace (m+3) (next f g) ys n .done := by
  obtain ⟨x0,xs,rfl,beg,tr⟩ := tr.uncons
  obtain ⟨x1,xs,rfl,scores,tr⟩ := tr.uncons
  obtain ⟨x2,xs,rfl,masks,tr⟩ := tr.uncons
  obtain ⟨x3,xs,rfl,after,tr⟩ := tr.uncons
  unfold scoreBlocks at tr
  split at tr
  · next h =>
    obtain ⟨x4,xs,rfl,a,tr⟩ := tr.uncons
    obtain ⟨x5,xs,rfl,b,tr⟩ := tr.uncons
    refine ⟨[x0,x1,x2,x3,x4,x5],xs,tensorWord x4.told x4.pick,tensorWord x5.told x5.pick,
      rfl,rfl,?_,⟨⟨x1,rfl,scores,trivial⟩,⟨x2,rfl,masks,trivial⟩,⟨x3,rfl,after,trivial⟩⟩,tr⟩
    refine ⟨⟨x0,rfl,beg,trivial⟩,?_,?_⟩ <;> simp only [ite_eq_left h]
    · exact ⟨x4,rfl,a,rfl⟩
    · exact ⟨x5,rfl,b,rfl⟩
  · next h =>
    obtain ⟨x4,xs,rfl,a,tr⟩ := tr.uncons
    obtain ⟨x5,xs,rfl,b,tr⟩ := tr.uncons
    refine ⟨[x0,x1,x2,x3,x4,x5],xs,tensorWord x5.told x5.pick,tensorWord x4.told x4.pick,
      rfl,rfl,?_,⟨⟨x1,rfl,scores,trivial⟩,⟨x2,rfl,masks,trivial⟩,⟨x3,rfl,after,trivial⟩⟩,tr⟩
    refine ⟨⟨x0,rfl,beg,trivial⟩,?_,?_⟩ <;> simp only [ite_eq_right h]
    · exact ⟨x4,rfl,a,rfl⟩
    · exact ⟨x5,rfl,b,rfl⟩

theorem exchange {next : (Nat → Nat) → Tree}
    (tr : Trace m (exchangeScores t i next) xs n .done) :
    ∃ pre ys own sent recv score, ∃ word : Nat, xs = pre ++ ys ∧ pre.length = 29 ∧
      Fetched t m pre own sent ∧ Available t i m pre ∧
      Soft.Site pre 7 (m+4) (fence .tcBefore .done) ∧
      Soft.Site pre 8 (m+4) (arrive t.1 229544 i t.2 0 .done) ∧ MaskRead t i m pre word ∧
      Soft.Site pre 28 (m+5) (arrive t.1 (229600+8*(i%3)) (i/3) t.2 0 .done) ∧ Exchange t m pre sent recv ∧
      Paired (fun l => if word.testBit l then own l else negInf) recv score ∧
      Trace (m+5) (next score) ys n .done := by
  unfold exchangeScores at tr
  obtain ⟨a,xs,f,g,rfl,ha,front,ava,tr⟩ := fetch tr
  obtain ⟨x6,xs,rfl,ready,tr⟩ := tr.uncons
  obtain ⟨x7,xs,rfl,before,tr⟩ := tr.uncons
  obtain ⟨x8,xs,rfl,doneScores,tr⟩ := tr.uncons
  obtain ⟨x9,xs,rfl,mask,tr⟩ := tr.uncons
  obtain ⟨x10,xs,rfl,h10,tr⟩ := tr.uncons
  obtain ⟨x11,xs,rfl,h11,tr⟩ := tr.uncons
  obtain ⟨x12,xs,rfl,h12,tr⟩ := tr.uncons
  obtain ⟨x13,xs,rfl,h13,tr⟩ := tr.uncons
  obtain ⟨x14,xs,rfl,h14,tr⟩ := tr.uncons
  obtain ⟨x15,xs,rfl,h15,tr⟩ := tr.uncons
  obtain ⟨x16,xs,rfl,h16,tr⟩ := tr.uncons
  obtain ⟨x17,xs,rfl,h17,tr⟩ := tr.uncons
  obtain ⟨x18,xs,rfl,h18,tr⟩ := tr.uncons
  obtain ⟨x19,xs,rfl,h19,tr⟩ := tr.uncons
  obtain ⟨x20,xs,rfl,h20,tr⟩ := tr.uncons
  obtain ⟨x21,xs,rfl,h21,tr⟩ := tr.uncons
  obtain ⟨x22,xs,rfl,h22,tr⟩ := tr.uncons
  obtain ⟨x23,xs,rfl,h23,tr⟩ := tr.uncons
  obtain ⟨x24,xs,rfl,h24,tr⟩ := tr.uncons
  obtain ⟨x25,xs,rfl,h25,tr⟩ := tr.uncons
  obtain ⟨x26,xs,rfl,h26,tr⟩ := tr.uncons
  obtain ⟨x27,xs,rfl,h27,tr⟩ := tr.uncons
  obtain ⟨x28,xs,rfl,doneMask,tr⟩ := tr.uncons
  let b := [x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,
    x18,x19,x20,x21,x22,x23,x24,x25,x26,x27,x28]
  let recv := fun l => [
    values 8 x19.told x19.pick 0,values 8 x19.told x19.pick 1,
    values 8 x20.told x20.pick 0,values 8 x20.told x20.pick 1,
    values 8 x21.told x21.pick 0,values 8 x21.told x21.pick 1,
    values 8 x22.told x22.pick 0,values 8 x22.told x22.pick 1,
    values 8 x23.told x23.pick 0,values 8 x23.told x23.pick 1,
    values 8 x24.told x24.pick 0,values 8 x24.told x24.pick 1,
    values 8 x25.told x25.pick 0,values 8 x25.told x25.pick 1,
    values 8 x26.told x26.pick 0,values 8 x26.told x26.pick 1].getD l 0
  refine ⟨a++b,xs,f,g,recv,x27.pick.num,values 4 x9.told x9.pick 0,(List.append_assoc a b xs).symm,?_,
    ⟨front.beginTile.append _,front.lo.append _,front.hi.append _⟩,
    ⟨ava.scores.append _,ava.mask.append _,ava.after.append _⟩,?_,?_,?_,?_,?_,h27.effect.2,tr⟩
  · rw [List.length_append,ha]; rfl
  · exact ⟨x7,by rw [List.getElem?_append_right (by omega),ha]; rfl,before,trivial⟩
  · exact ⟨x8,by rw [List.getElem?_append_right (by omega),ha]; rfl,doneScores,trivial⟩
  · exact ⟨x9,by rw [List.getElem?_append_right (by omega),ha]; rfl,mask,rfl⟩
  · exact ⟨x28,by rw [List.getElem?_append_right (by omega),ha]; rfl,doneMask,trivial⟩
  constructor
  · exact ⟨x6,by rw [List.getElem?_append_right (by omega),ha]; rfl,ready,trivial⟩
  · intro l hl
    unfold Soft.Site
    rw [List.getElem?_append_right (by omega),ha]
    interval_cases l
    · exact ⟨x10,rfl,h10,trivial⟩
    · exact ⟨x11,rfl,h11,trivial⟩
    · exact ⟨x12,rfl,h12,trivial⟩
    · exact ⟨x13,rfl,h13,trivial⟩
    · exact ⟨x14,rfl,h14,trivial⟩
    · exact ⟨x15,rfl,h15,trivial⟩
    · exact ⟨x16,rfl,h16,trivial⟩
    · exact ⟨x17,rfl,h17,trivial⟩
  · exact ⟨x18,by rw [List.getElem?_append_right (by omega),ha]; rfl,h18,trivial⟩
  · intro l hl
    unfold Soft.Site
    rw [List.getElem?_append_right (by omega),ha]
    interval_cases l
    · exact ⟨x19,rfl,h19,rfl,rfl⟩
    · exact ⟨x20,rfl,h20,rfl,rfl⟩
    · exact ⟨x21,rfl,h21,rfl,rfl⟩
    · exact ⟨x22,rfl,h22,rfl,rfl⟩
    · exact ⟨x23,rfl,h23,rfl,rfl⟩
    · exact ⟨x24,rfl,h24,rfl,rfl⟩
    · exact ⟨x25,rfl,h25,rfl,rfl⟩
    · exact ⟨x26,rfl,h26,rfl,rfl⟩

end Lachesis.SparseAttention.Tree.Trace

import Kernels.SparseAttention.SoftTraceSite
import Kernels.SparseAttention.SoftFinish

/-! # End-of-row witnesses from the two warp halves

Both sides read the peer sum and issue the reciprocal approximation.
Only one side writes the statistics. The final vote determines whether
the output uses the computed reciprocal or one. -/

namespace Lachesis.SparseAttention
open Front
variable {k : KLaunch} {t : Thread k}

namespace Soft

structure Ending where
  peerSum : Nat
  den : Nat
  live : Bool
  recip : Nat
  mx : Nat
  lse : Nat

structure Ending.Sites (a : Ending) (t : Thread k) (r m : Nat) (xs : List Tree.Item) (x : Lane) : Prop where
  sum : Site xs 1 m (Tree.store 4 [smBytesAt t.1 (230176+4*t.2.val) 4] [x.sum] .done)
  barrier : Site xs 2 m (Tree.bar t 1129 .all .done)
  peer : Site xs 3 (m+1)
    (.ask (Tree.read [smBytesAt t.1 (230176+other t) 4] (fun _ _ => True)) fun _ _ => .done)
    (fun v => a.peerSum = values 4 v.told v.pick 0)
  stats : t.2.val < 64 →
    Site xs 9 (m+1) (Tree.store 4 (wordsAt k (Arr.mx.addr k + 4*(64*r+t.2.val)) 4 1) [a.mx] .done) ∧
    Site xs 11 (m+1) (Tree.store 4 (wordsAt k (Arr.lse.addr k + 4*(64*r+t.2.val)) 4 1) [a.lse] .done)
  vote : Site xs (8 + if t.2.val < 64 then 6 else 0) (m+1)
    (Tree.vote t 1201 (cmp ⟨true,false,true,true⟩ a.den 0) fun _ => .done)
    (fun v => a.live = (voteOf .any v.told.ins != 0))

structure Ending.Facts (a : Ending) (t : Thread k) (x : Lane) : Prop where
  sum : G .add [x.sum,a.peerSum] a.den
  recip : ∃ y v f, G .sub [negInf,x.shift] y ∧ Float.Holds .ex2 false [y] v ∧
    G .add [a.den,v] f ∧ Float.Holds (.div false) false [one,f] a.recip
  stats : t.2.val < 64 → G .mul [x.top,ln2] a.mx ∧
    ∃ l z, LogWord a.den l ∧ G .fma [x.shift,ln2,l] z ∧
      a.lse = if z = negInf then posInf else z

theorem Ending.Facts.finish {r b h : Nat} {a : Ending} {x : Lane} {w : Row}
    (facts : a.Facts t x) (half : wp t/2 = b)
    (self : w.lane (tiles k r - 1) b h = x)
    (peer : (w.lane (tiles k r - 1) (1-b) h).sum = a.peerSum)
    (den : w.denominator b h = a.den) (live : w.live b = a.live)
    (recip : w.reciprocal b h = Output.factor a.live a.recip) (lse : b = 0 → w.lse h = a.lse)
    (out : ∀ e < 512, e/128%2 = b → ∃ y,
      G .mul [if a.live then w.acc (tiles k r - 1) h e else 0,Output.factor a.live a.recip] y ∧
      Half y (w.out h e)) :
    Finish k r w b h := by
  dsimp only [Finish]
  rw [self,peer,den,live,recip]
  refine ⟨facts.sum,?_,out,?_⟩
  · unfold Output.factor
    split
    · exact facts.recip
    · rfl
  · intro hb
    rw [lse hb]
    exact (facts.stats (by unfold wp at half; omega)).2

end Soft

namespace Tree.Trace
open Soft
variable {m n r p : Nat} {xs : List Tree.Item} {x : Lane}
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.maxSteps 220

private theorem stats (t : Thread k) (r top u shift : Nat) (q : Tree)
    (tr : Trace m (if t.2.val < 64 then softLog u shift fun z => softStats t r top z q else q) xs n .done) :
    ∃ pre ys mx lse, xs = pre ++ ys ∧ pre.length = (if t.2.val < 64 then 6 else 0) ∧
      (t.2.val < 64 →
        Soft.Site pre 3 m (store 4 (wordsAt k (Arr.mx.addr k + 4*(64*r+t.2.val)) 4 1) [mx] .done) ∧
        Soft.Site pre 5 m (store 4 (wordsAt k (Arr.lse.addr k + 4*(64*r+t.2.val)) 4 1) [lse] .done) ∧
        G .mul [top,ln2] mx ∧ ∃ l z, LogWord u l ∧ G .fma [shift,ln2,l] z ∧
          lse = if z = negInf then posInf else z) ∧ Trace m q ys n .done := by
  by_cases h : t.2.val < 64
  · rw [ite_eq_left h] at tr ⊢
    obtain ⟨a,xs,rfl,ha,tr⟩ := tr.uncons
    obtain ⟨b,xs,rfl,hb,tr⟩ := tr.uncons
    obtain ⟨c,xs,rfl,-,tr⟩ := tr.uncons
    obtain ⟨d,xs,rfl,hd,tr⟩ := tr.uncons
    obtain ⟨e,xs,rfl,-,tr⟩ := tr.uncons
    obtain ⟨f,xs,rfl,hf,tr⟩ := tr.uncons
    obtain ⟨l,log,fma⟩ := ha.effect.2
    refine ⟨[a,b,c,d,e,f],xs,b.pick.num 0,
      if a.pick.num 0 = negInf then posInf else a.pick.num 0,rfl,rfl,?_,tr⟩
    exact fun _ => ⟨⟨d,rfl,hd,trivial⟩,⟨f,rfl,hf,trivial⟩,hb.effect.2,l,a.pick.num 0,log,fma,rfl⟩
  · rw [ite_eq_right h] at tr ⊢
    exact ⟨[],xs,0,0,rfl,rfl,fun ht => False.elim (h ht),tr⟩

theorem softFinish {next : Bool → Nat → Tree}
    (tr : Trace m (Tree.softFinish t r p x.top x.total x.center next) xs n .done)
    (width : x.top < 2^32) :
    ∃ pre ys, ∃ a : Ending, xs = pre ++ ys ∧ pre.length = (9 + if t.2.val < 64 then 6 else 0) ∧
      a.Sites t r m pre x ∧ a.Facts t x ∧ Trace (m+2) (next a.live a.recip) ys n .done := by
  simp only [Tree.softFinish,Nat.mod_eq_of_lt width] at tr
  obtain ⟨x0,xs,rfl,-,tr⟩ := tr.uncons
  obtain ⟨x1,xs,rfl,saved,tr⟩ := tr.uncons
  obtain ⟨x2,xs,rfl,barrier,tr⟩ := tr.uncons
  obtain ⟨x3,xs,rfl,loaded,tr⟩ := tr.uncons
  obtain ⟨x4,xs,rfl,add,tr⟩ := tr.uncons
  obtain ⟨x5,xs,rfl,-,tr⟩ := tr.uncons
  let u := x4.pick.num 0
  obtain ⟨mid,xs,mx,lse,rfl,len,written,tr⟩ :=
    stats t r x.top u x.shift (softReciprocal t x.shift u next) (m := m+1) tr
  obtain ⟨x6,xs,rfl,-,tr⟩ := tr.uncons
  obtain ⟨x7,xs,rfl,div,tr⟩ := tr.uncons
  obtain ⟨x8,ys,rfl,vote,tr⟩ := tr.uncons
  let front := [x0,x1,x2,x3,x4,x5]
  let last := [x6,x7,x8]
  let fin : Ending := ⟨values 4 x3.told x3.pick 0,u,voteOf .any x8.told.ins != 0,x7.pick.num 0,mx,lse⟩
  refine ⟨front++mid++last,ys,fin,?_,?_,?_,⟨add.effect.2,div.effect.2,fun h => (written h).2.2⟩,tr⟩
  · simp only [front,last,List.append_assoc,List.cons_append,List.nil_append]
  · simp only [front,last,List.length_append,List.length_cons,List.length_nil,len]; omega
  · refine ⟨⟨x1,rfl,saved,trivial⟩,⟨x2,rfl,barrier,trivial⟩,⟨x3,rfl,loaded,rfl⟩,?_,?_⟩
    · intro h
      exact ⟨((written h).1.after front (j := 9) rfl).append last,
        ((written h).2.1.after front (j := 11) rfl).append last⟩
    · refine ⟨x8,?_,vote,rfl⟩
      have pos : (8 + if t.2.val < 64 then 6 else 0) = (front ++ mid).length + 2 := by
        simp only [front,List.length_append,List.length_cons,List.length_nil,len]; omega
      rw [pos,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      rfl

end Tree.Trace
end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Tree.Trace.softFinish

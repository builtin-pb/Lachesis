import Kernels.GatedDelta.NumRows
import Kernels.GatedDelta.NumTraceState

/-! # Warp 11's lanes sum a chunk's logarithms

Each lane's path through the preparation of a chunk gives its two running sums. What a shuffle told a lane is what the
lane that it names offered at the same count of meetings, so the 64 sums are the claim's scan. -/

namespace Lachesis.GatedDelta
open Front Flow Protocol Exec
open Lachesis.Float (f32)
variable {k : KLaunch} {d : KDecoded} {H : History k d} {σ : Scene H} {t : Thread k} {m n c c' : Nat}

theorem Thru.asks {a : Action} {A : Told → Pick → Tree → Tree} (h : a.meets = c) (sub : ∀ u p, Thru (A u p) c') : Thru (fun q => .ask a fun u p => A u p q) (c+c') := ⟨fun p => by
  cases p with
  | cons e eff good rest =>
    obtain ⟨ys₁,ys₂,rfl,p⟩ := (sub _ _).on rest
    rw [h,Nat.add_assoc] at p
    exact ⟨_::ys₁,ys₂,rfl,p⟩⟩

theorem Tree.Trace.head {a : Action} {f : Told → Pick → Tree} {xs : List Tree.Item} (p : Tree.Trace m (.ask a f) xs n .done) :
    ∃ x ys, xs = x :: ys ∧ x.m = m ∧ x.act = a ∧ a.effect m x.told x.pick x.recd ∧ x.Good ∧ Tree.Trace (m+a.meets) (f x.told x.pick) ys n .done := by
  cases p with
  | cons h eff good rest => exact ⟨_,_,rfl,rfl,h,eff,good,rest⟩

namespace Output

/-- The thread met its warp at the count `m` with the number `arg`, and was told `u`. -/
def Said (H : History k d) (t : Thread k) (m pc arg : Nat) (u : Told) : Prop := ∃ a, ownAt H.runs t a 0 0 = some (.meet (.meet t.1 (wp t) full m) ⟨pc,arg⟩ u.ins)

theorem Said.hears {t' : Thread k} {pc pc' arg arg' : Nat} {u u' : Told} (h : Said H t m pc arg u) (h' : Said H t' m pc' arg' u') (hc : t'.1 = t.1) (hw : wp t' = wp t) {q : Fin 32} (hq : q.val = ln t') :
    u.ins q = some ⟨pc',arg'⟩ := by
  obtain ⟨a,h⟩ := h
  obtain ⟨a',h'⟩ := h'
  obtain rfl : (⟨ln t',Nat.mod_lt _ (by decide)⟩ : Fin 32) = q := Fin.ext hq.symm
  exact (H.issued.2.1 _ _ _ _ _ _ _ h _ _).mpr ⟨t',a',0,0,u'.ins,by rw [← hc,← hw]; exact h',rfl⟩

/-- The rest of the thread's path. -/
def Of (σ : Scene H) (t : Thread k) (xs : List Tree.Item) : Prop := ∃ ys, (σ.tags t).filterMap id = ys ++ xs

theorem Of.tail {x : Tree.Item} {xs : List Tree.Item} : Of σ t (x::xs) → Of σ t xs := fun ⟨ys,h⟩ => ⟨ys++[x],by rw [h]; simp⟩

theorem Of.items {xs : List Tree.Item} (h : Of σ t xs) : ∃ at_ : Nat → Nat, Monotone at_ ∧ ∀ {q : Nat} {x : Tree.Item}, xs[q]? = some x → (σ.tags t)[at_ q]? = some (some x) := by
  obtain ⟨ys,h⟩ := h
  obtain ⟨f,mf,hf,-⟩ := _root_.Lachesis.GatedDelta.places (σ.tags t)
  exact ⟨fun q => f (ys.length+q),fun a b h => mf (by omega),fun hq => hf (by rw [h,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact hq)⟩

theorem exchange_said {xs : List Tree.Item} (of_ : Of σ t xs) {pc arg : Nat} {j : Fin 32} {f : Told → Pick → Tree} (p : Tree.Trace m (.ask (Tree.exchange t pc arg j) f) xs n .done) :
    ∃ u v ys, Of σ t ys ∧ Said H t m pc arg u ∧ Tree.Trace (m+1) (f u v) ys n .done := by
  obtain ⟨x,ys,rfl,hm,act,eff,good,p⟩ := p.head
  obtain ⟨at_,-,ha⟩ := of_.items
  have ha := ha (q := 0) rfl
  refine ⟨x.told,x.pick,ys,of_.tail,⟨at_ 0,?_⟩,p⟩
  rw [ownAt,σ.item ha]
  exact (congrArg (fun r : Rec => (r.own[0]?).bind (·[0]?)) eff).trans (Tree.meetRecord_offer ..)

theorem calc_does {xs : List Tree.Item} (of_ : Of σ t xs) {op : AluOp} {as : List Nat} {f : Nat → Tree} (p : Tree.Trace m (Tree.calc op as f) xs n .done) :
    ∃ v ys, Of σ t ys ∧ op.gives as v = true ∧ Tree.Trace m (f v) ys n .done := by
  obtain ⟨x,ys,rfl,-,-,eff,-,p⟩ := Tree.Trace.head p
  exact ⟨_,ys,of_.tail,eff.2,p⟩

theorem approx_does {xs : List Tree.Item} (of_ : Of σ t xs) {g : Float.Fn} {as : List Nat} {f : Nat → Tree} (p : Tree.Trace m (Tree.approx g as f) xs n .done) :
    ∃ v ys, Of σ t ys ∧ Float.Holds g true as v ∧ Tree.Trace m (f v) ys n .done := by
  obtain ⟨x,ys,rfl,-,-,eff,-,p⟩ := Tree.Trace.head p
  exact ⟨_,ys,of_.tail,eff.2,p⟩

/-- What the lane adds in the round `p` to its number `x`, having it from `u`. -/
def Adds (t : Thread k) (p x : Nat) (u : Told) (y : Nat) : Prop := ∃ z, Calc f32 .add [((u.ins (upLane t (2^p))).map Offer.arg).getD 0,x] z ∧ y = if 2^p ≤ ln t then z else x

theorem hop_does {xs : List Tree.Item} (of_ : Of σ t xs) {pc p x : Nat} {f : Nat → Tree} (hx : x < 2^32) (tr : Tree.Trace m (hop t pc p x f) xs n .done) :
    ∃ u y ys, Of σ t ys ∧ Said H t m pc x u ∧ Adds t p x u y ∧ y < 2^32 ∧ Tree.Trace (m+1) (f y) ys n .done := by
  unfold hop at tr
  obtain ⟨u,v,ys,of_,said,tr⟩ := exchange_said of_ tr
  obtain ⟨z,ys,of_,add,tr⟩ := calc_does of_ tr
  rw [Nat.mod_eq_of_lt hx] at said
  have lt : (if 2^p ≤ ln t then z else x) < 2^32 := by split; exacts [Calc.lt (.inl rfl) add,hx]
  rw [Nat.mod_eq_of_lt lt] at tr
  exact ⟨u,_,ys,of_,said,⟨z,add,rfl⟩,lt,tr⟩

/-- The running sums `X` and `Y` of a lane's two gates `g` and `g'`, and the second half's `y` with the first half's total. -/
structure Summed (H : History k d) (t : Thread k) (m pc g g' : Nat) (X Y : Nat → Nat) (y : Nat) : Prop where
  first : ∃ u, Calc f32 .add [g,0x2edbe6ff] u ∧ Float.Holds .lg2 true [u] (X 0)
  second : ∃ u, Calc f32 .add [g',0x2edbe6ff] u ∧ Float.Holds .lg2 true [u] (Y 0)
  one : ∀ p < 5, ∃ u, Said H t (m+2*p) (pc+10*p) (X p) u ∧ Adds t p (X p) u (X (p+1))
  two : ∀ p < 5, ∃ u, Said H t (m+2*p+1) (pc+10*p+5) (Y p) u ∧ Adds t p (Y p) u (Y (p+1))
  last : ∃ u, Said H t (m+10) (pc+50) (X 5) u ∧ Calc f32 .add [((u.ins 31).map Offer.arg).getD 0,Y 5] y

theorem sums_does {xs : List Tree.Item} (of_ : Of σ t xs) {pc g g' : Nat} {f : Nat → Nat → Tree} (tr : Tree.Trace m (sums t pc g g' f) xs n .done) :
    ∃ X Y y ys, Of σ t ys ∧ Summed H t m pc g g' X Y y ∧ X 5 < 2^32 ∧ y < 2^32 ∧ Tree.Trace (m+11) (f (X 5) y) ys n .done := by
  unfold sums log at tr
  obtain ⟨v,_,of_,a1,tr⟩ := calc_does of_ tr
  obtain ⟨x0,_,of_,b1,tr⟩ := approx_does of_ tr
  obtain ⟨v',_,of_,a2,tr⟩ := calc_does of_ tr
  obtain ⟨y0,_,of_,b2,tr⟩ := approx_does of_ tr
  have hx0 := b1.1
  have hy0 := b2.1
  rw [Nat.mod_eq_of_lt hy0] at tr
  simp only [scan,show List.range 5 = [0,1,2,3,4] from rfl,List.foldr] at tr
  obtain ⟨u0,x1,_,of_,s0,c0,hx1,tr⟩ := hop_does of_ hx0 tr
  obtain ⟨w0,y1,_,of_,r0,e0,hy1,tr⟩ := hop_does of_ hy0 tr
  obtain ⟨u1,x2,_,of_,s1,c1,hx2,tr⟩ := hop_does of_ hx1 tr
  obtain ⟨w1,y2,_,of_,r1,e1,hy2,tr⟩ := hop_does of_ hy1 tr
  obtain ⟨u2,x3,_,of_,s2,c2,hx3,tr⟩ := hop_does of_ hx2 tr
  obtain ⟨w2,y3,_,of_,r2,e2,hy3,tr⟩ := hop_does of_ hy2 tr
  obtain ⟨u3,x4,_,of_,s3,c3,hx4,tr⟩ := hop_does of_ hx3 tr
  obtain ⟨w3,y4,_,of_,r3,e3,hy4,tr⟩ := hop_does of_ hy3 tr
  obtain ⟨u4,x5,_,of_,s4,c4,hx5,tr⟩ := hop_does of_ hx4 tr
  obtain ⟨w4,y5,_,of_,r4,e4,hy5,tr⟩ := hop_does of_ hy4 tr
  obtain ⟨u,_,_,of_,s,tr⟩ := exchange_said of_ tr
  obtain ⟨y,_,of_,e,tr⟩ := calc_does of_ tr
  rw [Nat.mod_eq_of_lt hx5] at s
  refine ⟨([x0,x1,x2,x3,x4,x5].getD · 0),([y0,y1,y2,y3,y4,y5].getD · 0),y,_,of_,⟨⟨v,a1,b1⟩,⟨v',a2,b2⟩,fun p hp => ?_,fun p hp => ?_,⟨u,s,e⟩⟩,hx5,Calc.lt (.inl rfl) e,tr⟩
  · interval_cases p
    exacts [⟨u0,s0,c0⟩,⟨u1,s1,c1⟩,⟨u2,s2,c2⟩,⟨u3,s3,c3⟩,⟨u4,s4,c4⟩]
  · interval_cases p
    exacts [⟨w0,r0,e0⟩,⟨w1,r1,e1⟩,⟨w2,r2,e2⟩,⟨w3,r3,e3⟩,⟨w4,r4,e4⟩]

/-- **The 32 lanes' sums are the claim's scan.** -/
theorem scanned {T : Nat → Thread k} (one : ∀ l < 32, ln (T l) = l ∧ (T l).1 = (T 0).1 ∧ wp (T l) = wp (T 0)) {pc : Nat} {g : Nat → Nat} {X Y : Nat → Nat → Nat} {y G : Nat → Nat}
    (S : ∀ l < 32, Summed H (T l) m pc (g l) (g (l+32)) (X l) (Y l) (y l)) (hG : ∀ j < 64, Float.Holds .ex2 true [if j < 32 then X j 5 else y (j-32)] (G j)) :
    Scan g (fun j => if j < 32 then X j 5 else y (j-32)) G := by
  have hears {l l' m pc arg pc' arg' : Nat} {u u' : Told} (hl : l < 32) (hl' : l' < 32) (h : Said H (T l) m pc arg u) (h' : Said H (T l') m pc' arg' u') {q : Fin 32} (hq : q.val = l') : ((u.ins q).map Offer.arg).getD 0 = arg' := by
    rw [h.hears h' ((one l' hl').2.1.trans (one l hl).2.1.symm) ((one l' hl').2.2.trans (one l hl).2.2.symm) (hq.trans (one l' hl').1.symm)]; rfl
  have up {l p : Nat} (hl : l < 32) (h : 2^p ≤ l) : (upLane (T l) (2^p)).val = l - 2^p := by unfold upLane; simp only [(one l hl).1,h,↓reduceIte]
  refine ⟨fun p j => if j < 32 then X j p else Y (j-32) p,fun j hj => ?_,fun p hp j hj => ?_,fun j hj => ⟨?_,hG j hj⟩⟩
  · dsimp only
    split
    · next h => exact (S j h).first
    · next h => have := (S (j-32) (by omega)).second; rwa [show j-32+32 = j by omega] at this
  · have pos := Nat.two_pow_pos p
    dsimp only
    by_cases h : j < 32
    · obtain ⟨u,s,z,a,e⟩ := (S j h).one p hp
      rw [(one j h).1] at e
      rw [Nat.mod_eq_of_lt h]
      simp only [h,↓reduceIte,show j-2^p < 32 by omega]
      split
      · next b =>
        obtain ⟨u',s',-⟩ := (S (j-2^p) (by omega)).one p hp
        rw [hears h (by omega) s s' (up h b)] at a
        rw [e,ite_eq_left b]; exact a
      · next b => rw [e,ite_eq_right b]
    · have hl : j-32 < 32 := by omega
      obtain ⟨u,s,z,a,e⟩ := (S (j-32) hl).two p hp
      rw [(one _ hl).1] at e
      rw [show j%32 = j-32 by omega]
      simp only [h,↓reduceIte]
      split
      · next b =>
        obtain ⟨u',s',-⟩ := (S (j-32-2^p) (by omega)).two p hp
        rw [hears hl (by omega) s s' (up hl b)] at a
        rw [ite_eq_right (show ¬j-2^p < 32 by omega),show j-2^p-32 = j-32-2^p by omega,e,ite_eq_left b]; exact a
      · next b => rw [e,ite_eq_right b]
  · dsimp only
    split
    · rfl
    · have hl : j-32 < 32 := by omega
      obtain ⟨u,s,a⟩ := (S (j-32) hl).last
      obtain ⟨u',s',-⟩ := (S 31 (by decide)).last
      rw [hears hl (by decide) s s' rfl] at a
      simpa using a

end Output
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Output.sums_does
#print axioms Lachesis.GatedDelta.Output.scanned

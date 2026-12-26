import Kernels.TopkMask.LaneVector

/-! # Entry to the masked vectors

K788–815. The inverse transform is applied once to the low word
returned by the pivot load. A thread with an odd number of visits
issues exactly one vector before entering the pair loop. -/

namespace Lachesis.TopkMask.Lane.Output
open Front Flow VectorPass
variable {S : Launches} {t : S.Thread} {state i phase r n m p v j : Nat}
    {bad : Record → Prop} {tail : Route}
local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

private theorem single (H : History S) (hr : r < rows S.launches[t.1].ℓ)
    (odd : count t % 2 = 1)
    (cont : Walk n 671 m (frame t state i phase r p 1) (masked t r p tail 1)) :
    Walk (n+16) 655 m (frame t state i phase r p 0) (masked t r p tail 0) := by
  let l := S.launches[t.1].ℓ
  let a := r * vocab l
  let c := t.2.1.val % 3 * chunk l
  let u := t.2.2.val
  let x := 4*u+c
  let o := atByte t r 0
  have txt := H.ofText t
  have hj : 0 < count t := by omega
  have h₁ : 4*(a+c+4*u) < 2^32 := byte_bound H hr hj
  have hin := (elems (a := 0) H hr hj (by decide)).1
  have hout := (elems (a := 1) H hr hj (by decide)).1
  have live := live_work t state i phase r
  have low := low_work t state i phase r
  refine Go.alu (pc := 655) (ns := [x,a]) (w := x+a) txt rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu (pc := 656) (ns := [x,2]) (w := 4*x) txt rfl rfl rfl rfl rfl
    (by rw [a_shl (P := 4) rfl]; omega) ?_
  refine Go.alu (pc := 657) (ns := [l.arg 0 + 4*a,4*x]) (w := l.arg 0+o) txt
    rfl rfl rfl rfl rfl ?_ ?_
  · have eq : l.arg 0 + 4*a + 4*x = l.arg 0+o := by
      change _ = l.arg 0 + 4*(a+c+4*u)
      omega
    rw [a_add,eq]
    exact Nat.mod_eq_of_lt ((Nat.le_add_right _ _).trans_lt hin)
  refine VectorPass.load (pc := 658) (site := tag 658 794 805 (count t))
    (writes := maskStores t r p) H hr hj rfl (tag_single odd) rfl
    (at_addr (u := 477) rfl ((Nat.le_add_right _ _).trans_lt hin)) ?_
  intro y k
  refine Four.go (pc := 659) (d := 478) (p := p) (x := fun e => (y.own e).loaded 4 (k.num e))
    txt (.inl ⟨rfl,rfl⟩) rfl ?_ ?_
  · intro e he; interval_cases e <;> rfl
  refine Go.alu (pc := 667) (ns := [x+a,2]) (w := o) txt rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_shl (P := 4) rfl]
    change (x+a)*4%2^64 = 4*(a+c+4*u)
    omega
  refine Go.alu (pc := 668) (ns := [l.arg 1,o]) (w := l.arg 1+o) txt rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt ((Nat.le_add_right _ _).trans_lt hout))) ?_
  simp only [maskStores,List.foldr_cons,List.foldr_nil,tag_single odd]
  refine VectorPass.store (pc := 669) H hr hj rfl rfl rfl
    (at_addr (u := 491) rfl ((Nat.le_add_right _ _).trans_lt hout)) rfl ?_
  refine Go.alu (pc := 670) (ns := [4*u+4096]) (w := cursor 4 u 1)
    txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ cont
  exact ⟨rfl,rfl,Count.restore 20 rfl low live⟩

theorem first (H : History S) (hr : r < rows S.launches[t.1].ℓ)
    (cont : Walk n 671 m (frame t state i phase r (Radix.unkey (v%2^32)) (count t%2))
      (masked t r (Radix.unkey (v%2^32)) tail (count t%2))) :
    Walk (n+24) 647 m ((468,0)::(419,v)::work t state i phase r)
      (masked t r (Radix.unkey (v%2^32)) tail 0) := by
  let u := t.2.2.val
  let L := span S.launches[t.1].ℓ (t.2.1.val % 3)
  let cmp := AluOp.apply (.setp .gt 32 true) [v,2^32-1]
  let bits := AluOp.apply .selp [2^32-1,2^31,cmp]
  let p := Radix.unkey (v%2^32)
  have txt := H.ofText t
  have live := live_work t state i phase r
  have low := low_work t state i phase r
  refine Go.alu (pc := 647) (ns := [v,2^32-1]) (w := cmp) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 648) (ns := [2^32-1,2^31,cmp]) (w := bits) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 649) (ns := [bits,v]) (w := p) txt rfl rfl rfl rfl rfl (inverse v) ?_
  refine Go.alu (pc := 650) (ns := [p]) (w := p) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 651) (w := 0) txt rfl rfl rfl rfl ?_
  refine Go.alu (pc := 652) (ns := [(L-1-4*u) &&& 4096,0]) (w := test t)
    txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 653) (ns := [4*u]) (w := 4*u) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.bra (pc := 654) (w := test t) txt rfl rfl rfl ?_ ?_
  · intro ne
    have he : count t % 2 ≠ 1 := fun eq => ne ((VectorPass.odd t).mpr eq)
    rw [show count t % 2 = 0 by omega] at cont
    refine Go.mono (Go.sel ?_ cont) (by omega)
    exact ⟨rfl,rfl,Count.restore 8 rfl low live⟩
  · intro hz
    have odd := (VectorPass.odd t).mp hz
    rw [odd] at cont
    refine Go.sel ?_ (single H hr odd cont)
    exact ⟨rfl,rfl,Count.restore 8 rfl low live⟩

theorem toPairs (H : History S)
    (cont : Walk n 789 m (frame t state i phase r p j) tail) :
    Walk (n+3) 671 m (frame t state i phase r p j) tail := by
  have txt := H.ofText t
  obtain ⟨_,h⟩ := H.call t.1
  obtain ⟨lo,hi,_⟩ := h.span_bounds (Nat.mod_lt t.2.1.val (by decide : 0 < 3))
  have hu := H.tid t
  let x := span S.launches[t.1].ℓ (t.2.1.val % 3) - 1 - 4*t.2.2.val
  refine Go.alu (pc := 671) (ns := [x,4096]) (w := 0) txt
    rfl rfl rfl rfl rfl (by rw [a_ltu,ind_eq]; omega) ?_
  refine Go.past (pc := 672) (w := 0) txt rfl rfl rfl rfl ?_
  refine Go.jump (pc := 673) txt rfl rfl (Go.sel ?_ cont)
  exact ⟨rfl,rfl,Count.restore 3 rfl (low_work ..) (live_work ..)⟩

end Lachesis.TopkMask.Lane.Output
#print axioms Lachesis.TopkMask.Lane.Output.first

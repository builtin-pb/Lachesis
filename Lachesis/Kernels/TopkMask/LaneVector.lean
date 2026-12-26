import Kernels.TopkMask.LaneFour
import Kernels.TopkMask.LanePivot
import Kernels.TopkMask.RangeTransfer

/-! # The mask pass's paired vector loop, K957–986

One action per input vector, one matching output action. The comparison
is the same on every element and the result uses the original bits when
kept. The second vector of a pair is 16,384 bytes beyond the first.
-/

namespace Lachesis.TopkMask.Lane
open Front Flow VectorPass
variable {S : Launches}

def maskStores (t : S.Thread) (r p j : Nat) (y : Told) (k : Pick) : List (Nat × Record) :=
  [(tag 669 804 814 (count t) j,
    Action.writes .weak (words t r j 1) ((loaded y k).map (fun x => mask x p)))]

def masked (t : S.Thread) (r p : Nat) (tail : Route) (j : Nat) : Route :=
  suffix t r (tag 658 794 805 (count t)) (maskStores t r p) tail j

namespace Output
variable {t : S.Thread} {state i phase r n m p j : Nat} {bad : Record → Prop} {tail : Route}
local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

def frame (t : S.Thread) (state i phase r p j : Nat) : Regs :=
  (474,cursor 4 t.2.2.val j)::(472,p)::work t state i phase r

/-- PC789–818. For the back edge both accesses have already happened,
so the address comparison tests the first member of the next pair. -/
theorem pair (H : History S) (hr : r < rows S.launches[t.1].ℓ)
    (hj : j+1 < count t) (parity : j%2 = count t%2)
    (cont : Walk n (if j+2 < count t then 789 else 674) m
      (frame t state i phase r p (j+2)) (masked t r p tail (j+2))) :
    Walk (n+30) 789 m (frame t state i phase r p j) (masked t r p tail j) := by
  let l := S.launches[t.1].ℓ
  let a := r * vocab l
  let c := t.2.1.val % 3 * chunk l
  let x := cursor 4 t.2.2.val j
  let o := atByte t r j
  let L := span l (t.2.1.val % 3)
  have txt := H.ofText t
  have hj₀ : j < count t := by omega
  have hx : x < 57588 := cursor_bound H hj₀
  have h₁ : 4*(a+c+x) < 2^32 := byte_bound H hr hj₀
  have hin := (elems (a := 0) H hr hj₀ (by decide)).1
  have hout := (elems (a := 1) H hr hj₀ (by decide)).1
  have hin' := (elems (a := 0) H hr hj (by decide)).1
  have hout' := (elems (a := 1) H hr hj (by decide)).1
  have live := live_work t state i phase r
  have low := low_work t state i phase r
  refine Go.alu (pc := 789) (ns := [x]) (w := x) txt
    rfl rfl rfl rfl rfl (by rw [a_cvt]; omega) ?_
  refine Go.alu (pc := 790) (ns := [a,c]) (w := a+c) txt
    rfl rfl rfl rfl rfl (by rw [a_add,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu (pc := 791) (ns := [a+c,x]) (w := a+c+x) txt
    rfl rfl rfl rfl rfl (by rw [a_add,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu (pc := 792) (ns := [a+c+x,2]) (w := o) txt rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_shl (P := 4) rfl]
    change (a+c+x)*4%2^64 = 4*(a+c+x)
    omega
  refine Go.alu (pc := 793) (ns := [l.arg 0,o]) (w := l.arg 0+o) txt rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt ((Nat.le_add_right _ _).trans_lt hin))) ?_
  refine VectorPass.load (pc := 794) (site := tag 658 794 805 (count t))
    (writes := maskStores t r p) H hr hj₀ rfl (tag_first parity) rfl
    (at_addr (u := 575) rfl ((Nat.le_add_right _ _).trans_lt hin)) ?_
  intro y k
  refine Four.go (pc := 795) (d := 576) (p := p) (x := fun e => (y.own e).loaded 4 (k.num e))
    txt (.inr (.inl ⟨rfl,rfl⟩)) rfl ?_ ?_
  · intro e he; interval_cases e <;> rfl
  refine Go.alu (pc := 803) (ns := [l.arg 1,o]) (w := l.arg 1+o) txt rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt ((Nat.le_add_right _ _).trans_lt hout))) ?_
  simp only [maskStores,List.foldr_cons,List.foldr_nil,tag_first parity]
  refine VectorPass.store (pc := 804) H hr hj₀ rfl rfl rfl
    (at_addr (u := 588) rfl ((Nat.le_add_right _ _).trans_lt hout)) rfl ?_
  refine VectorPass.load (pc := 805) H hr hj rfl (tag_second parity) rfl
    (at_next (u := 575) (j := j) (i := 0) rfl hin') ?_
  intro y' k'
  refine Four.go (pc := 806) (d := 589) (p := p) (x := fun e => (y'.own e).loaded 4 (k'.num e))
    txt (.inr (.inr ⟨rfl,rfl⟩)) rfl ?_ ?_
  · intro e he; interval_cases e <;> rfl
  simp only [maskStores,List.foldr_cons,List.foldr_nil,tag_second parity]
  refine VectorPass.store (pc := 814) H hr hj rfl rfl rfl (at_next (u := 588) (j := j) (i := 1) rfl hout') rfl ?_
  refine Go.alu (pc := 815) (ns := [x,8192]) (w := cursor 4 t.2.2.val (j+2)) txt
    rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_add,cursor_pair]; change (x+8192)%2^32 = x+8192; omega
  refine Go.alu (pc := 816) (ns := [cursor 4 t.2.2.val (j+2),L]) txt
    rfl rfl rfl rfl rfl (back H hj₀) ?_
  refine Go.bra (pc := 817) (w := ind (j+2 < count t)) txt rfl rfl rfl ?_ ?_
  · intro yes
    rw [ite_eq_left (ind_ne.mp yes)] at cont
    refine Go.mono (Go.sel ?_ cont) (by omega)
    exact ⟨rfl,rfl,Count.restore 34 rfl low live⟩
  · intro no
    rw [ite_eq_right (ind_eq.mp no)] at cont
    refine Go.jump (pc := 818) txt rfl rfl (Go.sel ?_ cont)
    exact ⟨rfl,rfl,Count.restore 34 rfl low live⟩

theorem allPairs (H : History S) (hr : r < rows S.launches[t.1].ℓ)
    (cont : Walk n 674 m (work t state i phase r) tail) :
    Walk (n+210) 789 m (frame t state i phase r p (count t%2))
      (masked t r p tail (count t%2)) := by
  let P (j k : Nat) := Walk k (if j < count t then 789 else 674) m
    (frame t state i phase r p j) (masked t r p tail j)
  have finish : P (count t) n := by
    unfold P masked
    rw [ite_eq_right (Nat.lt_irrefl _),VectorPass.done]
    exact .sel (Count.restore 2 rfl (low_work ..) (live_work ..)) cont
  have step : ∀ j k, j+1 < count t → j%2 = count t%2 → P (j+2) k → P j (k+30) := by
    intro j k hj hp next
    unfold P
    rw [ite_eq_left (by omega)]
    exact pair H hr hj hp next
  have first := VectorPass.pairs (cost := 30) (P := P) finish step
  have len := VectorPass.bounds H t
  unfold P at first
  rw [ite_eq_left (by omega)] at first
  exact first.mono (by omega)

end Output
end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.Output.allPairs

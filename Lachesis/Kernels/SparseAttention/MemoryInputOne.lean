import Kernels.SparseAttention.MemoryTraffic

/-! # Each writer occupies its rank alone -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {r p I i j g c z n m o b l h u a r' p' J : Nat} {e x w y q : H.E}
    {S : Cursor} {op op' : AsyncOp} {v v' : Bool}

theorem sameIssue (left : Fill H c z e t i op) (right : Fill H c z y t i op)
    (hit : H.X.In y (sm c z)) : e = y := by
  obtain ⟨_,head,unit⟩ := right.head
  exact left.unique _ _ head unit right.written hit

theorem sameFill (left : Fill H c z e t i op) (right : Fill H c z e s j op') :
    t = s ∧ i = j := by
  obtain ⟨_,head,unit⟩ := left.head
  obtain ⟨_,head',unit'⟩ := right.head
  obtain rfl := Option.some.inj (unit.symm.trans unit')
  cases head.symm.trans head'
  exact ⟨rfl,rfl⟩

theorem Query.alone (clock : Bank.Clock H)
    (a : Query H c z e t n r p I v i) (d' : Query H c z y s m r' p' I v' j) : e = y := by
  obtain rfl := Bank.one_issuer a.issuer d'.issuer (Fin.ext (a.cta.trans d'.cta.symm))
  have left := a.region
  have right := d'.region
  obtain ⟨rfl,rfl⟩ : v = v' ∧ i = j := by cases v <;> cases v' <;> simp at left right ⊢ <;> omega
  have := two_le_tiles k r
  have := two_le_tiles k r'
  obtain rfl : p = p' := by have := a.visit.compare d'.visit;omega
  obtain rfl := clock.at_unique a.stamp d'.stamp
    (by simp only [MbOp.offset,Bank.Cell,Box.qbar];split <;> omega)
  exact sameIssue a.body d'.body d'.hit

theorem Gather.alone (clock : Bank.Clock H)
    (left : Gather H c z e t n r p I j g i)
    (right : Gather H c z y s m r' p' J b h u) (eq : I+j=J+b) : e = y := by
  have x := left.region
  have y' := right.region
  obtain rfl := History.same_elected (Fin.ext (left.cta.trans right.cta.symm))
    (show wp t = wp s by have := left.warp.1;have := right.warp.1;omega)
    left.warp.2.2 right.warp.2.2
  obtain rfl : g = h := by omega
  obtain rfl : i = u := by omega
  have first := left.stamp
  rw [eq] at first
  obtain rfl := clock.at_unique first right.stamp (by
    have := left.strip; simp only [MbOp.offset,Bank.Cell,Box.target];omega)
  exact sameIssue left.body right.body right.hit

theorem Rope.alone (clock : Bank.Clock H)
    (left : Rope H c z e t n r p I j g) (right : Rope H c z y s m r' p' J b h)
    (eq : I+j=J+b) : e = y := by
  have cta : t.1 = s.1 := Fin.ext (left.cta.trans right.cta.symm)
  have hit := right.region.2
  rw [← cta] at hit
  have pair : (t.2.val-320,g) = (s.2.val-320,h) := by
    by_contra ne
    exact Rotary.apart _ left.lane left.part right.lane right.part ne left.region.2 hit
  obtain ⟨wl,rfl⟩ := Prod.mk.inj pair
  obtain rfl := Prod.ext cta (show t.2=s.2 by
    have := left.warp
    have := right.warp
    unfold wp at *
    exact Fin.ext (by omega))
  have cmp := left.visit.compare right.visit
  have := left.tile
  have := right.tile
  obtain ⟨rfl,rfl,rfl⟩ : p=p' ∧ I=J ∧ j=b := by omega
  obtain ⟨_,_,_,mark,cell,_⟩ := left.stamp
  obtain ⟨_,hr,yes⟩ := left.issue
  obtain ⟨_,hr',yes'⟩ := right.issue
  obtain rfl := Index.same (fun _ _ a b => clock.at_unique a b cell)
    (left.prior.issue mark cell hr yes) (right.prior.issue mark cell hr' yes')
  exact sameIssue left.body right.body right.hit

theorem Traffic.alone (clock : Bank.Clock H) (left : Traffic H c z e b m)
    (right : Traffic H c z y l n) (eq : b = l) (wr : H.X.Writes e) : e = y := by
  cases left with
  | sample a => exact (a.noWrite wr).elim
  | query a =>
    cases right with
    | query d' => exact a.alone clock (Nat.eq_of_mul_eq_mul_left (by decide) eq ▸ d')
    | sample d' => have := d'.shape;omega
    | _ => omega
  | gather a =>
    cases right with
    | gather d' => exact a.alone clock d' (by omega)
    | rope d' => have := a.region.1; have := d'.region.1;omega
    | sample d' => have := d'.shape;omega
    | _ => omega
  | rope a =>
    cases right with
    | rope d' => exact a.alone clock d' (by omega)
    | gather d' => have := a.region.1; have := d'.region.1;omega
    | sample d' => have := d'.shape;omega
    | _ => omega

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Traffic.alone

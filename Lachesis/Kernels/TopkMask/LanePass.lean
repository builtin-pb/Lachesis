import Kernels.TopkMask.LaneLoop

/-! # The final shared key pass, K727–767

Every thread in an admitted launch enters the pair loop. The low bit of
the visit count determines whether it performs one more load afterward.
The registers below 422 survive this whole fragment.
-/

namespace Lachesis.TopkMask.Lane
open Front Flow
variable {S : Launches} {b b' : Regs} {t : S.Thread}
    {bad : StepOut (Option Nat × Loc) → Prop} {tail : Script (Option Nat × Loc) Nat}
    {n m p v : Nat}

namespace Count

/-- K725. The source's empty-lane path is unreachable at these sizes. -/
theorem enter (H : History S) (t : S.Thread) :
    AluOp.apply (.setp .ge 32 false)
      [t.2.2.val, span S.launches[t.1].ℓ (t.2.1.val % 3)] = 0 := by
  obtain ⟨_,h⟩ := H.call t.1
  obtain ⟨lo,hi,_⟩ := h.span_bounds (Nat.mod_lt t.2.1.val (by decide : 0 < 3))
  have := H.tid t
  rw [a_geu,ind_eq]
  omega

private theorem start (H : History S)
    (hl : (base t p b).all (fun r => Nat.blt r.1 422))
    (hk : Keeps (base t p b) (base t p b))
    (cont : Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n 600 m (frame t 0 0 p b) (suffix t tail 0)) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+9) 591 m (base t p b) (suffix t tail 0) := by
  let u := t.2.2.val
  have txt := H.ofText t
  have enough := bounds H t
  refine Go.alu (pc := 591) (ns := [0]) (w := 0) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 592) (w := 0) txt rfl rfl rfl rfl ?_
  refine Go.alu (pc := 593) (ns := [remaining t,1024]) (w := 0) txt
    rfl rfl rfl rfl rfl (by rw [a_ltu,ind_eq]; omega) ?_
  refine Go.alu (pc := 594) (ns := [0]) (w := 0) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 595) (ns := [u]) (w := u) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc := 596) (w := 0) txt rfl rfl rfl rfl ?_
  refine Go.alu (pc := 597) (ns := [0]) (w := 0) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 598) (ns := [u]) (w := cursor 1 u 0) txt
    rfl rfl rfl rfl rfl (by simp [cursor]) ?_
  refine Go.alu (pc := 599) (ns := [0]) (w := 0) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ cont
  exact ⟨rfl,rfl,rfl,restore 7 rfl hl hk⟩

private theorem last (H : History S)
    (hl : b.all (fun r => Nat.blt r.1 422)) (hk : Keeps (base t p b) b)
    (cont : ∀ v, Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n 629 m ((422,v)::b) tail) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+10) 619 m (frame t (2*(countVisits t/2)) v p b)
        (suffix t tail (2*(countVisits t/2))) := by
  let i := 2*(countVisits t / 2)
  let mask := AluOp.apply (.and 32) [remaining t,1024]
  let test := AluOp.apply (.setp .ne 32 true) [mask,0]
  have txt := H.ofText t
  refine Go.alu (pc := 619) (ns := [remaining t,1024]) (w := mask) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 620) (ns := [mask,0]) (w := test) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.bra (pc := 621) (w := test) txt rfl rfl rfl ?_ ?_
  · intro hn
    have he : countVisits t % 2 ≠ 1 := fun h => hn ((odd t).mpr h)
    rw [show suffix t tail (2*(countVisits t/2)) = tail by
      rw [show 2*(countVisits t/2) = countVisits t by omega,done]]
    refine Go.mono (Go.sel ?_ (cont v)) (by omega)
    exact ⟨rfl, restore 5 rfl hl hk⟩
  · intro hz
    have ho := (odd t).mp hz
    have hi : i < countVisits t := by omega
    let x := cursor 1 t.2.2.val i
    let y := AluOp.apply (.shl 32) [x,2]
    have hx : x < 57588 := offset H hi
    refine Go.alu (pc := 622) (ns := [x,2]) (w := y) txt rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 623) (ns := [1040]) (w := 1040) txt rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 624) (ns := [1040,y]) (w := 1040+4*x) txt
      rfl rfl rfl rfl rfl (address hx) ?_
    refine staged H (pc := 625) hi rfl (by unfold countTag; split_ifs <;> omega)
      rfl (at_key hx rfl) ?_
    intro u
    let a := (v + larger u p)%2^32
    refine Go.alu (pc := 626) (ns := [u,p]) (w := AluOp.apply (.setp .gt 32 false) [u,p])
      txt rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 627) (ns := [1,0,AluOp.apply (.setp .gt 32 false) [u,p]])
      (w := larger u p) txt rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (pc := 628) (ns := [v,larger u p]) (w := a) txt rfl rfl rfl rfl rfl rfl ?_
    rw [show i+1 = countVisits t by omega,done]
    refine Go.sel ?_ (cont a)
    exact ⟨rfl,restore 12 rfl hl hk⟩

theorem pass (H : History S)
    (hl : b.all (fun r => Nat.blt r.1 422)) (hk : Keeps (base t p b) (base t p b))
    (cont : ∀ v, Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n 629 m ((422,v)::b) tail) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+551) 591 m (base t p b) (countScript t tail) := by
  have low : (base t p b).all (fun r => Nat.blt r.1 422) := by simp [base,hl]
  have saved : Keeps (base t p b) b := hk.2.2.2.2
  let N := countVisits t / 2
  have loop : ∀ left i, i + left = N → ∀ u,
      Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
        (fun _ => True) (n+10+19*left) (if i=N then 619 else 600) m
          (frame t (2*i) u p b) (suffix t tail (2*i)) := by
    intro left
    induction left with
    | zero =>
      intro i hi u
      obtain rfl : i = N := by omega
      rw [ite_eq_left rfl]
      exact last H hl saved cont
    | succ left ih =>
      intro i hi u
      have lt : i < N := by omega
      rw [ite_eq_right lt.ne,show n+10+19*(left+1) = n+10+19*left+19 by omega]
      exact pair H lt low hk (ih (i+1) (by omega))
  have len := visits H t
  have first := loop N 0 (by omega) 0
  rw [ite_eq_right (by omega : 0 ≠ N)] at first
  exact (start H low hk first).mono (by omega)

end Count

/-- K727–767. The number in register 422 is used only by the immediately
following five full-mask exchanges and the optional atomic increment. -/
theorem counted_go (H : History S) (t : S.Thread) (tail : Script (Option Nat × Loc) Nat)
    (hp : b.lookup 419 = some p) (he : b.lookup 421 = some 0)
    (hr : b.lookup 49 = some (span S.launches[t.1].ℓ (t.2.1.val % 3) - 1 - t.2.2.val))
    (ht : b.lookup 16 = some t.2.2.val)
    (hk : Keeps b b') (hl : b'.all (fun r => Nat.blt r.1 422))
    (cont : ∀ v, Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n 629 m ((422,v)::b') tail) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+551) 591 m b (countScript t tail) := by
  have all : Keeps b (Count.base t p b') := ⟨he,ht,hp,hr,hk⟩
  exact .sel all (Count.pass H hl (Count.live all) cont)

/-- K727–784. The scalar reads, warp exchanges and lane zero's
optional increment preserve all live registers below the count. -/
theorem pass (H : History S) (t : S.Thread) (tail : Script (Option Nat × Loc) Nat)
    (hp : b.lookup 419 = some p) (he : b.lookup 421 = some 0)
    (hr : b.lookup 49 = some (span S.launches[t.1].ℓ (t.2.1.val % 3) - 1 - t.2.2.val))
    (ht : b.lookup 16 = some t.2.2.val)
    (hk : Keeps b b') (hl : b'.all (fun r => Nat.blt r.1 422))
    (cont : Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n 645 (m+5) b' tail) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+567) 591 m b (countScript t (script t tail)) := by
  have save : Keeps b ((16,t.2.2.val)::b') := ⟨ht,hk⟩
  refine counted_go H t (script t tail) hp he hr ht save (by simp [hl]) ?_
  intro v
  refine programmed H t tail rfl rfl (keep (by decide) hl (Count.live save).2) ?_ cont
  exact List.all_eq_true.mpr fun r h =>
    Nat.blt_eq.mpr ((Nat.blt_eq.mp (List.all_eq_true.mp hl r h)).trans (by decide))

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.pass

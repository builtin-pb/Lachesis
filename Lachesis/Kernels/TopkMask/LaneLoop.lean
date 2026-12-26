import Kernels.TopkMask.LaneCount

/-! # A pair of shared key reads

The loop frame is the three registers read across the back edge, then
the registers that survive the loop. A caller needs the PC and the
two addresses, independent of the values returned by either load.
-/

namespace Lachesis.TopkMask.Lane.Count
open Front Flow

variable {S : Launches} {t : S.Thread} {b b' c : Regs}
    {bad : StepOut (Option Nat × Loc) → Prop} {tail : Script (Option Nat × Loc) Nat}
    {n m pc i x p v : Nat}

/-- The live subset of a bank is consistent, even if the larger bank
contains both the old and the new value of some register. -/
theorem live (hk : Keeps b b') : Keeps b' b' := by
  suffices ∀ c : Regs, (∀ x y, b'.lookup x = some y → c.lookup x = some y) → Keeps c b' from
    this b' (fun _ _ h => h)
  induction b' with
  | nil => exact fun _ _ => trivial
  | cons r b' ih =>
    obtain ⟨a,u⟩ := r
    intro c h
    have hh : ((a,u)::b').lookup a = some u := by simp
    refine ⟨h a u hh, ih hk.2 c ?_⟩
    intro x y hy
    apply h
    rw [List.lookup_cons]
    split
    next he =>
      have h₀ := (Keeps.lookup (b' := b') hk.2) hy
      rw [beq_iff_eq.mp he,hk.1] at h₀
      exact h₀
    exact hy

/-- Drop all writes to the scratch registers at once. -/
theorem restore {bound : Nat} (n : Nat) (hi : (c.take n).all (fun r => Nat.ble bound r.1))
    (hl : b'.all (fun r => Nat.blt r.1 bound)) (hk : Keeps (c.drop n) b') : Keeps c b' := by
  induction n generalizing c with
  | zero => exact hk
  | succ n ih =>
    cases c with
    | nil => exact hk
    | cons r rs =>
      rw [List.take_succ_cons,List.all_cons,Bool.and_eq_true,Nat.ble_eq] at hi
      exact keep hi.1 hl (ih hi.2 hk)

def base (t : S.Thread) (p : Nat) (b : Regs) : Regs :=
  (421,0) :: (16,t.2.2.val) :: (419,p) :: (49,remaining t) :: b

def frame (t : S.Thread) (i v p : Nat) (b : Regs) : Regs :=
  (425,i) :: (424,cursor 1 t.2.2.val i) :: (422,v) :: base t p b

theorem staged (H : History S) {a : Src Nat} (hi : i < countVisits t)
    (hp : Nat.blt pc Site.length = true) (tag : countTag (countVisits t) i = pc)
    (line : text.line pc = (none, .ld .weak (.sp .shared) 4 [x] a))
    (ha : opd 0 b a = some (1040 + (2080 + 4 * cursor 1 t.2.2.val i)))
    (cont : ∀ u, Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n (pc+1) m ((x,u)::b) (suffix t tail (i+1))) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+1) pc m b (suffix t tail i) := by
  rw [more hi,read,tag]
  refine Action.load (H.ofText t) hp line ha (elems H hi) ?_
  intro y k
  refine ⟨some pc, suffix t tail (i+1), Script.asked y k rfl, ?_⟩
  exact cont ((y.own 0).loaded 4 (k.num 0))

theorem at_key {r x : Nat} (hx : x < 57588) (hr : b.lookup r = some (1040 + 4*x)) :
    opd 0 b (.disp r 32 2080) = some (1040 + (2080 + 4*x)) := by
  simp only [opd,hr,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.map_some]
  exact congrArg some (ofInt_add (by omega) (by omega))

private theorem at_next {r j u : Nat} (hx : cursor 1 u j < 57588)
    (hr : b.lookup r = some (1040 + 4 * cursor 1 u j)) :
    opd 0 b (.disp r 32 6176) = some (1040 + (2080 + 4 * cursor 1 u (j+1))) := by
  simp only [opd,hr,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.map_some,cursor_next]
  exact congrArg some (ofInt_add (by omega) (by omega))

/-- K741–744, K745–748 and K764–767 use the same increment. -/
def larger (x p : Nat) : Nat :=
  AluOp.apply .selp [1,0,AluOp.apply (.setp .gt 32 false) [x,p]]

/-- The same argument applies on every trip through K738–756. -/
theorem pair (H : History S) (hi : i < countVisits t / 2)
    (hl : (base t p b).all (fun r => Nat.blt r.1 422))
    (hk : Keeps (base t p b) (base t p b))
    (cont : ∀ u, Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n (if i+1 = countVisits t / 2 then 619 else 600)
        m (frame t (2*(i+1)) u p b) (suffix t tail (2*(i+1)))) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+19) 600 m (frame t (2*i) v p b) (suffix t tail (2*i)) := by
  let j := 2*i
  let x := cursor 1 t.2.2.val j
  let y := AluOp.apply (.shl 32) [x,2]
  let N := countVisits t
  have h₁ : j < countVisits t := by omega
  have h₂ : j+1 < countVisits t := by omega
  have hx : x < 57588 := offset H h₁
  have hn := (visits H t).2
  have txt := H.ofText t
  refine Go.alu (pc := 600) (ns := [x,2]) (w := y) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 601) (ns := [1040]) (w := 1040) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 602) (ns := [1040,y]) (w := 1040+4*x) txt
    rfl rfl rfl rfl rfl (address hx) ?_
  refine staged H (pc := 603) h₁ rfl (by unfold countTag; split_ifs <;> omega)
    rfl (at_key hx rfl) ?_
  intro u
  let a := (v + larger u p)%2^32
  refine Go.alu (pc := 604) (ns := [u,p]) (w := AluOp.apply (.setp .gt 32 false) [u,p])
    txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 605) (ns := [1,0,AluOp.apply (.setp .gt 32 false) [u,p]])
    (w := larger u p) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 606) (ns := [v,larger u p]) (w := a) txt rfl rfl rfl rfl rfl rfl ?_
  refine staged H (pc := 607) h₂ rfl (by unfold countTag; split_ifs <;> omega)
    rfl (at_next (u := t.2.2.val) (j := j) hx rfl) ?_
  intro w
  let z := (a + larger w p)%2^32
  refine Go.alu (pc := 608) (ns := [w,p]) (w := AluOp.apply (.setp .gt 32 false) [w,p])
    txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 609) (ns := [1,0,AluOp.apply (.setp .gt 32 false) [w,p]])
    (w := larger w p) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 610) (ns := [a,larger w p]) (w := z) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 611) (ns := [x,2048]) (w := cursor 1 t.2.2.val (j+2)) txt
    rfl rfl rfl rfl rfl (by rw [a_add,cursor_pair]; change (x+2048)%2^32 = x + 2048; omega) ?_
  refine Go.alu (pc := 612) (ns := [j,2]) (w := j+2) txt
    rfl rfl rfl rfl rfl (by rw [a_add,Nat.mod_eq_of_lt (by omega)]) ?_
  let f := AluOp.apply (.shr 32 false) [remaining t,10]
  let g := AluOp.apply (.add 32) [f,1]
  refine Go.alu (pc := 613) (ns := [remaining t,10]) (w := f) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 614) (ns := [f,1]) (w := g) txt rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc := 615) (ns := [g,8388606]) (w := 2*(N/2)) txt
    rfl rfl rfl rfl rfl (paired H t) ?_
  refine Go.alu (pc := 616) (ns := [j+2,2*(N/2)]) (w := ind (i+1 = N/2)) txt
    rfl rfl rfl rfl rfl (finished hi hn) ?_
  refine Go.bra (pc := 617) (w := ind (i+1 = N/2)) txt rfl rfl rfl ?_ ?_
  · intro h
    have go := cont z
    rw [ite_eq_left (ind_ne.mp h)] at go
    refine Go.mono (Go.sel ?_ go) (by omega)
    exact ⟨rfl,rfl,rfl,restore 20 rfl hl hk⟩
  · intro h
    have go := cont z
    rw [ite_eq_right (ind_eq.mp h)] at go
    refine Go.jump (pc := 618) txt rfl rfl (Go.sel ?_ go)
    exact ⟨rfl,rfl,rfl,restore 20 rfl hl hk⟩

end Lachesis.TopkMask.Lane.Count
#print axioms Lachesis.TopkMask.Lane.Count.pair

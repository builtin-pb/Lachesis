import Kernels.TopkMask.LanePass
import Kernels.TopkMask.RangeRows
import Kernels.TopkMask.Reset

/-! # The pivot and the last scalar pass

The pivot is loaded once at K720. The next two barriers separate the
zero store, the increments and reuse of their word. The registers for
the masked output addresses, and the pivot itself, survive this pass.
-/

namespace Lachesis.TopkMask.Lane
open Front Flow
variable {S : Launches} {t : S.Thread} {state i phase r n m p : Nat}
    {bad : Record → Prop} {tail : Nat → Route}

local notation "Walk" => Go (S.prog.env t) (fun _ _ => True)
  (Script.plan (A := Nat) (S.prog.env t) bad) (fun _ => True)

/-- Row offset in elements and base of the corresponding input row in bytes. -/
def work (t : S.Thread) (state i phase r : Nat) : Regs :=
  let l := S.launches[t.1].ℓ
  (172,l.arg 0 + 4 * (r * vocab l)) :: (170,r * vocab l) :: rowRegs t state i phase

theorem live_work (t : S.Thread) (state i phase r : Nat) :
    Keeps (work t state i phase r) (work t state i phase r) := by
  repeat' first | exact trivial | refine ⟨rfl,?_⟩

theorem low_work (t : S.Thread) (state i phase r : Nat) :
    (work t state i phase r).all (fun r => Nat.blt r.1 173) := rfl

def counted (t : S.Thread) (q : Route) : Route :=
  Bar.sync (S.prog.env t) Site.pivot (countScript t (script t (Bar.sync (S.prog.env t) Site.totals q)))

def pivot (t : S.Thread) (tail : Nat → Route) : Route :=
  Script.ask 585 fun m y k =>
    let p := (y.own 0).loaded 4 (k.num 0)
    let q := counted t (tail p)
    (Action.reads [sharedWord t 2048] y, m,
      if t.2.2.val = 0 then Script.put 588 (Action.writes .weak [sharedWord t 1024] [0]) q
      else q)

theorem pivot_word (H : History S) (t : S.Thread) :
    (S.prog.env t).elems (.sp .shared) 4 1 3088 = some [sharedWord t 2048] := by
  obtain ⟨_,h⟩ := H.call t.1
  have he : (S.prog.env t).bytes (.sp .shared) 4 4 3088 = some (sharedWord t 2048) :=
    h.shared_word (S := S) (κ := t.1) (H.program t.1) t.2 (o := 2048) (by rw [h.shared]; omega) rfl
  rw [Env.elems_one,he]; rfl

theorem vector_enter (H : History S) (t : S.Thread) :
    AluOp.apply (.setp .ge 32 false)
      [4*t.2.2.val,span S.launches[t.1].ℓ (t.2.1.val % 3)] = 0 := by
  obtain ⟨_,h⟩ := H.call t.1
  obtain ⟨lo,hi,_⟩ := h.span_bounds (Nat.mod_lt t.2.1.val (by decide : 0 < 3))
  have := H.tid t
  rw [a_geu,ind_eq]
  omega

private theorem counted_steps (H : History S) {q : Route}
    (cont : Walk (n+1) 647 (m+7) ((468,0)::(419,p)::work t state i phase r) q) :
    Walk (n+572) 589 m ((419,p)::work t state i phase r) (counted t q) := by
  let L := span S.launches[t.1].ℓ (t.2.1.val % 3)
  have txt := H.ofText t
  have low := low_work t state i phase r
  have live := live_work t state i phase r
  refine Go.alu (pc := 589) (ns := [t.2.2.val,L]) (w := 0) txt rfl rfl
    rfl rfl rfl (Count.enter H t) ?_
  refine Bar.go (pc := Site.pivot) H rfl rfl ?_
  refine pass (n := n+3) (b' := (419,p)::work t state i phase r) (p := p) H t _
    rfl rfl rfl rfl ⟨rfl,Count.restore 2 rfl low live⟩ rfl ?_
  refine Go.alu (pc := 645) (ns := [4*t.2.2.val,L]) (w := 0) txt
    rfl rfl rfl rfl rfl (vector_enter H t) ?_
  exact Bar.go H rfl rfl cont

theorem pivot_go (H : History S)
    (cont : ∀ p, Walk (n+1) 647 (m+7) ((468,0)::(419,p)::work t state i phase r) (tail p)) :
    Walk (n+577) 584 m (work t state i phase r) (pivot t tail) := by
  let u := t.2.2.val
  have txt := H.ofText t
  have low := low_work t state i phase r
  have live := live_work t state i phase r
  refine Go.alu (pc := 584) (ns := [u,0]) (w := ind (u ≠ 0)) txt
    rfl rfl rfl rfl rfl (Reset.nonzero (H.tid t)) ?_
  refine Action.load (pc := 585) (addr := 3088) txt rfl rfl rfl (pivot_word H t) ?_
  intro y k
  let p := (y.own 0).loaded 4 (k.num 0)
  let q := counted t (tail p)
  let clear := Action.writes .weak [sharedWord t 1024] [0]
  refine ⟨some 585, if u = 0 then Script.put 588 clear q else q, Script.asked y k rfl,?_⟩
  refine Go.bra (pc := 586) (w := ind (u ≠ 0)) txt rfl rfl rfl ?_ ?_
  · intro ne
    rw [ite_eq_right (ind_ne.mp ne)]
    refine Go.mono (Go.sel ?_ (counted_steps H (cont p))) (by omega)
    exact ⟨rfl, Count.restore 2 rfl low live⟩
  · intro he
    rw [ite_eq_left (not_not.mp (ind_eq.mp he))]
    have helem : (S.prog.env t).elems (.sp .shared) 4 1 2064 = some [sharedWord t 1024] := by
      rw [Env.elems_one,count_word H t]; rfl
    refine Go.alu (pc := 587) (ns := [0]) (w := 0) txt rfl rfl rfl rfl rfl rfl ?_
    refine Action.store (pc := 588) (addr := 2064) (tag := some 588)
      (vs := [0]) (q' := q) txt rfl rfl rfl rfl helem Script.puts ?_
    refine Go.sel ?_ (counted_steps H (cont p))
    exact ⟨rfl, Count.restore 3 rfl low live⟩

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.pivot_go

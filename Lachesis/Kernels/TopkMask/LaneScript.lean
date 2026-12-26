import Kernels.TopkMask.LaneWord

/-! # The action list at K769–784

The five shuffle tags are their instruction numbers. The data offered
to the warp need not be predicted by a caller of this fragment. At each
tag we use `Pick.num 0` of the script as a place to put the offered
number and `Pick.num 1` as the following sum. These are parameters of
the list of actions, independent of the PTX instruction's own picks.
Only the last sum affects the list, by selecting the optional add. -/

namespace Lachesis.TopkMask.Lane
open Front Flow
variable {L : Type} {e : Env Nat L} {pc v d m n u w : Nat} {r : StepOut L}

theorem emitted_reply (e : Env Nat L) (m pc v d : Nat) (t : Told) :
    ∃ u w, Reply e m pc v d (emitted e m pc v d t) u w := by
  unfold emitted
  split
  next good =>
    split
    next o ho => exact ⟨_,_,.returned t o good ho⟩
    next ho => exact ⟨0,0,.missing t _ _ good ho⟩
  next bad => exact ⟨0,0,.mismatch t.ins _ _ bad⟩

theorem Reply.told (hr : Reply e m pc v d r u w) : ∃ t, emitted e m pc v d t = r := by
  cases hr with
  | returned t o good ho => exact ⟨t, by simp [emitted, good, ho]⟩
  | mismatch ins _ _ bad =>
    exact ⟨Told.all (ins := ins), by simp [emitted, bad]⟩
  | missing t _ _ good ho => exact ⟨t, by simp [emitted, good, ho]⟩

variable {S : Launches} {b b' : Regs} {bad : StepOut (Option Nat × Loc) → Prop}

private def remaining (t : S.Thread) (tail : Script (Option Nat × Loc) Nat) :
    Nat → Nat → Script (Option Nat × Loc) Nat
  | 0, v =>
    if (S.prog.env t).lane.val = 0 ∧ v ≠ 0 then
      Script.ask 644 fun m y _ => (atom t v (y.own 0), m, tail)
    else tail
  | left+1, _ =>
    let i := 4 - left
    Script.ask (Site.shuffle i) fun m y p =>
      (emitted (S.prog.env t) m (Site.shuffle i) (p.num 0) (16 >>> i) y, m+1,
        remaining t tail left (p.num 1 % 2^32))

/-- The portion of a script from pc 629 up to, but excluding, pc 645. -/
def script (t : S.Thread) (tail : Script (Option Nat × Loc) Nat) :
    Script (Option Nat × Loc) Nat := remaining t tail 5 0

/-- The script covers every local run, including failures, without a
premise on any of the values its thread reads from the warp. -/
theorem programmed (H : History S) (t : S.Thread) (tail : Script (Option Nat × Loc) Nat)
    (hv : b.lookup 422 = some v) (ht : b.lookup 16 = some t.2.2.val)
    (hk : Keeps b b') (hl : b'.all (fun r => Nat.blt r.1 448))
    (cont : Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) n 645 (m+5) b' tail) :
    Go (S.prog.env t) (fun _ _ => True) (Script.plan (S.prog.env t) bad)
      (fun _ => True) (n+16) 629 m b (script t tail) := by
  let phase (i v : Nat) := if i = 6 then tail else remaining t tail (5-i) v
  refine scan H t (fun i q v => q = phase i v) rfl hv ht hk hl ?_ ?_ ?_
  · intro i hi q v r u w hq hr
    obtain ⟨y,he⟩ := hr.told
    subst q
    let p : Pick := ⟨fun j => if j = 0 then v else u+v, fun _ _ _ => none⟩
    have curr : phase i v = Script.ask (Site.shuffle i) (fun m y p =>
        (emitted (S.prog.env t) m (Site.shuffle i) (p.num 0) (16 >>> i) y, m+1,
          remaining t tail (5-(i+1)) (p.num 1 % 2^32))) := by
      dsimp only [phase]
      rw [ite_eq_right (by omega),show 5-i = (5-(i+1))+1 by omega,remaining]
      rw [show 4-(5-(i+1)) = i by omega]
    refine ⟨some (Site.shuffle i),phase (i+1) ((u+v)%2^32),?_,rfl⟩
    rw [curr]
    exact Script.asked y p (by simp [phase,show i+1 ≠ 6 by omega,p,he])
  · intro q v y hq lane _ ne
    subst q
    refine ⟨some 644,tail,?_,rfl⟩
    change (Script.plan (S.prog.env t) bad).does _ (remaining t tail 0 v) _ _ _ _
    rw [remaining, ite_eq_left ⟨lane,ne⟩]
    exact Script.asked (Told.all y) .all rfl
  · rintro i q v (⟨rfl,off⟩|rfl) rfl
    · change Go _ _ _ _ _ _ _ _ (remaining t tail 0 v)
      rw [remaining, ite_eq_right off]
      exact cont
    · exact cont

/-- Arbitrary script parameters always give the five replies in increasing
order of both meeting number and site, then at most one increment. -/
theorem records (t : S.Thread) (tail : Script (Option Nat × Loc) Nat) (m : Nat) (o : Replies) :
    ∃ steps : List (Nat × StepOut (Option Nat × Loc)), steps.length = 5 ∧
      (∀ i < 5, ∃ r v u w, steps[i]? = some (Site.shuffle i,r) ∧
        Reply (S.prog.env t) (m+i) (Site.shuffle i) v (16 >>> i) r u w) ∧
      ∃ extra o', (extra = [] ∨ ∃ v y, (S.prog.env t).lane.val = 0 ∧ v < 2^32 ∧ v ≠ 0 ∧
        extra = [(644,atom t v y)]) ∧
        script t tail m o = steps ++ extra ++ tail (m+5) o' := by
  let body := (List.range 5).map fun i =>
    (Site.shuffle i, emitted (S.prog.env t) (m+i) (Site.shuffle i) ((o i).2.num 0) (16 >>> i) (o i).1)
  let v := (o 4).2.num 1 % 2^32
  have eq : script t tail m o =
      body ++ remaining t tail 0 v (m+5) (fun i => o (i+5)) := by rfl
  refine ⟨body, by simp [body], ?_, ?_⟩
  · intro i hi
    obtain ⟨u,w,hr⟩ := emitted_reply (S.prog.env t) (m+i) (Site.shuffle i)
      ((o i).2.num 0) (16 >>> i) (o i).1
    exact ⟨_,_,u,w, by simp [body,hi], hr⟩
  · rw [eq, remaining]
    split
    next h =>
      refine ⟨[(644,atom t v ((o 5).1.own 0))], fun i => o (i+6),
        .inr ⟨v,_,h.1,Nat.mod_lt _ (by decide),h.2,rfl⟩,?_⟩
      rw [List.append_assoc]
      rfl
    next => exact ⟨[],fun i => o (i+5),.inl rfl,by rw [List.append_nil]⟩

end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.programmed
#print axioms Lachesis.TopkMask.Lane.records

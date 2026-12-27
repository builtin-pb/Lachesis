import Kernels.DeepSeekRouter.Producer.Entry
import Kernels.MoeDispatch.Meeting

/-! # Full-mask meetings in a lane trace

Idle continuations may supply the same valid site to every lane. For
the first shuffle choose the actual group. For the CTA barrier the common
argument is zero. Every actual reply at a successful step stays in the
event list, so the collective proof can join lanes later. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {t : S.Thread} {T : LaneTrack (S := S) t}
    {i j pc m : Nat} {b : Regs} {rs : Acts}

/-- Full-mask warp meeting and any CTA barrier stages. -/
def meeting (t : S.Thread) (m pc x : Nat) (u : Told) (rest : List (List (Ev Location))) : Record :=
  ⟨Dispatch.rendezvous (S := S) t m pc x u ++ rest, []⟩

def dummy (s : State) (t : S.Thread) (m : Nat) :=
  Dispatch.offer s (if m = 0 then group t else 0)

theorem meet_loc (t : S.Thread) (m : Nat) :
    (S.prog.env t).meet full m = (some t.1.val,.meet (row t) (group t) full m) := by
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem offer_allowed (t : S.Thread) (s : State) (m pc x : Nat) (rest : List (List (Ev Location)))
    (hr : (⟨rest,[]⟩ : Record).fails = false) :
    Follows (S := S) t.1 (Allow (S := S) t)
      (meeting (S := S) t m pc x (dummy s t m) rest) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro _ _ _ _ _ _ _ eq
    cases eq
  · intro _ _ _ eq
    simp [meeting,Dispatch.rendezvous,refused] at eq
  · intro _ _ _ _ _ _ _ _ eq
    cases eq
  · intro _ _ more later eq
    simp only [meeting,Dispatch.rendezvous,List.cons_append,List.nil_append,
      List.cons.injEq, Ev.meet.injEq,meet_loc,Prod.mk.injEq,Loc.meet.injEq] at eq
    obtain ⟨⟨⟨_,_,_,_,hm⟩,_,rfl⟩,_⟩ := eq.1
    subst m
    exact ⟨_,rfl,rfl⟩
  · intro _ _ _ eq
    cases eq
  · intro _ _ _ _ _ _
    exact hr

private theorem passed {s z : State} {op : Instr Reg} {x : Nat}
    {u : Told} {c : Pick} {r : Record} {rest} {post : Option State} {ok}
    (h : meetStep (S.prog.env t) s op x false u c rest post ok = some (r,z))
    (good : Allow (S := S) t r) :
    ∃ w, post = some w ∧
      r = ⟨syncEvs (S.prog.env t) s (op.maskAt (S.prog.env t) s) x false u ++ rest, []⟩ ∧
      z = { w with meets := s.meets + 1 }.adv := by
  obtain ⟨_,he,hz⟩ := meetStep_read h
  cases test : MeetOk s u.ins && ok
  · simp only [test,Bool.false_eq_true,↓reduceIte, Option.isSome_none] at he
    subst r
    have bad := good.available _ _ _ _ _ rfl
    simp at bad
  · simp only [test,↓reduceIte] at he hz
    cases post with
    | none =>
      subst r
      have bad := good.available _ _ _ _ _ rfl
      simp at bad
    | some w => exact ⟨w,rfl,he.symm,hz.symm⟩

theorem W.meet (p : W T g i j pc m b rs) {op : Instr Reg}
    (hp : Nat.blt (pos g pc) (size g) = true)
    (hc : line g (pos g pc) = (none,op))
    (x : Nat) (post : Told → Option State)
    (rest : Told → List (List (Ev Location))) (ok : Told → Bool)
    (mask : (op.mask.bind ((T.state j).val (S.prog.env t))) = some full)
    (step : ∀ u c, Instr.step (S.prog.env t) (T.state j) u c op =
      meetStep (S.prog.env t) (T.state j) op x false u c (rest u) (post u) (ok u))
    (ready : (post (dummy (T.state j) t m)).isSome)
    (passes : ok (dummy (T.state j) t m))
    (safe : (⟨rest (dummy (T.state j) t m), []⟩ : Record).fails = false) :
    ∃ u w, post u = some w ∧
      Allow (S := S) t (meeting (S := S) t m (pos g pc) x u (rest u)) ∧
      T.Path i (j+1) (rs ++ [(j,meeting (S := S) t m (pos g pc) x u (rest u))]) ∧
      T.state (j+1) = { w with meets := (T.state j).meets + 1 }.adv := by
  let v := dummy (T.state j) t m
  have hmask : op.maskAt (S.prog.env t) (T.state j) = full := by
    rw [Instr.maskAt,mask]; rfl
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp ready
  have yes : (MeetOk (T.state j) v.ins && ok v) = true := by
    rw [show ok v = true from passes]
    unfold v dummy
    rw [Dispatch.meet_offer]; rfl
  have can : Instr.step (S.prog.env t) (T.state j) v .all op =
      some (meeting (S := S) t m (pos g pc) x v (rest v),
        { w with meets := (T.state j).meets + 1 }.adv) := by
    rw [step, show post v = some w from hw, meetStep_some (by rw [mask]; rfl)
      (by rw [hmask]; exact full_names _) yes, hmask, Dispatch.sync p.run.here.mt p.run.here.pc]
    rfl
  have fetch := p.run.here.fetch p.text hp hc
  obtain ⟨u,c,hstep⟩ := T.took fetch ⟨_,_,_,_,can⟩
  have good := T.prefer j ⟨_,_,valid_of fetch can,offer_allowed _ _ _ _ _ _ safe⟩
  rw [step] at hstep
  obtain ⟨w,hw,he,hz⟩ := passed hstep good.2.2
  rw [hmask,Dispatch.sync p.run.here.mt p.run.here.pc] at he
  have allowed := good.2.2
  rw [he] at allowed
  exact ⟨u,w,hw,allowed,p.run.path.act (p.run.live p.text hp) he,hz⟩

end Lachesis.Router.Producer

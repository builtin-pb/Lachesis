import Kernels.SpeculativeTree.ChunkTrace

/-! # Full-mask synchronization in a chunk

As in Router.Producer.Meet, a warp instruction beyond the issued prefix
may use a complete dummy table. The trace keeps the actual offers. -/
namespace Lachesis.SpeculativeTree.Chunk
open Front Flow

variable {S : Launches} {t : S.Thread} {x : Batch}
  {T : LaneTrack x t} {i j pc m : Nat} {b : Regs} {rs : List (Nat × Record)}

private theorem permit (u : Told) (m pc v : Nat) (rest : List (List (Ev Location)))
    (safe : (⟨rest,[]⟩ : Record).fails = false) :
    Follows (S:=S) t.1 (Allow (S:=S) x t)
      ⟨Dispatch.rendezvous (S:=S) t m pc v u ++ rest,[]⟩ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro _ _ _ _ _ _ _ e; cases e
  · intro _ _ _ e; simp [Dispatch.rendezvous,refused] at e
  · intro _ _ _ _ _ _; exact safe
  · intro _ _ _ _ _ e; cases e
  · intro _ _ _ _ _ _ _ e; cases e

private theorem passed {s z : State} {op : Instr Reg} {v : Nat}
    {u : Told} {c : Pick} {r : Record} {rest} {post : Option State} {ok}
    (h : meetStep (S.prog.env t) s op v false u c rest post ok = some (r,z))
    (good : Allow (S:=S) x t r) :
    ∃ w, post = some w ∧
      r = ⟨syncEvs (S.prog.env t) s (op.maskAt (S.prog.env t) s) v false u ++ rest,[]⟩ ∧
      z = {w with meets := s.meets + 1}.adv := by
  obtain ⟨_,he,hz⟩ := meetStep_read h
  cases test : MeetOk s u.ins && ok
  · simp only [test,Bool.false_eq_true,↓reduceIte,Option.isSome_none] at he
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

theorem meet (p : T.Walk i j pc m b rs) (h : OfText (S.prog.env t) chunkText.line 293 0)
    {op : Instr Reg} (hp : Nat.blt pc 293 = true) (hc : chunkText.line pc = (none,op))
    (v : Nat) (post : Told → Option State) (rest : Told → List (List (Ev Location))) (ok : Told → Bool)
    (mask : (op.mask.bind ((T.state j).val (S.prog.env t))) = some full)
    (step : ∀ u c, Instr.step (S.prog.env t) (T.state j) u c op =
      meetStep (S.prog.env t) (T.state j) op v false u c (rest u) (post u) (ok u))
    (ready : (post (Dispatch.offer (T.state j) 0)).isSome)
    (passes : ok (Dispatch.offer (T.state j) 0))
    (safe : (⟨rest (Dispatch.offer (T.state j) 0),[]⟩ : Record).fails = false) :
    ∃ u w, post u = some w ∧
      T.Path i (j+1) (rs ++ [(j,⟨Dispatch.rendezvous (S:=S) t m pc v u ++ rest u,[]⟩)]) ∧
      T.state (j+1) = { w with meets := (T.state j).meets + 1 }.adv := by
  let d := Dispatch.offer (T.state j) 0
  have hmask : op.maskAt (S.prog.env t) (T.state j) = full := by
    rw [Instr.maskAt,mask]; rfl
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp ready
  have yes : (MeetOk (T.state j) d.ins && ok d) = true := by
    rw [show ok d = true from passes]
    unfold d
    rw [Dispatch.meet_offer]; rfl
  have can : Instr.step (S.prog.env t) (T.state j) d .all op =
      some (⟨Dispatch.rendezvous (S:=S) t m pc v d ++ rest d,[]⟩,
        { w with meets := (T.state j).meets + 1 }.adv) := by
    rw [step,show post d = some w from hw,meetStep_some (by rw [mask]; rfl)
      (by rw [hmask]; exact full_names _) yes,hmask,Dispatch.sync p.here.mt p.here.pc]
  have fetch := p.here.fetch h hp hc
  obtain ⟨u,c,hstep⟩ := T.took fetch ⟨_,_,_,_,can⟩
  have good := T.prefer j ⟨_,_,valid_of fetch can,permit _ _ _ _ _ safe⟩
  rw [step] at hstep
  obtain ⟨w,hw,he,hz⟩ := passed hstep good.2.2
  rw [hmask,Dispatch.sync p.here.mt p.here.pc] at he
  exact ⟨u,w,hw,p.path.act (p.live h hp) he,hz⟩

theorem barrier (p : T.Walk i j pc m b rs)
    (h : OfText (S.prog.env t) chunkText.line 293 0)
    (hp : Nat.blt pc 293 = true)
    (hc : chunkText.line pc = (none,.bar (.imm 0) (.imm 0) .sync)) :
    ∃ u, T.Walk i (j+1) (pc+1) (m+1) b (rs ++ [(j,Dispatch.barrier (S:=S) t m pc u)]) := by
  let env := S.prog.env t
  let rest (u : Told) := barEvs (env.bar 0) (0,none) 0 env.ctaSize (weight env) true
    (u.own 2) (u.own 3)
  obtain ⟨u,w,hw,path,hz⟩ := meet p h hp hc 0 (fun _ => some (T.state j))
    rest (fun u => ArgOk 0 u.ins) rfl (fun _ _ => rfl) rfl (Dispatch.arg_offer _ _) rfl
  obtain rfl := Option.some.inj hw
  refine ⟨u,path,?_⟩
  rw [hz]
  exact ⟨p.here.next.pc,congrArg (·+1) p.here.mt,p.here.kn,trivial⟩

theorem redux (p : T.Walk i j pc m b rs)
    (h : OfText (S.prog.env t) chunkText.line 293 0) {a dst mask v : Nat}
    (hp : Nat.blt pc 293 = true)
    (hc : chunkText.line pc = (none,.redux (.max 32 true) (2^31) dst (.reg a) (.reg mask)))
    (hv : b.lookup a = some v) (hm : b.lookup mask = some full) :
    ∃ u, T.Walk i (j+1) (pc+1) (m+1)
      ((dst,reduxOf (.max 32 true) (2^31) u.ins)::b)
      (rs ++ [(j,Dispatch.ballot (S:=S) t m pc (v%2^32) u)]) := by
  let post (u : Told) := some ((T.state j).set dst (reduxOf (.max 32 true) (2^31) u.ins))
  let op : Instr Reg := .redux (.max 32 true) (2^31) dst (.reg a) (.reg mask)
  have step (u c) : Instr.step (S.prog.env t) (T.state j) u c op =
      meetStep (S.prog.env t) (T.state j) op (v%2^32) false u c [] (post u) true := by
    have val : (T.state j).val (S.prog.env t) (.reg a) = some v := p.here.kn hv
    unfold op
    rw [Instr.step,val]
    rfl
  obtain ⟨u,w,hw,path,hz⟩ := meet p h hp hc (v%2^32) post
    (fun _ => []) (fun _ => true) (p.here.kn hm) step rfl rfl rfl
  obtain rfl := Option.some.inj hw
  refine ⟨u,path,?_⟩
  rw [hz]
  exact ⟨p.here.next.pc,congrArg (·+1) p.here.mt,(p.here.set _ _).kn,trivial⟩

end Lachesis.SpeculativeTree.Chunk

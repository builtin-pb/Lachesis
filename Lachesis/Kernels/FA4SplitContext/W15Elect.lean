import Kernels.FA4SplitContext.W15Make

/-! # A successful full-mask election is deterministic across visits -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow AllReduce
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m n v h b s : Nat}

/-- Only the election at PC 728 matters for assigning publications. -/
def Election (H : History c S p f a) : Prop :=
  ∀ t : S.Thread, t.1.val = 1 → t.2.2.val/32 = 15 → ∀ i m ins,
    (H.runs t)[i]? = some (refused ((S.prog.env t).meet full m) ⟨728,0⟩ ins) →
      ¬∃ e, H.X.ev e = .own t (t,i) 0 (.meet ((S.prog.env t).meet full m) ⟨728,0⟩ ins)

theorem election_stall (σ : Stall c S p f a) : Election σ.H :=
  fun _ _ _ _ _ _ => σ.accepts _ _ _

namespace Check
variable (ht : t.1.val = 1) (warp : t.2.2.val / 32 = 15) (E : Election H)
include ht warp E

set_option maxHeartbeats 1000000 in
theorem elect {r : Regs}
    (next : Proof H t n 1 m 729
      ((638,ind (Fin.ofNat 32 (f.ℓ.leader t.2.1.val 15 full) = (S.prog.env t).lane))::(637,(Fin.ofNat 32 (f.ℓ.leader t.2.1.val 15 full)).val)::r)) :
    Proof H t n 1 m 728 r := by
  intro y pc kn j Q k rec l le path
  let op : Instr Reg := .elect 637 638 (.imm full)
  let e := S.prog.env t
  let winner := Fin.ofNat 32 (f.ℓ.leader t.2.1.val 15 full)
  let after := (y.set 637 winner.val).set 638 (ind (winner = e.lane))
  have pick : e.elected full = some winner := by
    have h := Tile.chosen H ht
    rw [warp] at h
    exact h
  have line : e.code[y.pc]? = some (none,op) := by rw [pc]; exact (Tile.text H ht).code rfl
  have action (u : Told) (d : Pick) : Instr.step e y u d op =
      meetStep e y op 0 false u d [] (some after) := by
    change ((e.elected full).bind fun _ => _) = _
    rw [pick]
    rfl
  cases path with
  | here _ hi => exact .other (clear rfl line hi)
  | more _ hi hr vis rest =>
    have q := silent_step Q hr (clear rfl line hi)
    have can : Can e y op := by
      refine ⟨.all,.all,?_⟩
      rw [action]
      simp only [meetStep,show op.mask = some (.imm full) from rfl,
        show y.val e (.imm full) = some full from rfl,Option.bind_eq_bind,Option.bind_some,
        guard,show full % 2^32 = full from rfl,show full.testBit e.lane = true from Prepare.allLanes _,↓reduceIte,Option.pure_def]
      exact ⟨_,_,rfl⟩
    obtain ⟨u,d,step⟩ := took (e:=e) line rfl (Combine.Control.real hi (can.valid line rfl))
    rw [action] at step
    simp only [meetStep,show op.mask = some (.imm full) from rfl,show y.val e (.imm full) = some full from rfl,
      Option.bind_eq_bind,Option.bind_some,guard,show full % 2^32 = full from rfl,show full.testBit e.lane = true from Prepare.allLanes _,↓reduceIte,Option.pure_def,
      show full % 2^32 = full from rfl,List.append_nil,Bool.and_true,Option.some.injEq,Prod.mk.injEq] at step
    cases ready : MeetOk y u.ins
    · rw [ready] at step
      have fail := step.1.symm
      change _ = refused (e.meet full y.meets) ⟨y.pc,0⟩ u.ins at fail
      rw [pc] at fail
      exact (E t ht warp j y.meets u.ins (hr.trans (congrArg some fail))
        (vis (k:=0) (j:=0) (by rw [fail]; rfl))).elim
    simp only [ready,if_true,Option.isSome_some] at step
    rw [← step.2] at rest
    exact next (s:={after.adv with meets:=y.meets+1}) (congrArg (·+1) pc) ((kn.add 637 winner.val).add 638 (ind (winner=e.lane)))
      q (Nat.le_of_succ_le le) rest


set_option maxRecDepth 16384 in
set_option maxHeartbeats 1400000 in
theorem send (ok : Verified c v h b s) :
    Proof H t n 0 m 727 (args n v h b s) := by
  let win := Fin.ofNat 32 (f.ℓ.leader t.2.1.val 15 full) = (S.prog.env t).lane
  refine empty ht rfl rfl rfl rfl ?_
  refine elect ht warp E ?_
  refine alu ht (v:=ind (¬win)) rfl rfl rfl rfl rfl ind_not ?_
  refine branch ht (v:=ind (¬win)) rfl rfl rfl ?_ ?_
  · intro _
    refine select (b':=cycle n) ?_ ?_
    · repeat' first | exact True.intro | refine And.intro rfl ?_
    exact fun _ eq kn _ Q => consume ht eq kn (Q.omit rfl)
  intro eq
  rw [ind_eq,not_not] at eq
  refine select ?_ (publish ht eq ok (consume ht))
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Check
end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.Check.send

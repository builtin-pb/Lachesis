import Kernels.FA4SplitContext.FClassStep
import Kernels.FA4SplitContext.MapProtectWarp

/-! # Every forward record visible at a cut satisfies the mailbox classification -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i k n : Nat} {y : Ev Location}

variable {Q : Nat → Record → Prop}

structure Criterion (H : History c S p f a) (t : S.Thread) (Q : Nat → Record → Prop) : Prop where
  nil : ∀ pc, Q pc ⟨[],[]⟩
  fail : ∀ {pc r}, Q pc r → Q pc r.fail
  check : ∀ {s z : State} {r : Record} {u : Told} {v : Pick} {op : Instr Reg},
    s.pc < 5309 → Addresses s → (scheduler s.pc → t.2.2.val/32 = 15) → op = (lineAt s.pc).2 →
    Instr.step (S.prog.env t) s u v op = some (r,z) → Q s.pc r

theorem Criterion.valid (test : Criterion H t Q) (ht : t.1.val = 1) (reg : body s.pc)
    (regs : Addresses s) (cohort : scheduler s.pc → t.2.2.val/32 = 15)
    (hv : Valid (S.prog.env t) s r z) : Q s.pc r := by
  obtain ⟨lt,code,_⟩ := decoded_step H ht (.inl hv)
  have small : s.pc < 5309 := by
    simp only [body,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true] at reg
    omega
  generalize hline : lineAt s.pc = line at code
  obtain ⟨g,op⟩ := line
  unfold Valid at hv
  rw [code] at hv
  rcases post_of_step hv with ⟨_,u,v,h⟩|⟨_,rfl,_⟩
  · exact test.check small regs cohort (by rw [hline]) h
  exact test.nil _

theorem Criterion.route (test : Criterion H t Q) {b : State} (ht : t.1.val = 1)
    (pc : b.pc = 31) (kn : Knows b (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)))
    (run : Corr.Route H t i b n s) (step : Next (S.prog.env t) s r z) :
    Q s.pc r := by
  have start : body b.pc := by rw [pc]; rfl
  have reg := (syncAlong ht (syncSeed pc kn) start run).2
  have cohort : scheduler s.pc → t.2.2.val/32 = 15 := by
    simp only [scheduler,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq]
    exact fun h => (atDispatch ht run pc kn).1 h.1 h.2
  have base := fixedAlong ht (fixedSeed pc kn) start run
  obtain ⟨j,hj,stg⟩ := Stage.along ht (Stage.seed pc kn) start run
  have lt := (limits H ht).2
  have soft := SoftRegs.along ht (SoftRegs.seed pc kn) start run
  have out := Epilogue.along ht (Epilogue.seed pc kn) start run
  rcases step with hv|h
  · exact test.valid ht reg ⟨base,⟨_,hj,stg⟩,⟨_,lt,soft⟩,⟨_,lt,out⟩⟩ cohort hv
  cases h with
  | error => exact test.fail (test.nil _)
  | @unset _ _ _ _ full _ _ _ fill hv _ =>
    exact test.fail (test.valid ht (s:={s with regs:=full}) reg
      ⟨fun d hd on_ => fill _ _ (base d hd on_),
       ⟨_,hj,fun d hd on_ => fill _ _ (stg d hd on_)⟩,
       ⟨_,lt,fun d hd on_ => fill _ _ (soft d hd on_)⟩,
       ⟨_,lt,fun d hd on_ => fill _ _ (out d hd on_)⟩⟩ cohort hv)

theorem verified_route {b : State} (ht : t.1.val = 1)
    (pc : b.pc = 31) (kn : Knows b (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)))
    (run : Corr.Route H t i b n s) (step : Next (S.prog.env t) s r z) :
    Verified t s.pc r := by
  have test : Criterion H t (Verified t) := by
    refine ⟨fun _ => .nil,fun h => h.fail,?_⟩
    intro s z r u v op small regs cohort hline h
    have good := List.all_eq_true.mp all_classified _ (List.mem_range.mpr small)
    rw [← hline] at good
    exact class_step H ht regs cohort good h
  exact test.route ht pc kn run step

theorem verified (F : Frame H) (ht : t.1.val = 1) {d : H.E}
    (ev : H.X.ev d = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r) :
    ∃ pc, Verified t pc r := by
  by_cases quiet : Seed.Quiet r
  · refine ⟨0,Far.ok ⟨?_,by simp [quiet.1]⟩⟩
    intro st hst a ha l hl x j _ _ bad
    rcases quiet.2 st hst _ ha _ hl with ⟨_,_,eq⟩|⟨_,_,_,_,eq⟩ <;>
      simp [eq] at bad
  obtain ⟨b,s,z,pc,kn,run,next⟩ := inspect F ht ev hr quiet
  exact ⟨_,verified_route ht pc kn run next⟩

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.verified

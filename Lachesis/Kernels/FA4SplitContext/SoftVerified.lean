import Kernels.FA4SplitContext.SoftRoute
import Kernels.FA4SplitContext.SoftArmed
import Kernels.FA4SplitContext.FInspect

/-! # The certificate applies even when failure fills an unset register -/
namespace Lachesis.FA4SplitContext.Tile.Low
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i k n : Nat} {y : Ev Location}

theorem valid_step (H : History c S p f a) (ht : t.1.val = 1) (reg : body s.pc)
    (regs : Addresses s) (dim : Live.Known ones 0 s)
    (hv : Valid (S.prog.env t) s r z) : Route t.2.1.val s.pc r := by
  obtain ⟨lt,code,_⟩ := decoded_step H ht (.inl hv)
  have small : s.pc < 5309 := by
    simp only [body,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true] at reg
    omega
  generalize hline : lineAt s.pc = line at code
  obtain ⟨g,op⟩ := line
  unfold Valid at hv
  rw [code] at hv
  rcases post_of_step hv with ⟨_,u,v,h⟩|⟨_,rfl,_⟩
  · have good := List.all_eq_true.mp all_sites _ (List.mem_range.mpr small)
    have cr : correction s.pc → unitCredit s.pc (lineAt s.pc).2 := credits
    rw [hline] at good cr
    exact route H ht regs dim good cr h
  exact .nil

theorem verified_route {b : State} (ht : t.1.val = 1)
    (pc : b.pc = 31) (kn : Knows b (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)))
    (run : Corr.Route H t i b n s) (step : Next (S.prog.env t) s r z) :
    Route t.2.1.val s.pc r := by
  have start : body b.pc := by rw [pc]; rfl
  have reg := (syncAlong ht (syncSeed pc kn) start run).2
  have dim := one_along ht pc run
  have base := fixedAlong ht (fixedSeed pc kn) start run
  obtain ⟨j,hj,stg⟩ := Stage.along ht (Stage.seed pc kn) start run
  have lt := (limits H ht).2
  have soft := SoftRegs.along ht (SoftRegs.seed pc kn) start run
  have out := Epilogue.along ht (Epilogue.seed pc kn) start run
  rcases step with hv|h
  · exact valid_step H ht reg ⟨base,⟨_,hj,stg⟩,⟨_,lt,soft⟩,⟨_,lt,out⟩⟩ dim hv
  cases h with
  | error => exact Route.nil.failed
  | @unset _ _ _ _ full _ _ _ fill hv _ =>
    exact Route.failed (valid_step H ht (s:={s with regs:=full}) reg
      ⟨fun d hd on_ => fill _ _ (base d hd on_),
       ⟨_,hj,fun d hd on_ => fill _ _ (stg d hd on_)⟩,
       ⟨_,lt,fun d hd on_ => fill _ _ (soft d hd on_)⟩,
       ⟨_,lt,fun d hd on_ => fill _ _ (out d hd on_)⟩⟩ (fun d hd on_ => fill _ _ (dim d hd on_)) hv)

theorem verified (F : Frame H) (ht : t.1.val = 1) {d : H.E}
    (ev : H.X.ev d = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r) :
    ∃ pc, Route t.2.1.val pc r ∧ (correction pc → t.2.2.val/128=2) ∧
      (armed pc → Fenced H t i) := by
  by_cases quiet : Seed.Quiet r
  · refine ⟨0,⟨?_,by simp [quiet.1]⟩,(by intro bad; cases bad),(by intro bad; cases bad)⟩
    intro k st hs a ha _
    have hst := List.mem_of_getElem? hs
    left
    intro l hl x j _ bad
    rcases quiet.2 st hst _ ha _ hl with ⟨_,_,eq⟩|⟨_,_,_,_,eq⟩ <;>
      simp [eq] at bad
  obtain ⟨b,s,z,pc,kn,run,next⟩ := inspect F ht ev hr quiet
  refine ⟨_,verified_route ht pc kn run next,(fun hit =>
    atCorrection ht run pc kn (bounds hit).1 (bounds hit).2),?_⟩
  intro zone
  have marked := fenced ht run (by rw [pc]; intro h; contradiction) zone
  have hi : 33 ≤ i := by
    obtain ⟨_,_,_,le,_⟩ := Seed.boot F ht ev (by
      intro w hw
      cases Option.some.inj (hr.symm.trans hw)
      exact quiet)
    exact le
  rw [Nat.add_sub_of_le hi] at marked
  exact marked

end Lachesis.FA4SplitContext.Tile.Low

#print axioms Lachesis.FA4SplitContext.Tile.Low.verified

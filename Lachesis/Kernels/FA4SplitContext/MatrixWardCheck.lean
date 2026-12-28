import Kernels.FA4SplitContext.MatrixWardStep

/-! # The certificate applies even when failure fills an unset register -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.WordGuard
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i k n : Nat} {y : Ev Location}

theorem valid (H : History c S p f a) (ht : t.1.val = 1) (reg : body s.pc)
    (regs : Addresses s) (dim : Live.Known width 0 s)
    (hv : Valid (S.prog.env t) s r z) : Covered t.2.1.val r := by
  obtain ⟨lt,code,_⟩ := decoded_step H ht (.inl hv)
  have small : s.pc < 5309 := by
    simp only [body,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true] at reg
    omega
  generalize hline : lineAt s.pc = line at code
  obtain ⟨g,op⟩ := line
  unfold Valid at hv
  rw [code] at hv
  rcases post_of_step hv with ⟨_,u,v,h⟩|⟨_,rfl,_⟩
  · have good := List.all_eq_true.mp checked _ (List.mem_range.mpr small)
    rw [hline] at good
    exact route H ht regs dim (Bool.and_eq_true_iff.mp good).1 h
  exact .nil

theorem verified_route {b : State} (ht : t.1.val = 1)
    (pc : b.pc = 31) (kn : Knows b (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32)))
    (run : Corr.Route H t i b n s) (step : Next (S.prog.env t) s r z) :
    Covered t.2.1.val r := by
  have start : body b.pc := by rw [pc]; rfl
  have reg := (syncAlong ht (syncSeed pc kn) start run).2
  have dim := widthAlong ht pc run
  have base := fixedAlong ht (fixedSeed pc kn) start run
  obtain ⟨j,hj,stg⟩ := Stage.along ht (Stage.seed pc kn) start run
  have lt := (limits H ht).2
  have soft := SoftRegs.along ht (SoftRegs.seed pc kn) start run
  have out := Epilogue.along ht (Epilogue.seed pc kn) start run
  rcases step with hv|h
  · exact valid H ht reg ⟨base,⟨_,hj,stg⟩,⟨_,lt,soft⟩,⟨_,lt,out⟩⟩ dim hv
  cases h with
  | error => exact Covered.nil.fail
  | @unset _ _ _ _ full _ _ _ fill hv _ =>
    exact Covered.fail (valid H ht (s:={s with regs:=full}) reg
      ⟨fun d hd on_ => fill _ _ (base d hd on_),
       ⟨_,hj,fun d hd on_ => fill _ _ (stg d hd on_)⟩,
       ⟨_,lt,fun d hd on_ => fill _ _ (soft d hd on_)⟩,
       ⟨_,lt,fun d hd on_ => fill _ _ (out d hd on_)⟩⟩ (fun d hd on_ => fill _ _ (dim d hd on_)) hv)

theorem verified (F : Frame H) (ht : t.1.val = 1) {d : H.E}
    (ev : H.X.ev d = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r) :
    Covered t.2.1.val r := by
  by_cases quiet : Seed.Quiet r
  · refine ⟨?_,by simp [quiet.1]⟩
    intro st hst a ha _
    left
    intro l hl x j _ bad
    rcases quiet.2 st hst _ ha _ hl with ⟨_,_,eq⟩|⟨_,_,_,_,eq⟩ <;>
      simp [eq] at bad
  obtain ⟨b,s,z,pc,kn,run,next⟩ := inspect F ht ev hr quiet
  exact verified_route ht pc kn run next

end Lachesis.FA4SplitContext.Tile.Matrix.WordGuard

#print axioms Lachesis.FA4SplitContext.Tile.Matrix.WordGuard.verified

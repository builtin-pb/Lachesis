import Kernels.FA4SplitContext.W15Toggle
import Kernels.FA4SplitContext.FVisitParity
import Kernels.FA4SplitContext.FAddress
import Kernels.FA4SplitContext.FClass
import Kernels.FA4SplitContext.TileWait

/-! # Exact shapes at all ten consumer sites -/
namespace Lachesis.FA4SplitContext.Tile.Visit
open Front Flow
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {n pc : Nat}

noncomputable def checkWait (pc v : Nat) : Bool :=
  match lineAt pc with
  | (none,.waitLoop .acquire .cta x d .parity p [] y false (some (.imm 10000000))) =>
    Nat.beq x y && atFixed pc d 3392 &&
      decide (opd 0 (Live.bank bits pc (bit pc v)) p = some v)
  | _ => false

noncomputable def checkGive (pc : Nat) : Bool :=
  match lineAt pc with
  | (none,.arrive (.strong (.relaxed,.release) .cta) (.sp .shared) _ d count tx) =>
    atFixed pc d 3400 && atFixed pc count 1 && atFixed pc tx 0
  | _ => false

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 65536 in
private theorem waits :
    first.all (fun pc => (List.range 2).all (checkWait pc)) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 65536 in
theorem give_sites : last.all checkGive = true := by decide +kernel

variable (H : History c S p f a) (ht : t.1.val = 1)
  (base : Live.Known fixed 0 s) (step : Next (S.prog.env t) s r z)
include H ht base step

theorem heard (k : Live.Known bits (bit s.pc n) s) (here : first.contains s.pc) :
    (observe s.pc (shared t.2.1.val 2368 8) ((n+1)%2 == 0)).shape 0 r := by
  have cert := List.all_eq_true.mp (List.all_eq_true.mp waits s.pc (by simpa using here))
    (n%2) (List.mem_range.mpr (by omega))
  obtain ⟨_,code,_⟩ := decoded_step H ht step
  have b : bit s.pc (n%2) = bit s.pc n := by unfold bit; split <;> omega
  unfold checkWait at cert
  split at cert
  · rename_i x d p' y eq
    rw [eq] at code
    simp only [Bool.and_eq_true,atFixed,Nat.beq_eq,decide_eq_true_eq,b] at cert
    obtain ⟨⟨rfl,ha⟩,hv⟩ := cert
    let e := S.prog.env t
    let i : Instr Reg := .waitLoop .acquire .cta x d .parity p' [] x false (some (.imm 10000000))
    let odd := Phase.odd .parity (n%2)
    let bytes := shared t.2.1.val 2368 8
    have hit (u : Told) (v : Pick) :
        Instr.step e s u v i =
          some (⟨[[.acc ⟨bytes,.read (.strong .relaxed .cta) (.test (.parity odd)) (u.own 0)⟩],
            [.acc ⟨bytes,.read (.strong .acquire .cta) (.wait (.parity odd)) (u.own 1)⟩]],[]⟩,
              (s.set x 1).adv) := by
      have done : (Exits e x false (s.set x 1) && (some (s.set x 0)).any (!Exits e x false ·)) = true := by
        simp [Exits,Guard.eval,TState.val,TState.set]
      have addr : s.val e d = some 3392 := base.knows.opd (text H ht) ha
      have value : s.val e p' = some (n%2) := k.knows.opd (text H ht) hv
      have mem : e.mbar (.sp .shared) 3392 = some bytes := (mail H ht).full
      change ((s.val e d).bind fun A => (e.mbar (.sp .shared) A).bind fun ls =>
        (guard ((Exits e x false (s.set x 1) && (some (s.set x 0)).any (!Exits e x false ·)) = true) :
          Option Unit).bind fun _ => (s.val e p').bind fun B =>
          some ((⟨[[.acc ⟨ls,.read (.strong .relaxed .cta) (.test (.parity (Phase.odd .parity B))) (u.own 0)⟩],
            [.acc ⟨ls,.read (.strong .acquire .cta) (.wait (.parity (Phase.odd .parity B))) (u.own 1)⟩]],[]⟩ :
              StepOut Location), (s.set x 1).adv)) = _
      rw [addr,Option.bind_some,mem,Option.bind_some,done,value]
      rfl
    have can : Can e s i := ⟨.all,.all,_,_,hit _ _⟩
    obtain ⟨u,v,h⟩ := took code rfl (Combine.Control.real step (can.valid code rfl))
    rw [hit] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [← W15.Check.full_bit]
    exact ⟨_,_,rfl⟩
  contradiction
end Lachesis.FA4SplitContext.Tile.Visit

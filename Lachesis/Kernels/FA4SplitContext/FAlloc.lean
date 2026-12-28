import Kernels.FA4SplitContext.FAway
import Proofs.Kit.Warp.Transfer

/-! # Allocator announcement and MMA commit destinations -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Warp
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick} {addr al n : Nat}
  {d k : Src Reg} {w : Win} {e : Env Reg Location} {keep : Nat → Bool}

private theorem sameBytes (win : w = .sp .shared ∨ w = .cluster) (clear : ∀ b, addr ≤ b → b < addr+n → keep b)
    (pos : 0 < n) :
    (restrict keep e).bytes w al n addr = e.bytes w al n addr := by
  have same (a b : Nat) (bound : addr ≤ b ∧ b < addr+n) :
      (restrict keep e).locate w a b = e.locate w a b := by
    have ok := clear _ bound.1 bound.2
    rcases win with rfl|rfl <;> simp [restrict,ok]
  unfold Env.bytes
  rw [same al addr (by omega)]
  congr 1
  funext x
  exact mapM_congr' fun j hj => same _ _ (by have := List.mem_range.mp hj; omega)

private theorem value (s : State) (d : Src Reg) : s.val (restrict keep e) d = s.val e d := by
  cases d <;> rfl

variable (H : History c S p f a) (ht : t.1.val = 1)
include H ht

theorem restrict_alloc (ha : s.val (S.prog.env t) d = some addr) (out : ∀ b, addr ≤ b → b < addr+4 → keep b)
    (step : Instr.step (S.prog.env t) s u v (.alloc d k) = some (r,z)) : Only keep r := by
  refine restrict_step H ht (s:=s) (z:=z) (i:=.alloc d k) (u:=u) (v:=v) ?_
  rw [← step]
  have one : (S.prog.env t).sides = some [.own] := by
    simp [Env.sides,(plain H ht).1]
  have both : (restrict keep (S.prog.env t)).sides = some [.own] := by
    unfold Env.sides
    rw [show (restrict keep (S.prog.env t)).pair = none from (plain H ht).1]
  simp only [Instr.step,one,both,value,ha,Option.bind_eq_bind,Option.bind_some,
    sameBytes (w:=.sp .shared) (.inl rfl) out (by decide)]
  rfl

theorem alloc_far (ha : s.val (S.prog.env t) d = some addr) (out : outside addr 4)
    (step : Instr.step (S.prog.env t) s u v (.alloc d k) = some (r,z)) : Far r := by
  refine Only.far (restrict_alloc H ht ha ?_ step)
  intro b lb ub
  simp only [outside,nonmail,Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq] at out ⊢
  omega

theorem commit_far (ha : s.val (S.prog.env t) d = some addr) (out : outside addr 8)
    (step : Instr.step (S.prog.env t) s u v (.commit d none) = some (r,z)) : Far r := by
  simp only [Instr.step,ha,Option.mapM_none,Env.dests,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,us,hu,rfl,_⟩ := step
  refine ⟨?_,?_⟩
  · intro st hs b hb
    obtain rfl := List.mem_singleton.mp hs
    simp at hb
  intro bs hbs b hb
  obtain ⟨d,hd,read⟩ := mapM_mem hu _ hbs
  obtain rfl := List.mem_singleton.mp hd
  simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at read
  obtain ⟨fp,hf,rfl⟩ := read
  obtain rfl := List.mem_singleton.mp hb
  exact away_bytes H ht (.inr rfl) hf out

end Lachesis.FA4SplitContext.Tile

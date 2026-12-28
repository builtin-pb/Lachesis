import Kernels.FA4SplitContext.MatrixGuarded
import Kernels.FA4SplitContext.MatrixAddress
import Kernels.FA4SplitContext.MatrixFire
import Kernels.FA4SplitContext.MatrixCountdown

/-! # The inputs of every meeting between a load and its wait -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Prepare Combine.Control
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {pc : Nat}
  {ds : List Reg} {src : Src Reg} {op : Instr Reg}

structure Equipped (t : S.Thread) (s : State) : Prop where
  addr : Address t.2.2.val s
  data : Assigned (wants s.pc) s
  gates : Guarded s
  bars : Live.Known syncRegs (t.2.2.val/32) s

theorem Equipped.init (pc : s.pc = 31)
    (kn : Knows s (baseRegs c t.2.2.val t.2.1.val (t.2.2.val/32))) :
    Equipped t s := by
  refine ⟨addressSeed pc kn,given pc kn,?_,syncSeed pc kn⟩
  constructor <;> rw [pc] <;> intro bad
  · exact (bad rfl).elim
  contradiction

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

theorem Equipped.next (k : Equipped t s) (b : body s.pc)
    (step : Next (S.prog.env t) s r z) : Equipped t z := by
  have hi := Gate.limit b H ht step
  have lo : 31 ≤ s.pc := by
    simp only [body,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at b
    omega
  have top := (limits H ht).2
  refine ⟨k.addr.step H ht b step,provision k.data H ht lo hi step ?_,
    k.gates.move k.data H ht hi step,
    Live.propagate H ht syncClosed (syncBirth (by omega)) b k.bars step⟩
  intro ds d line
  have hot := (routing hi).1
  rw [line] at hot
  have on_ : running s.pc := (Bool.and_eq_true_iff.mp (show
      (running s.pc && (Nat.beq (Gate.region s.pc) 7 || Nat.beq (Gate.region s.pc) 10)) = true
      from hot)).1
  have code := (decoded_step H ht step).2.1
  rw [line] at code
  obtain ⟨_,room,addr⟩ := k.addr.fits H ht on_ (n:=ds.length) (.inl ⟨ds,line,rfl⟩)
  exact real step ((read_can ht room addr).valid code rfl)

theorem Equipped.issue (k : Equipped t s)
    (step : Next (S.prog.env t) s r z) (b : running s.pc)
    (site : laneOp s.pc (lineAt s.pc)) :
    Valid (S.prog.env t) s r z ∧ (lineAt s.pc).1 = none := by
  have code := (decoded_step H ht step).2.1
  unfold laneOp at site
  split at site
  · rename_i ds d line
    rw [line] at code ⊢
    obtain ⟨_,room,addr⟩ := k.addr.fits H ht b (n:=ds.length) (.inl ⟨ds,line,rfl⟩)
    exact ⟨real step ((read_can ht room addr).valid code rfl),rfl⟩
  · rename_i d xs line
    have bound := hot_bound b
    have lo : 31 ≤ s.pc := by
      simp only [running,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at b
      omega
    have chk := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_feeds _
      (List.mem_range'_1.mpr ⟨lo,by omega⟩))).2
    change (match (lineAt s.pc).2 with
      | .tcSt _ _ _ _ _ ys => !running s.pc || argsPresent (wants s.pc) ys
      | _ => true) = true at chk
    rw [line] at code chk ⊢
    have words := (Bool.or_eq_true_iff.mp (show
        (!running s.pc || argsPresent (wants s.pc) xs) = true from chk)).resolve_left
      (by simp [b])
    obtain ⟨_,room,addr⟩ := k.addr.fits H ht b (n:=xs.length) (.inr ⟨xs,line,rfl⟩)
    exact ⟨real step ((write_can ht room addr (available k.data words)).valid code rfl),rfl⟩
  · rename_i line
    rw [line] at code ⊢
    simp only [Bool.or_eq_true,Nat.beq_eq] at site
    have use : s.regs 1845 = some (t.2.2.val/32%4 + if 3 < t.2.2.val/32 then 7 else 3) := by
      apply k.bars ⟨1845,2364,3315,fun w => w%4 + if 3 < w then 7 else 3⟩
        (by simp [syncRegs])
      rcases site with eq|eq <;> rw [eq] <;> rfl
    have can := arrive_can (S.prog.env t) s (src:=.reg 1845)
      (x:=t.2.2.val/32%4 + if 3 < t.2.2.val/32 then 7 else 3) (by split <;> omega) use
    exact ⟨real step (can.valid code rfl),rfl⟩
  contradiction

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Equipped.issue


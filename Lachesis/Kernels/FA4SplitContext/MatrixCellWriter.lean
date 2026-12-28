import Kernels.FA4SplitContext.MatrixCellGraph
import Proofs.Kit.Cut

/-! # A cell can acquire the unheld state only at the beginning or on release -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k x row col : Nat} {w : H.E} {y : Ev Location}

def FreeAt (H : History c S p f a) (x : Nat) (w : H.E) :=
  ∃ (t : S.Thread) (i k : Nat) (b : Access Location Empty .thread) (s : State),
    t.1.val = 1 ∧ t.2.1.val = x ∧ Track H t i s ∧ s.pc = 2162 ∧
    H.X.ev w = .own t (t,i) k (.acc b) ∧ Drop b.op

theorem own_cell (F : Frame H) {q}
    (ev : H.X.ev w = .own t q k y) (wr : H.X.Writes w)
    (hit : H.X.In w (some 1,.cell x row col)) :
    CellList (H.X.fp w) ∧ H.X.Reads w ∧
    ((∃ b n, H.X.wv w = ((Upd.alloc b n).eval (H.X.rv w)).getD (H.X.rv w)) ∨
     (FreeAt H x w ∧ ∃ s d n, H.X.wv w = ((Upd.dealloc s d n).eval (H.X.rv w)).getD (H.X.rv w))) := by
  have ht := (Option.some.inj (H.owner ev hit)).symm
  obtain ⟨i,m,rfl,own⟩ := H.own ev
  obtain ⟨r,hr,at_⟩ := Option.bind_eq_some_iff.mp own
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨b,rfl⟩ : ∃ b, y = .acc b := by cases y <;> simp [Writes,acc?,ev] at wr ⊢
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.cell x row col) := inferInstance
  rw [In,fp_own ev] at hit
  have raw := lone.mem.mp hit
  have hs' := List.mem_of_getElem? hs
  have hj' := List.mem_of_getElem? hj
  have noisy : ¬Seed.Quiet r := by
    intro quiet
    rcases quiet.2 st hs' _ hj' _ raw with ⟨_,_,eq⟩|⟨_,_,_,_,eq⟩ <;> cases eq
  obtain ⟨s,z,position,next⟩ := track F ht ev hr noisy
  have org := origin H ht (Gate.limit position.gate.body H ht next) next
  obtain ⟨ls,op⟩ := org.own _ hs' b hj' _ _ _ raw
  refine ⟨?_,?_⟩
  · rw [fp_own ev]
    intro l hl
    obtain ⟨l,here,rfl⟩ := List.mem_map.mp hl
    obtain ⟨x,i,j,rfl⟩ := ls _ here
    exact ⟨x,i,j,rfl⟩
  obtain ⟨fp,op'⟩ := b
  rcases op with ⟨b,n,v,hb⟩|⟨⟨side,d,n,v,hb⟩,cta,pc⟩
  · cases hb
    exact ⟨by rw [Exec.Reads,acc?,ev]; rfl,.inl ⟨b,n,by rw [wv,rv,acc?,ev]; rfl⟩⟩
  cases hb
  exact ⟨by rw [Exec.Reads,acc?,ev]; rfl,
    .inr ⟨⟨_,_,_,_,_,ht,cta,position,pc,ev,_,_,_,_,rfl⟩,side,d,n,by rw [wv,rv,acc?,ev]; rfl⟩⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor

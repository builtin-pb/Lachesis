import Kernels.FA4SplitContext.MatrixProgressChunk
import Kernels.FA4SplitContext.CorrHandshakeQuiet

/-! # Correction actions with no outstanding CTA-level dependency -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}
open Corr.Fix
namespace Local
variable {e : Env Reg Location} {pc w b h v z addr : Nat} {l : Location}
  {a d₁ d₂ d₃ : List Location}

theorem load : Local e (read pc a v) :=
  quiet rfl (by rintro _ _ ⟨_,rfl⟩ t h; simp at h;subst t;intro no;cases no)

theorem twin : Local e (twins pc a d₁ v w) :=
  quiet rfl (by rintro _ _ ⟨_,_,rfl⟩ t h; simp at h; rcases h with rfl|rfl <;> intro no <;> cases no)

theorem endStep : Local e Tile.leave := quiet rfl (by rintro _ _ rfl; simp)
theorem fence {op} : Local e (Tile.fenceAt pc op) := quiet rfl (by rintro _ _ rfl; simp)

theorem arrive : Local e (Tile.release pc a n) :=
  quiet rfl (by rintro _ _ ⟨_,rfl⟩ t h; simp at h;subst t;intro no;cases no)

theorem wg : Local e (Tile.adjust e pc l) := one .adjust rfl
theorem meeting {g} : Local e (exchange e pc g) := one .meeting rfl
theorem bar {id} : Local e (Prepare.named e pc id n false) := one .named rfl
theorem tcDone {store} : Local e (tensorWait e pc store) := one .tcWait rfl
theorem tc {vec} : Local e (Prepare.tcRead e pc addr a vec) := one .tcRead rfl

theorem scaled {vec} : Local e (rescaled e pc addr a vec v) := by
  apply one _ rfl
  apply Pulse.one rfl
  rintro m r ⟨_,_,s,u,_,rfl,h⟩
  exact Soft.Joint.operands rfl h

theorem quad : Local e (read4 pc a d₁ d₂ d₃ b w v z) := by
  apply quiet rfl
  rintro _ _ ⟨_,_,_,_,rfl⟩ y hy
  simp at hy
  rcases hy with rfl|rfl|rfl|rfl <;> intro no <;> cases no

theorem pair : Local e (pairOut pc a d₁ v w) := by
  apply quiet rfl
  rintro _ _ rfl y hy
  simp at hy
  rcases hy with rfl|rfl <;> intro no <;> cases no

theorem single {allow} : Local e (Combine.store pc a allow) := by
  apply quiet rfl
  rintro _ _ ⟨_,_,rfl⟩ y hy
  simp at hy
  subst y
  intro no
  cases no

theorem four {fs allow} : Local e (write4 pc fs allow) := by
  apply quiet rfl
  rintro _ _ ⟨_,_,rfl⟩ y hy
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hy
  obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp hy
  cases Ev.acc.inj eq
  intro no
  cases no

end Local
end Lachesis.FA4SplitContext.Tile.Matrix.Progress

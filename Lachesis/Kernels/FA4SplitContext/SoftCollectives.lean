import Kernels.FA4SplitContext.SoftJoint
import Kernels.FA4SplitContext.SoftWrite

/-! # The warp and CTA instructions in the softmax scripts -/
namespace Lachesis.FA4SplitContext.Soft.Pulse
open Front Flow Prepare
open Dispatch (Location Record)
variable {e : Env Reg Location} {pc a n : Nat} {l : Location}
  {x y : List Location} {v w : Nat}

theorem load : Pulse e (read pc x v) :=
  quiet rfl (by rintro _ _ ⟨_,rfl⟩ a h; simp at h; subst a; intro no; cases no)

theorem twin : Pulse e (twins pc x y v w) :=
  quiet rfl (by rintro _ _ ⟨_,_,rfl⟩ a h; simp at h; rcases h with rfl|rfl <;> intro no <;> cases no)

theorem scalarStore {A q} : Pulse e (scalar pc x A q) :=
  quiet rfl (by rintro _ _ ⟨_,_,_,rfl⟩ a h; simp at h; subst a; intro no; cases no)

theorem endStep : Pulse e Tile.leave :=
  quiet rfl (by rintro _ _ rfl; simp)

theorem fence {op} : Pulse e (Tile.fenceAt pc op) :=
  quiet rfl (by rintro _ _ rfl; simp)

theorem arrive : Pulse e (Tile.release pc x n) :=
  quiet rfl (by rintro _ _ ⟨_,rfl⟩ a h; simp at h; subst a; intro no; cases no)

theorem meeting {g} : Pulse e (exchange e pc g) := by
  apply one rfl
  rintro _ _ ⟨s,u,_,rfl,rfl|⟨rfl,_⟩|⟨rfl,_⟩⟩
  · exact .posted rfl
  · apply Joint.sync rfl
    rintro (_|k) st h b hb <;> cases h <;> cases List.mem_singleton.mp hb
  exact Joint.refused (u:=u)

theorem adjust : Pulse e (Tile.adjust e pc l) := by
  apply one rfl
  rintro _ _ ⟨s,u,_,rfl,rfl|⟨rfl,_⟩⟩
  · apply Joint.sync rfl
    rintro (_|k) st h b hb block <;> cases h <;> cases List.mem_singleton.mp hb
    cases block
  exact Joint.refused (u:=u)

theorem warp : Pulse e (Tile.warpSync e pc) := by
  apply one rfl
  rintro _ _ ⟨s,u,_,rfl,rfl|⟨rfl,_⟩⟩
  · exact .posted rfl
  exact Joint.refused (u:=u)

theorem tcWait {store} : Pulse e (tensorWait e pc store) := by
  apply one rfl
  rintro _ _ ⟨s,u,_,rfl,rfl|⟨rfl,_⟩⟩
  · apply Joint.sync rfl
    rintro (_|k) st h b hb <;> cases h <;> cases List.mem_singleton.mp hb
  exact Joint.refused (u:=u)

theorem tcRead {data} : Pulse e (Prepare.tcRead e pc a x data) := by
  apply one rfl
  rintro _ _ ⟨s,u,_,rfl,h⟩
  exact Joint.operands rfl h

theorem tcWrite {data} : Pulse e (part e pc a x data) := by
  apply one rfl
  rintro _ _ ⟨_,_,s,u,_,rfl,h⟩
  exact Joint.operands rfl h

theorem named {id} : Pulse e (Prepare.named e pc id n false) := by
  apply one rfl
  rintro _ _ ⟨s,u,_,rfl,rfl|⟨rfl,_⟩⟩
  · apply Joint.sync rfl
    rintro (_|k) st h b hb block <;> cases h <;> cases List.mem_singleton.mp hb
    cases block
  exact Joint.refused (u:=u)

theorem opening : Pulse e (Prepare.named e 2167 2 416 true) := by
  apply one rfl
  rintro _ _ ⟨s,u,_,rfl,rfl|⟨rfl,_⟩⟩
  · apply Joint.sync rfl
    rintro (_|_|k) st h b hb block <;> cases h <;> cases List.mem_singleton.mp hb
    · cases block
    exact .group rfl
  exact Joint.refused (u:=u)

end Lachesis.FA4SplitContext.Soft.Pulse

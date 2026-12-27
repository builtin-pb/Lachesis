import Kernels.AllReduce.TransferClass
import Kernels.AllReduce.SharedCells

/-! # Coverage for tensor safety and shared-row safety -/

namespace Lachesis.AllReduce.History.Transfers
open Front Exec Control.NormTransfers
variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {B : Buffers A}
    {e : H.E} {l : Location} (T : Transfers B)

private theorem reads (h : H.X.Reads e) (hl : TransferByte l) (hit : H.X.In e l) :
    (∃ j r x o n, H.TensorRead j r x o n e) ∨ ∃ t g d, T.Load t g d e := by
  cases T.classify (.inl h) h.not_init hl hit with
  | tensorRead b => exact .inl ⟨_,_,_,_,_,b⟩
  | load b => exact .inr ⟨_,_,_,b⟩
  | tensorStore b =>
    obtain ⟨_,_,_,_,_,_,ev⟩ := b
    simp [Exec.Reads,acc?,ev,Op.mapR,Op.reads] at h
  | sum b =>
    obtain ⟨_,_,ev⟩ := b
    simp [Exec.Reads,acc?,ev,Op.mapR,Op.reads] at h
  | copy b =>
    obtain ⟨_,_,_,_,ev⟩ := b
    simp [Exec.Reads,acc?,ev,Op.reads] at h

private theorem writes (h : H.X.Writes e) (no : ¬H.X.IsInit e) (hl : TransferByte l)
    (hit : H.X.In e l) : (∃ j r x i, T.Store j r x i e) ∨
      (∃ t d, T.Sum t d e) ∨ ∃ t g i f, T.Copy t g i f e := by
  cases T.classify (.inr h) no hl hit with
  | tensorRead b =>
    cases b with
    | shard _ _ _ _ ev => simp [Writes,acc?,ev,Op.mapR,Op.writes] at h
    | copy _ _ _ _ _ ev => simp [Writes,acc?,ev,Op.writes] at h
  | load b =>
    obtain ⟨_,_,_,ev⟩ := b
    simp [Writes,acc?,ev,Op.mapR,Op.writes] at h
  | tensorStore b => exact .inl ⟨_,_,_,_,b⟩
  | sum b => exact .inr (.inl ⟨_,_,b⟩)
  | copy b => exact .inr (.inr ⟨_,_,_,_,b⟩)

def tensors : H.Tensors where
  released := A.released
  store := T.Store
  stores := by
    rintro j r x i e ⟨hr,hw,t,hn,ht,he,ev⟩
    exact ⟨hr,hw,t,_,_,_,ht,he,ev⟩
  once := T.store_once
  writes := by
    intro m b e hm h no hit
    rcases T.writes h no (.tensor hm) hit with ht|⟨_,_,_,_,ev⟩|⟨_,_,_,_,_,_,_,_,ev⟩
    · exact ht
    · rw [In,(fp_own ev).trans sharedBytes.mapped] at hit
      simp [byte,sharedBytes] at hit
    · rw [In,fp_unit ev,target,sharedBytes.mapped] at hit
      simp [byte,sharedBytes] at hit
  reads := by
    intro m b e hm h hit
    rcases T.reads h (.tensor hm) hit with ht|⟨_,_,_,_,_,_,ev⟩
    · exact ht
    · rw [In,(fp_own ev).trans sharedBytes.mapped] at hit
      simp [byte,sharedBytes] at hit
  done := by
    intro j r t e q k hr idx he x hw d hd
    have hn : 8 ≤ t.1.val%16 := by unfold AllReduce.norm at idx; omega
    obtain ⟨a,store,_⟩ := T.done hr idx he hw hd hn
    exact ⟨a,store⟩

def dynamic : H.DynamicRows where
  tensors := T.tensors
  sum := T.Sum
  copy := T.Copy
  load := T.Load
  sums := by
    rintro t d a ⟨hd,hn,ev⟩
    exact ⟨hn,hd,_,_,_,ev⟩
  copies := by
    intro t g i f a b
    have hr := T.origin_read b
    obtain ⟨hg,hn,ei,_,ea⟩ := b
    exact ⟨hn,hg,⟨_,_,ei⟩,hr,ea⟩
  loads := by
    rintro t g d e ⟨hg,hd,hn,ev⟩
    exact ⟨hn,hg,hd,_,_,_,ev⟩
  sum_once := T.sum_once
  copy_once := T.copy_once
  writes := by
    intro κ p o e h no hit
    rcases T.writes h no .shared hit with ⟨_,_,_,_,store⟩|b
    · rw [In,(T.tensors.facts store).2.1.fp] at hit
      simp [globalBytes] at hit
    · exact b
  reads := by
    intro κ p o e h hit
    rcases T.reads h .shared hit with ⟨_,_,_,_,_,b⟩|b
    · rw [In,b.facts.2.2.fp] at hit
      simp [globalBytes] at hit
    · exact b
  stored := T.stored
  waited := T.waited

end Lachesis.AllReduce.History.Transfers
#print axioms Lachesis.AllReduce.History.Transfers.dynamic

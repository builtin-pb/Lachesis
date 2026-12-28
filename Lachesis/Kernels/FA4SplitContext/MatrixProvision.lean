import Kernels.FA4SplitContext.MatrixReturned
import Kernels.FA4SplitContext.MatrixWants

/-! # A store never misses its meeting for lack of a data word -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Prepare Combine.Control
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {pc : Nat}
  {ds : List Reg} {src : Src Reg} {op : Instr Reg}


variable {e : Env Reg Location} {D : List Reg}

theorem available (k : Assigned D s) {xs : List (Src Reg)} (chk : argsPresent D xs) :
    ∀ a ∈ xs, ∃ v, s.val e a = some v := by
  intro a mem
  have h := List.all_eq_true.mp chk a mem
  cases a with
  | reg d => exact k d (List.contains_iff_mem.mp h)
  | disp d w n =>
    obtain ⟨v,hv⟩ := k d (List.contains_iff_mem.mp h)
    simp [TState.val,hv]
  | imm | shared => exact ⟨_,rfl⟩

theorem created (k : Assigned D s)
    (chk : creates D op)
    (code : e.code[s.pc]? = some (none,op)) (step : Next e s r z)
    (valid : ∀ ds a, op = .tcLd .s32x32b false ds a 0 0 → Valid e s r z) :
    Assigned op.dsts z := by
  unfold creates at chk
  split at chk
  · exact load_set code (valid _ _ rfl)
  · obtain ⟨_,ok⟩ := available (e:=e) k chk _ (.head _)
    exact unpack_set code ok step
  · obtain ⟨_,ok⟩ := k 37 (List.contains_iff_mem.mp chk)
    exact mailbox_set code ok step
  cases eq : Combine.Control.operands op with
  | none => rw [eq] at chk; contradiction
  | some xs =>
    rw [eq] at chk
    exact assigned eq (available k chk) code step

theorem provision (k : Assigned (wants s.pc) s) (H : History c S p f a) (ht : t.1.val=1)
    (lo : 31 ≤ s.pc) (hi : s.pc < 5309) (step : Next (S.prog.env t) s r z)
    (valid : ∀ ds a, lineAt s.pc = (none,.tcLd .s32x32b false ds a 0 0) →
      Valid (S.prog.env t) s r z) :
    Assigned (wants z.pc) z := by
  have chk := List.all_eq_true.mp all_feeds _ (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  obtain ⟨_,code,edge,frame⟩ := decoded_step H ht step
  unfold feeds at chk
  obtain ⟨g,op,line⟩ : ∃ g op, lineAt s.pc = (g,op) := ⟨_,_,rfl⟩
  rw [line] at chk code edge frame
  intro d hd
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp chk).1 _ edge) d hd
  unfold flows at h
  split at h
  · rename_i dest
    obtain ⟨guard,yes⟩ := Bool.and_eq_true_iff.mp h
    obtain rfl := Option.isNone_iff_eq_none.mp guard
    exact created k yes code step (fun _ _ eq => valid _ _ (eq ▸ line))
      d (List.contains_iff_mem.mp dest)
  rename_i clean
  rw [frame d (fun bad => clean (List.contains_iff_mem.mpr bad))]
  exact k d (List.contains_iff_mem.mp h)

theorem given {tid x : Nat} (pc : s.pc = 31) (kn : Knows s (baseRegs c tid x (tid/32))) :
    Assigned (wants s.pc) s := by
  rw [pc]
  intro d hd
  change d ∈ [0,29,37,1,2,33,34] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨tid,kn rfl⟩
  · exact ⟨c.base .cuK,kn rfl⟩
  · exact ⟨1024,kn rfl⟩
  · exact ⟨x,kn rfl⟩
  · exact ⟨tid%32,kn rfl⟩
  · exact ⟨c.base .cuQ,kn rfl⟩
  exact ⟨c.base .counts,kn rfl⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.provision


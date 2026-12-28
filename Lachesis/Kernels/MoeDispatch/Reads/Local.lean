import Kernels.MoeDispatch.Reads.Reader

/-! # The local launch reads

Both count readers divide a valid packed index by the current
stride. The expert consumes the live prefix of that layout including
its padding. The staging copy only runs on the indirect path. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends)
    {t : S.Thread} {m b i k : Nat} {e : H.E}
    (rd : H.X.Reads e) (hit : H.X.In e (byte m b))
include rd hit

theorem prepare_load (hk : t.1.val/8%6=0) (act : Prepare.Access H t i k e) :
    D.Load m b e (Area.atByte C.capacity m b) := by
  have hr : t.1.val%8 < 8 := by omega
  have idx : t.1.val=Dispatch.launch (t.1.val/48) 0 (t.1.val%8) := by unfold Dispatch.launch; omega
  cases act with
  | previous pa p zero pos _ past ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    rw [Nat.zero_add,Area.at_clock hr hy]
    subst i
    rw [zero] at p
    exact .phase hr hy fun U cov => prepare_first U cov hr idx zero pa p past ev
  | phase pa p pos _ past ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    rw [Nat.zero_add,Area.at_clock hr hy]
    exact .phase hr hy fun U cov => prepare_second U cov hr idx pa p past ev (by omega)
  | _ => rename_i ev; simp [Reads,acc?,ev,Op.reads] at rd

theorem sanitize_load (hk : t.1.val/8%6=2) (act : Sanitize.Access H t i k e) :
    D.Load m b e (Area.atByte C.capacity m b) := by
  have hr : t.1.val%8 < 8 := by omega
  have keep := act
  cases act with
  | phase pa p live pos _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    rw [Nat.zero_add,Area.at_clock hr hy]
    have waited := Exchange.past pa ev (by unfold Site.sanitizeGrid; omega) (p.grid live)
    exact .phase hr hy fun _ _ => ⟨t,_,_,_,ev,rfl,waited,by omega⟩
  | count _ _ live _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    have pos := (H.contract.valid.step _ (H.contract.bound t.1)).1
    have hq := (Nat.div_lt_iff_lt_mul (by omega : 0 < C.slots (t.1.val/48))).mpr live
    rw [Area.at_count hr hq hy]
    exact .count rfl hq hy rfl (.inl ⟨hk,keep⟩)
  | clear => rename_i ev; simp [Reads,acc?,ev,Op.reads] at rd

theorem expert_load (hk : t.1.val/8%6=3) (g : H.Global t i k e) (act : Expert.Access H t i k e) :
    D.Load m b e (Area.atByte C.capacity m b) := by
  have hr : t.1.val%8 < 8 := by omega
  have keep := act
  cases act with
  | input _ _ active w hw _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    have cap := (H.contract.valid.step _ (H.contract.bound t.1)).2.1
    rw [show widths.sum = 7456 from rfl] at active
    rw [Area.at_payload hr (by omega) (by rw [At.payload_end]; omega)]
    exact .payload hk rfl (by omega) (by rw [At.payload_end]; omega) g keep
  | source _ _ _ _ _ _ ev =>
    have name : (C.tensors (t.1.val/48) (t.1.val%8) (t.1.val/8%6))[0]? = some 4 := by
      cases h : C.direct (t.1.val/48) (t.1.val%8) <;> simp [Calls.tensors,h,hk]
    obtain ⟨rfl,_,_,_⟩ := H.at_tensor ev name hit
    rw [Area.private_at _ _ _ (by decide : 4 < 7)]
    exact .input (H.contract.bound t.1) hr (by decide) rfl
  | send => rename_i ev; simp [Reads,acc?,ev,Op.reads] at rd

theorem stage_load (hk : t.1.val/8%6=4) (g : H.Global t i k e) (act : Stage.Access H t i k e) :
    D.Load m b e (Area.atByte C.capacity m b) := by
  have hr : t.1.val%8 < 8 := by omega
  obtain ⟨hx,hu⟩ := H.stage_dims t hk
  have pos := (H.contract.valid.step _ (H.contract.bound t.1)).1
  have keep := act
  cases act with
  | phase _ _ _ _ past ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    rw [Nat.zero_add,Area.at_clock hr hy]
    exact .phase hr hy fun _ _ => ⟨t,_,_,_,ev,rfl,past,by omega⟩
  | count _ _ staged _ _ _ ev =>
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_buffer ev hr hit
    simp only [staged,Bool.false_eq_true,ite_false] at hx
    have hq : t.2.1.val / C.slots (t.1.val/48) < 8 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < C.slots (t.1.val/48))).mpr (by omega)
    rw [Area.at_count hr hq hy]
    exact .count rfl hq hy rfl (.inr ⟨hk,keep⟩)
  | source _ _ staged _ active a ha w hw _ _ _ ev =>
    have name : (C.tensors (t.1.val/48) (t.1.val%8) (t.1.val/8%6))[0]? = some 5 := by
      simp [hk,Calls.tensors,staged]
    obtain ⟨rfl,y,hy,rfl⟩ := H.at_tensor ev name hit
    rw [Area.private_at _ _ _ (by decide : 5 < 7)]
    simp only [staged,Bool.false_eq_true,ite_false] at hx
    refine .staging hk rfl ?_ g keep
    unfold rowBytes
    omega
  | _ => rename_i ev; simp [Reads,acc?,ev,Op.reads] at rd

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.stage_load

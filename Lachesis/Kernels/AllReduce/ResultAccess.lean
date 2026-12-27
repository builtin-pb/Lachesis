import Kernels.AllReduce.ResultLocations

/-! # All shared accesses are local, and only three classes of global bytes change -/

namespace Lachesis.AllReduce.History
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {B : Buffers A}
    {e : H.E} {l : Location}

private theorem own_space (H : History S C) (κ : Fin S.launches.length) {v : Loc}
    (other : ∀ a b, v ≠ .heap a b) :
    H.X.space (some κ.val,v) = S.launches[κ].d.V.spaceOf v := by
  have h := Launches.space_byte κ v
  rw [Launches.byte_word κ other] at h
  rw [H.graph.space]
  exact h

theorem ByteCase.global_byte (h : H.ByteCase e l) (space : H.X.space l = .global) :
    ∃ m b, l = byte m b ∧ (m < 8 → b < 3*C.size) ∧ (8 ≤ m → m < 16 → b < 36) := by
  cases h with
  | heap hs hw => exact ⟨_,_,rfl,hs,hw⟩
  | @param κ b => rw [H.param_space κ b] at space; cases space
  | @row κ c b => rw [own_space H κ (by intros; simp)] at space; cases space
  | @warp κ c b => rw [own_space H κ (by intros; simp)] at space; cases space
  | @bar κ c b => rw [own_space H κ (by intros; simp)] at space; cases space
  | @meet κ c w n => rw [own_space H κ (by intros; simp)] at space; cases space

namespace Transfers
variable (T : Transfers B)
include T

theorem no_remote : ¬H.X.Remote e l := by
  intro remote
  have no := remote.not_init
  obtain ⟨hop,hit,space,ne⟩ := remote
  obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
  have guard : H.X.space l = .global → A.located ∨ H.X.Writes e := by
    intro eq; rw [eq] at space; simp at space
  rw [home] at ne
  cases T.case_of guard hop no hit with
  | heap => rw [H.graph.space] at space; rcases space with h|h <;> cases h
  | @param κ b => rw [H.param_space κ b] at space; simp at space
  | row eq | warp eq | bar eq | meet eq => exact ne eq

theorem only (e : H.E) (l : Location) (hw : H.X.Writes e) (no : ¬H.X.IsInit e)
    (hit : H.X.In e l) (space : H.X.space l = .global) :
    (∃ r < 8, (∃ b < 3 * C.size, l = byte r b) ∨ ∃ b < 36, l = byte (8 + r) b) ∨
      ∃ j, ∃ r < 8, ∃ m b, Covers C j r m b ∧ l = byte m b := by
  obtain ⟨m,b,rfl,hs,hc⟩ := (T.case_of (fun _ => .inr hw) (.inr hw) no hit).global_byte space
  rcases Nat.lt_or_ge m 8 with hr|lo
  · exact .inl ⟨m,hr,.inl ⟨b,hs hr,rfl⟩⟩
  rcases Nat.lt_or_ge m 16 with hi|hm
  · exact .inl ⟨m-8,by omega,.inr ⟨b,hc lo hi,by rw [Nat.add_sub_of_le lo]⟩⟩
  obtain ⟨j,r,hr,covers⟩ := T.tensors.only hm hw no hit
  exact .inr ⟨j,r,hr,m,b,covers,rfl⟩

end Transfers
end Lachesis.AllReduce.History
#print axioms Lachesis.AllReduce.History.Transfers.no_remote
#print axioms Lachesis.AllReduce.History.Transfers.only

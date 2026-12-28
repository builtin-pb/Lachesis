import Kernels.FA4Backward.Main.GlobalPlace

/-! # Recovering a heap read of a copy unit

The name of the initiating event determines the lane and record.
The map on response references preserves the source value. -/

namespace Lachesis.Backward.Main
open Front Setup Exec

variable {S : Launches} {t : S.Thread} {D : Setup S} {r : Record} {H : History S}
  {i k j : Nat} {l : Place} {e o : H.E} {y : Ev Place}
  {st : List (Lachesis.Access Place Nat .unit)} {b : Lachesis.Access Place Nat .unit}
  {op : Op H.E .unit} {ls : List Place} {v : Val}
local notation "I" => ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Feed (D : Setup S) (H : History S) (e : H.E) (l : Place) : Prop :=
  ∃ t : S.Thread, Active D t ∧ ∃ n o ls v, H.X.ev o = .own t (t,n) 0 (.issue .bulkMb) ∧
    H.X.ev e = .unit o ⟨ls,.read .weak (.feed .src) v⟩ ∧ (∀ z ∈ ls, H.X.space z = .global) ∧
    ∃ x : Buffer, ∃ a z, (x.input = true ∨ x = .dot ∨ x = .log₂) ∧
      D.Access x a 1 ∧ D.A.ℓ.allocLoc 1 a = some z ∧ l = (none,z)

theorem Feed.plain (feed : Feed D H e l) : ¬H.X.Writes e := by
  obtain ⟨_,_,_,_,_,_,_,he,_⟩ := feed
  simp [Writes,acc?,he,Op.writes]

theorem Feed.initialized (feed : Feed D H e l) (ok : H.Sound) {w : H.E}
    (rf : H.X.rf w l e) (hi : H.X.IsInit w) : H.X.wv w ≠ .leftover := by
  obtain ⟨_,h,_,_,_,_,own,read,heap,_,_,_,hx,acc,loc,rfl⟩ := feed
  rcases hx with hx|hx
  · exact Load.input_not_leftover hx acc loc rf hi
  exact (Load.statistic_no_init h ok own read heap hx acc loc rf hi).elim

theorem issued_one {w : AsyncOp} (hr : (H.runs t)[i]? = some r)
    (own : ownAt H.runs t i 0 j = some y)
    (one : r.own = [[.issue w]]) : y = .issue w := by
  cases j <;> simp [ownAt,hr,one] at own
  exact own.symm

theorem Loading.feed (h : Active D t) (load : Loading D t r)
    (hr : (H.runs t)[i]? = some r) (own : ownAt H.runs t i 0 j = some y)
    (ho : H.X.ev o = .own t (t,i) 0 y)
    (he : H.X.ev e = .unit o ⟨b.fp, op⟩)
    (effect : ∀ v, b.op = .read .weak (.feed .src) v → op = .read .weak (.feed .src) v)
    (hs : st ∈ r.unit) (hu : b ∈ st) {z : Loc} (mem : (some t.1.val,z) ∈ b.fp)
    (sp : H.X.space ((I).byte (some t.1.val,z)) = .global) :
    Feed D H e ((I).byte (some t.1.val,z)) := by
  obtain rfl := issued_one hr own load.own
  rcases global_loc D H t sp with ⟨a,k,rfl,eq⟩|⟨name,k,rfl⟩
  · rw [eq]
    rcases load with ⟨_,_,_,_,valid,form⟩|⟨_,_,_,_,_,hi,hx,form⟩
    · obtain ⟨_,⟨v,rd⟩,input,b0,access,loc⟩ := Load.tile_read h valid form hs hu mem
      rw [effect v rd] at he
      exact ⟨t,h,i,o,b.fp,v,ho,he,(by rw [(Load.tile_source form hs hu rd).2]; exact Load.tensor_global h valid H),
        _,b0,_,.inl input,access,loc,rfl⟩
    obtain ⟨_,⟨v,rd⟩,b0,access,loc⟩ := Load.bulk_read h hx hi form hs hu mem
    rw [effect v rd] at he
    exact ⟨t,h,i,o,b.fp,v,ho,he,(by rw [(Load.bulk_source form hs hu rd).2]; exact Load.local_global D t H _ _),
      _,b0,_,.inr hx,access,loc,rfl⟩
  rcases load with ⟨_,_,_,_,_,form⟩|⟨_,_,_,_,_,_,_,form⟩
  · exact (Load.tile_byte form hs hu mem).elim
  exact (Load.bulk_byte_private form hs hu mem).elim

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.Loading.feed

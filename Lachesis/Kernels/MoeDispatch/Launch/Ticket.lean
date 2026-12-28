import Kernels.MoeDispatch.Launch.Counts
import Kernels.MoeDispatch.Send.Layout

/-! # Inverting sender, ticket and byte in a packed payload -/

namespace Lachesis.Dispatch
open Front Exec

variable {m r s c p b a x : Nat}

theorem ticket_row (hr : r < 8) (hs : s < m) :
    r*m+s < 8*m ∧ (r*m+s)/m = r ∧ (r*m+s)%m = s := by
  have step := Nat.mul_le_mul_right m hr
  rw [Nat.succ_mul] at step
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.add_comm,Nat.add_mul_div_right _ _ (show 0 < m by omega),Nat.div_eq_of_lt hs,Nat.zero_add]
  · rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hs]

theorem array_byte (hp : p < 4) (hx : x < 8*m) (hb : b < width p) :
    At.payload c ≤ At.array c m p + x*width p + b ∧
    At.array c m p + x*width p + b < At.array c m (p+1) := by
  have upper := Nat.mul_le_mul_right (width p) hx
  rw [Nat.succ_mul] at upper
  have base := At.payload_le c m p
  rw [← At.array_end hp]
  omega

theorem id_row {d : Nat} (hp : p < 4) (hx : x < 8*m) (hb : b < width p)
    (ha : a < 8*m) (hd : d < 32)
    (eq : At.array c m p + x*width p + b = At.array c m 2 + 32*a + d) :
    x = a := by
  have low := (array_byte (c := c) hp hx hb).2
  have high := (array_byte (c := c) (p := 2) (by decide) ha hd).2
  change At.array c m 2 + a*32 + d < At.array c m 3 at high
  rcases lt_trichotomy p 2 with lt|rfl|gt
  · have : At.array c m (p+1) ≤ At.array c m 2 := At.array_le lt (by decide)
    omega
  · change At.array c m 2 + x*32 + b = _ at eq
    change b < 32 at hb
    omega
  · have : At.array c m 3 ≤ At.array c m p := At.array_le gt hp.le
    omega

namespace CountReads
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {j q u : Nat} {n : Nat → Nat}
    (counts : CountReads H j q n) (K : Exchange.Clock H) (hq : q < 8)
    (pa : P.Aligned) (ended : ∃ z k e, H.X.ev e = .own t z k .exit)
    (hr : r < 8)
include counts K hq pa ended hr

theorem clear (idx : t.1.val = launch j 2 q)
    (p : Sanitize.Plan P q (C.slots j) (r*C.slots j+s))
    (hs : s < C.slots j) (pad : n r ≤ s) :
    ¬ Sanitize.used (r*C.slots j+s) (C.slots j) p.count := by
  obtain ⟨live,div,mod⟩ := ticket_row hr hs
  obtain ⟨_,_,_,ev⟩ := ended
  obtain ⟨i,rfl,_⟩ := H.exit_pos ev
  have last := History.Prefix.exit_lower pa ev p.walk
  rw [Sanitize.last,ite_eq_left live] at last
  rw [counts.sanitize K hq idx pa p live ev (by split at last <;> omega),div,mod]
  omega

theorem copy (idx : t.1.val = launch j 4 q)
    (p : Stage.Plan P q (C.slots j) x u false) (eq : x = r*C.slots j+s) (hs : s < n r) :
    Stage.used x (C.slots j) p.count := by
  subst x
  obtain ⟨live,div,mod⟩ := ticket_row hr (hs.trans_le (counts.bound _ hr))
  obtain ⟨_,_,_,ev⟩ := ended
  obtain ⟨i,rfl,_⟩ := H.exit_pos ev
  have last := History.Prefix.exit_lower pa ev p.walk
  simp only [Stage.last,Stage.tailAt,Stage.joinAt,Bool.false_eq_true,ite_false] at last
  rw [counts.stage K hq idx pa p live ev (by split_ifs at last <;> omega),div,mod]
  exact hs

end CountReads
end Lachesis.Dispatch

import Kernels.MoeDispatch.Launch.Rows
import Kernels.MoeDispatch.Launch.Ticket
import Kernels.MoeDispatch.Launch.Lanes
import Kernels.MoeDispatch.Launch.Writer

/-! # A unique sanitizer for a padding byte, none for a live byte -/

namespace Lachesis.Dispatch.Sanitize
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C}
    {j q z i k : Nat} {t u : S.Thread} {e f : H.E}

private theorem vectors (hq : q < 8) (idx : t.1.val = launch j 2 q)
    (acc : Access H t i k e) (wr : H.X.Writes e) (hit : H.X.In e (byte q z)) :
    ∃ a < 2, H.Writer t (entry t.1.val+57+a) q
      (At.array C.capacity (C.slots j) 2+32*(256*t.2.1.val+t.2.2.val)+16*a) z e := by
  have ct : t.1.val/48 = j := by unfold launch at idx; omega
  have rt : t.1.val%8 = q := by unfold launch at idx; omega
  subst j q
  cases acc with
  | phase _ _ _ _ _ ev | count _ _ _ _ _ ev => simp [Writes,acc?,ev,Op.writes] at wr
  | clear pa p live pad a ha b hb hi hk ev =>
    subst i k
    exact ⟨a,ha,History.Writer.of_hit hq pa (p.padded live pad ha) hb ev hit⟩

theorem once {m n : Nat} (hq : q < 8) (it : t.1.val = launch j 2 q) (iu : u.1.val = launch j 2 q)
    (ae : Access H t i k e) (af : Access H u m n f)
    (we : H.X.Writes e) (wf : H.X.Writes f)
    (he : H.X.In e (byte q z)) (hf : H.X.In f (byte q z)) : e = f := by
  obtain ⟨a,ha,w⟩ := vectors hq it ae we he
  obtain ⟨b,hb,v⟩ := vectors hq iu af wf hf
  have ew := w.span
  have fv := v.span
  have tk : t.1.val/8%6 = 2 := by unfold launch at it; omega
  have uk : u.1.val/8%6 = 2 := by unfold launch at iu; omega
  obtain rfl := flat_ext (it.trans iu.symm) (H.sanitize_dims t tk).2 (H.sanitize_dims u uk).2
    (by omega)
  obtain rfl : a = b := by omega
  exact w.once v

theorem no_live {r s p b : Nat} {n : Nat → Nat}
    (K : Exchange.Clock H) (counts : CountReads H j q n)
    (hq : q < 8) (hr : r < 8) (hs : s < n r) (hp : p < 4) (hb : b < width p)
    (idx : t.1.val = launch j 2 q) (acc : Access H t i k e) (wr : H.X.Writes e)
    (hit : H.X.In e (byte q (At.array C.capacity (C.slots j) p+(r*C.slots j+s)*width p+b))) :
    False := by
  have ct : t.1.val/48 = j := by unfold launch at idx; omega
  have rt : t.1.val%8 = q := by unfold launch at idx; omega
  subst j q
  obtain ⟨row,div,mod⟩ := ticket_row hr (hs.trans_le (counts.bound _ hr))
  cases acc with
  | phase _ _ _ _ _ ev | count _ _ _ _ _ ev => simp [Writes,acc?,ev,Op.writes] at wr
  | clear pa plan live pad a ha c hc hi hk ev =>
    subst i k
    have writer := History.Writer.of_hit hq pa (plan.padded live pad ha) hc ev hit
    obtain ⟨d,hd,g,hg,_,pos,_⟩ := writer.store
    have eq := id_row (c := C.capacity) (d := 16*a+4*d+g) hp row hb live (by omega) (by omega)
    apply pad
    rw [counts.sanitize K hq idx pa plan live ev (by omega),← eq,div,mod]
    exact hs

end Lachesis.Dispatch.Sanitize

import Kernels.AllReduce.CountReach
import Kernels.AllReduce.CountDistinct

/-! # The counter instance from a path

The captain's reset has the earlier poll, and program order from either stage of the spin to the reset follows from their positions on the same thread. -/

namespace Lachesis.AllReduce.History.Control
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} (A : H.Control)
    {r j k i : Nat} {t : S.Thread} {x y : H.E}

theorem poll_before {e} (hr : r < 8)
    (ht : t.1.val = AllReduce.norm j r) (hc : t.2.1.val = 0) (hu : t.2.2.val = 0)
    (hx : H.X.ev x = .own t (t,i) k e) (lt : A.grid t+29 < i) :
    ∃ p, A.Poll r j p ∧ H.X.po p x := by
  have hn : 8 ≤ t.1.val%16 := by unfold AllReduce.norm at ht; omega
  have call : t.1.val/16 = j := by unfold AllReduce.norm at ht; omega
  have spin := (A.positions hn hc hu).spin
  rw [call] at spin
  obtain ⟨p,hp⟩ := A.prior hx lt (n := 1) (j := 0)
    (f := .acc ⟨heapBytes t.1.val 8 32 4,.read (.strong .relaxed .sys)
      (.wait (.cmp .lt 32 false (C.rows.getD j 0) true)) ((A.reply t).own 1)⟩)
    (by rw [spin]; rfl)
  exact ⟨p,⟨t,ht,hc,hu,hp⟩,H.po hp hx (.inl lt)⟩

theorem before_reset (hx : A.Spin r j x) (hy : A.Reset r j y) : H.X.po x y := by
  obtain ⟨t,_,_,_,ht,hc,hu,ex⟩ := hx
  obtain ⟨s,hs,ha,hv,ey⟩ := hy
  have eq : s = t := thread_ext (hs.trans ht.symm) (ha.trans hc.symm) (hv.trans hu.symm)
  subst s
  exact H.po ex ey (.inl (by omega))

def counter (r : Nat) (hr : r < 8) : H.Counter r where
  rank := hr
  released := A.released
  inc := H.Added r
  poll := A.Poll r
  reset := A.Reset r
  adds := by
    rintro _ _ _ ⟨t,y,v,ht,hc,_,hy,hx⟩
    exact ⟨t,y,_,_,v,ht,hc,hy,hx⟩
  polls := by
    rintro _ _ ⟨t,ht,_,_,hp⟩
    exact ⟨t,_,_,_,ht,hp⟩
  resets := by
    rintro _ _ ⟨t,ht,_,_,hy⟩
    exact ⟨t,_,_,ht,hy⟩
  once := A.add_once hr
  writes := by
    intro w l mem hw hl
    rcases A.access (i := 8) hr mem (.inr hw) hl (.inr hw) with init|⟨j,use⟩
    · exact .inl init
    rcases use with ⟨_,h,_⟩|⟨_,_,_,_,lt,_⟩|⟨_,⟨b,h⟩|⟨_,_,_,_,_,_,_,ev⟩|h⟩
    · rcases h with ⟨_,lt⟩|⟨_,lt⟩ <;> omega
    · omega
    · exact .inr (.inl ⟨j,b,h⟩)
    · simp [Writes,acc?,ev,Op.mapR,Op.writes] at hw
    · exact .inr (.inr ⟨j,h⟩)
  heard := by
    rintro _ _ ⟨t,ht,hc,hu,hx⟩
    obtain ⟨p,hp,_⟩ := A.poll_before hr ht hc hu hx (by omega)
    exact ⟨p,hp⟩
  later := by
    rintro _ _ _ ⟨t,ht,hc,hu,hp⟩ hy
    exact A.before_reset ⟨t,_,_,_,ht,hc,hu,hp⟩ hy
  done := by
    intro j t e q k ht hc hu he
    have hn : 8 ≤ t.1.val%16 := by unfold AllReduce.norm at ht; omega
    obtain ⟨rfl,rfl⟩ := A.exit hn hc hu he
    have h := (A.positions hn hc hu).reset
    obtain ⟨z,hz⟩ := A.prior he (p := A.grid t+48) (by omega) (n := 0) (j := 0)
      (f := .acc ⟨heapBytes t.1.val 8 32 4,.write .weak 0⟩) (by rw [h]; rfl)
    exact ⟨z,t,ht,hc,hu,hz⟩

end Lachesis.AllReduce.History.Control

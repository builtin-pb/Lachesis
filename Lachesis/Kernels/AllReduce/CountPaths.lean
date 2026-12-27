import Kernels.AllReduce.CountStores

/-! # The turn instance and its coverage

A push reads after its grid wait. A norm's barrier orders each lane's reads before its block's sole increment. Its rewrite comes after the grid wait and the counter acquire. -/

namespace Lachesis.AllReduce.History.Control
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} (A : H.Control)
    {i r j : Nat} {t : S.Thread}

private theorem after_push (ht : t.1.val % 16 < 8) (C : Calls) :
    entry t.1.val+11 < atRead (S := S) C t i := by
  rw [atRead,ite_eq_left ht,pushRead]
  unfold Push.afterFence
  dsimp only
  split_ifs <;> omega

private theorem later : A.grid t+34 < A.atStore t i := by
  rw [atStore]
  split <;> omega

def turns (r : Nat) (hr : r < 8) : (A.counter r hr).Turns where
  read := A.Read r
  write := A.Store r
  loads := by
    rintro j i x ⟨t,ht,ev⟩
    refine ⟨by omega,t,_,_,_,ev,?_⟩
    rcases ht with ⟨hp,_⟩|⟨hn,_⟩
    · have lt : t.1.val % 16 < 8 := by unfold AllReduce.push at hp; omega
      obtain ⟨w,hw⟩ := A.prior ev (after_push lt C) (n := 0) (j := 0) (f := .asyncWait .grid)
        (by rw [(A.push t lt).1]; rfl)
      exact .inl ⟨hp,w,t,_,_,hw,.inl (H.po hw ev (.inl (after_push lt C)))⟩
    · have ge : 8 ≤ t.1.val % 16 := by unfold AllReduce.norm at hn; omega
      rw [atRead,ite_eq_right (Nat.not_lt.mpr ge)] at ev
      right
      refine ⟨hn,?_⟩
      rintro a ⟨u,y,_,hu,eq,lane,hy,ha⟩
      exact A.ordered ge (hn.trans hu.symm) eq.symm lane ev hy (by rw [issueOf,ha])
  stores := by
    rintro j i w ⟨t,ht,hc,hu,hi,ev⟩
    have hn : 8 ≤ t.1.val%16 := by unfold AllReduce.norm at ht; omega
    have pos := A.positions hn hc hu
    have lt : A.grid t + 34 < A.atStore t i := A.later
    obtain ⟨g,hg⟩ := A.prior ev (p := A.grid t) (by omega) (n := 0) (j := 0)
      (f := .asyncWait .grid) (by rw [pos.grid]; rfl)
    obtain ⟨f,hf⟩ := A.prior ev lt (n := 0) (j := 0)
      (f := .fence (.thread .acquire .gpu)) (by rw [pos.acq]; rfl)
    obtain ⟨p,hp,po⟩ := A.poll_before hr ht hc hu hf (by omega)
    exact ⟨hi,t,_,_,_,ht,ev,⟨g,t,_,_,hg,.inl (H.po hg ev (.inl (by omega)))⟩,
      p,f,_,_,hp,po,hf,H.po hf ev (.inl lt)⟩
  once := A.store_once hr
  writes := by
    intro i w l hi hl hw h
    rcases A.access hr hl (.inr hw) h (.inr hw) with init|⟨j,read|store|⟨idx,_⟩⟩
    · exact .inl init
    · obtain ⟨_,_,ev⟩ := read
      simp [Writes,acc?,ev,Op.mapR,Op.writes] at hw
    · exact .inr ⟨j,store⟩
    · omega
  done := by
    intro j t e q k ht hc hu he i hi
    have hn : 8 ≤ t.1.val%16 := by unfold AllReduce.norm at ht; omega
    obtain ⟨rfl,rfl⟩ := A.exit hn hc hu he
    have lt : A.atStore t i < A.grid t+49 := by rw [atStore]; split <;> omega
    obtain ⟨w,hw⟩ := A.prior he lt (A.store_at (A.positions hn hc hu) hi)
    exact ⟨w,t,ht,hc,hu,hi,hw⟩
  update := by
    intro j i x h
    exact A.revision hr h

theorem coverage (loc : A.located) (hr : r < 8) : (A.turns r hr).Coverage where
  reads := by
    intro i l x hi hl hx h
    rcases A.access hr hl (.inl hx) h (.inl loc) with ⟨_,_,ev⟩|⟨j,read|store|⟨idx,_⟩⟩
    · simp [Exec.Reads,acc?,ev] at hx
    · exact ⟨j,read⟩
    · obtain ⟨_,_,_,_,_,ev⟩ := store
      simp [Exec.Reads,acc?,ev,Op.mapR,Op.reads] at hx
    · omega
  spins := by
    intro l x hl hx no h
    rcases A.access (i := 8) hr hl (.inl hx) h (.inl loc) with ⟨_,_,ev⟩|⟨j,use⟩
    · simp [Exec.Reads,acc?,ev] at hx
    rcases use with ⟨_,hs,_⟩|⟨_,_,_,_,lt,_⟩|⟨_,⟨_,ha⟩|spin|⟨_,_,_,_,ev⟩⟩
    · omega
    · omega
    · obtain ⟨_,_,_,_,_,_,_,ev⟩ := ha
      exact (no (by rw [Writes,acc?,ev]; rfl)).elim
    · have po (y : H.E) (h : A.Reset r j y) := A.before_reset spin h
      obtain ⟨t,k,u,v,ht,_,_,ev⟩ := spin
      exact ⟨j,t,_,k,u,v,ht,ev,po⟩
    · simp [Exec.Reads,acc?,ev,Op.mapR,Op.reads] at hx

end Lachesis.AllReduce.History.Control

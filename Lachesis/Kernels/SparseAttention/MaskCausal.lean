import Kernels.SparseAttention.MaskBetween
import Kernels.SparseAttention.BankWriters

/-! # One direction crosses the full word, the other crosses its return -/
namespace Lachesis.SparseAttention.MaskRole
open Front Memory Progress Exec
variable {k : KLaunch} {d : KDecoded} {H : History k d} {t s : Thread k}
    {i j p n m o z b c : Nat} {A B : Access Loc Empty .thread} {y w : Job}
    {x e : H.E} {a : MbOp} {u v : Cursor}

set_option maxHeartbeats 1600000 in
theorem causal {fp : List Loc} {V : Val}
    (O : Memory.Order H) (exe : (k.prog d).Executes H.runs H.X)
    (same : s.1 = t.1) (sw : wp s = 9) (sl : ln s < 8) (tw : wp t < 4)
    (hz : Bank.Mask z)
    (wr : H.X.ev x = .own s (s,i) 0 (.acc ⟨[sm c z],.write .weak n⟩))
    (rd : H.X.ev e = .own t (t,j) 0 (.acc ⟨fp,.read .weak .ret V⟩))
    (wx : H.X.In x (sm c z)) (re : H.X.In e (sm c z)) :
    H.X.Cause x e ∨ H.X.Cause e x := by
  obtain ⟨u,pr,pm,pn⟩ := position O.clock (Watch.producer sw sl) hz wr wx (.inr ⟨sw,n,rfl⟩)
  obtain ⟨v,cr,cm,cn⟩ := position O.clock (Watch.consumer tw) hz rd re (.inl ⟨V,rfl⟩)
  obtain ⟨y,hy,a,ha,mp,ps⟩ := store_position O.clock hz sw pr pm
  obtain ⟨w,hw,b,hb,mc,cs⟩ := load_position O.clock tw cr cm
  have producer : Bank.Cell (229600+8*((y.I+a)%3)) := by unfold Bank.Cell; omega
  have consumer : Bank.Cell 229544 := ⟨by decide,by decide⟩
  rcases le_or_gt (y.I+a) (w.I+b) with le|lt
  · have hy' : y ∈ work k H.runs t.1 := by rw [← same]; exact hy
    have atFull : Bank.Cell (229576+8*((y.I+a)%3)) := by unfold Bank.Cell; omega
    obtain ⟨l,late,waiter⟩ := cr.behind (a := .wait (229576+8*((y.I+a)%3)) ((y.I+a)/3+1)) O.clock mc consumer hw (.scored tw hb)
      atFull hy' (.mask tw ha) (by unfold time; omega)
    exact .inl (between O exe same (by omega) wr rd pr mp producer pn hy
      (.maskFree sw sl ha) (.maskFull sw sl ha) (by omega)
      (by rw [tcgen05,wr]) (by rw [tcgen05,rd]) (proxy_own wr) (proxy_own rd) waiter late)
  ·
    obtain ⟨q,hq,f,hf,eq⟩ := tileAt hy ha (show w.I+b+3 ≤ y.I+a by omega)
    have atEmpty : Bank.Cell (229600+8*((q.I+f)%3)) := by unfold Bank.Cell; omega
    have prior : ∃ l < i, H.AtTick s l (.wait (229600+8*((q.I+f)%3)) ((q.I+f)/3)) := by
      rcases (show q.I+f ≤ y.I+a by omega).eq_or_lt with sameTile|earlier
      · rw [sameTile]
        obtain ⟨l,lt,h,_⟩ := pr _ mp
        exact ⟨l,lt,h⟩
      exact pr.behind (a := .wait (229600+8*((q.I+f)%3)) ((q.I+f)/3)) O.clock mp producer hy (.maskFree sw sl ha) atEmpty hq
        (.maskFree sw sl hf) (by unfold time; omega)
    obtain ⟨l,late,waiter⟩ := prior
    rw [show (q.I+f)%3 = (w.I+b)%3 by omega,show (q.I+f)/3 = (w.I+b)/3+1 by omega] at waiter
    exact .inr (between O exe same.symm (by omega) rd wr cr mc consumer cn hw
      (.scored tw hb) (.masked tw hb) (by omega)
      (by rw [tcgen05,rd]) (by rw [tcgen05,wr]) (proxy_own rd) (proxy_own wr) waiter late)

end Lachesis.SparseAttention.MaskRole

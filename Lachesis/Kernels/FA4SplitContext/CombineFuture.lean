import Kernels.FA4SplitContext.CombineBetween

/-! # Later writes, even outside the simulated prefix, are ordinary copies -/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Exec Prepare
open Dispatch (Location Record)

variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k n l m b pc x : Nat} {z : State}
  {R : Replies} {r : Record}
  {P : Path H t (Combine.trace t c p a b R) z 790} {w : H.E}

private theorem unit_copy {e : H.E} {q y}
    (wr : H.X.Writes w) (ev : H.X.ev w = .unit e q)
    (issue : H.X.ev e = .own t (t,i) 0 y)
    (hr : (H.runs t)[i]? = some r) (all : Writes t pc r) :
    ∃ k src, H.X.ev e = .own t (t,i) 0 (.issue .cpAsync) ∧
      H.X.ev w = .unit e ⟨stage t k,.copy src⟩ := by
  obtain ⟨name,_,_,hn,_⟩ := H.graph
  obtain ⟨u,j,d,h,r',a,_,hr',ha,hi,hq⟩ := Prog.unit_name hn ev
  obtain ⟨j',_,eq,hi',_⟩ := Prog.own_name hn issue
  cases eq
  cases hi'.symm.trans hi
  cases hr.symm.trans hr'
  simp only [Access.mk.injEq] at hq
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp ha
  simp only [Exec.Writes,acc?,ev,Option.any_some] at wr
  rw [← Warp.writes_mapR name,hq.2,Warp.writes_mapR] at wr
  obtain ⟨k,fp,op,first,len⟩ := all.2 a
    (List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩) wr
  have hd := (List.getElem?_eq_some_iff.mp hs).1
  obtain rfl : d = 0 := by omega
  have sent : ownAt H.runs t i 0 0 = some (.issue .cpAsync) := by
    rw [ownAt,hr]
    simp only [Option.bind_some,first]
    rfl
  have sent' := Prog.ev_own hn hi sent
  have map := hq.2
  rw [op,Op.mapR] at map
  obtain ⟨fp',op'⟩ := q
  have hf : fp' = stage t k := hq.1.trans fp
  subst fp'
  cases op' <;> simp [Op.mapR] at map
  exact ⟨k,_,sent',ev⟩

theorem Writer.future (W : Writer H w x n t i r) (ht : t.1.val = 2)
    (hr : (H.runs t)[i]? = some r) (wr : H.X.Writes w)
    (pos : secondBar t c p a b < P.done.length) (late : P.along.pos (secondBar t c p a b) < i) :
    ∃ e k src, H.X.ev e = .own t (t,i) 0 (.issue .cpAsync) ∧
      H.X.ev w = .unit e ⟨stage t k,.copy src⟩ := by
  have low : 23 ≤ secondBar t c p a b := by
    have := first_size t c p a b
    have := second_gt t c p a b
    omega
  obtain ⟨e,k,y,ev⟩ := W.seen
  have start := started P ht (by omega) ev
    ((P.along.strict (by omega : 20 < secondBar t c p a b)).trans late)
  obtain ⟨_,_,sent⟩ := arrival_of ht pos second_index
  obtain ⟨s,z,held,past,st⟩ := after_barrier H ht start
    (low.trans (P.along.strict.id_le _)) (.inr rfl) sent late hr
  have all := writes H ht held (by omega) st
  cases W with
  | own event mem write hit =>
    have := all.1 _ mem write _ _ hit
    omega
  | unit event issue => exact ⟨_,unit_copy wr event issue hr all⟩

end Lachesis.FA4SplitContext.Combine.Shared

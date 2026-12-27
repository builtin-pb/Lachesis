import Kernels.SparseAttention.PeerSerial
import Kernels.SparseAttention.SoftBarrier

/-! # Excluding a second write through the reader's barrier

For any byte touched by the chosen packet, the slot identifies its
only possible writer. A second store from that writer must be separated
by a strict advance of the turn count. -/

namespace Lachesis.SparseAttention.Soft
open Front Named

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k} {a : Slot}
  {i n m w o x : Nat} {xs : List Tree.Item} {pos : Nat → Nat}

private theorem wrote {y : H.E} {fp : List Loc} {l : Loc} {v : Nat}
    (ev : H.X.ev y = .own t (t,i) 0 (.acc ⟨fp,.write .weak v⟩)) (hit : H.X.In y l) :
    ∃ r, (H.runs t)[i]? = some r ∧ Wrote r l := by
  obtain ⟨j,_,eq,atRun⟩ := H.own ev
  obtain rfl := (Prod.mk.inj eq).2
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp atRun
  obtain ⟨st,hs,mem⟩ := Option.bind_eq_some_iff.mp h
  rw [Exec.In,Exec.fp,ev] at hit
  exact ⟨r,hr,st,fp,v,hs,List.mem_of_getElem? mem,hit⟩

structure Scratch (H : History k d) : Prop where
  only : PeerOnly H
  serial : ∀ t, H.runs t ≠ [] → wp t < 4 → Serial t (H.runs t)

private theorem Scratch.writer {s : Thread k} {r : Rec} {c : Nat}
    (h : Scratch H) (ht : wp t < 4) (hs : wp s < 4)
    (hr : (H.runs s)[i]? = some r) (hw : Wrote r (sm c o))
    (ho : PeerByte o) (fit : a.Fits t (sm c o)) : t = s := by
  obtain ⟨_,rule⟩ := h.serial s (by intro eq; rw [eq] at hr; cases hr) hs
  obtain ⟨_,found,_⟩ := (rule _ _ hr).write _ _ ho hw
  exact (fit.unique ht hs found).1

theorem Scratch.reuse (h : Scratch H) (ht : wp t < 4)
    (p : Tree.Positions (H.runs t) xs pos)
    (site : Site xs i m (Tree.store w [smBytesAt t.1 o w] [x] .done))
    (slots : ∀ u < w, PeerByte (o+u) ∧ a.Fits t (sm t.1 (o+u)))
    (clock : turn (H.runs t) t.1 (a.bar t) n ≤ turn (H.runs t) t.1 (a.bar t) (pos i+1)) :
    Reuse H.X t (pos i) n := by
  obtain ⟨step,hs,obs,_⟩ := site
  have hr := p.hit hs
  have store : step.recd = ⟨[[.acc ⟨smBytesAt t.1 o w,.write .weak (x % 2^(8*w))⟩]],[]⟩ :=
    obs.effect
  intro wr fp v event l hit y write inside noninit ne
  obtain ⟨r,put,left⟩ := wrote (H := H) event hit
  have eq : r = step.recd := Option.some.inj (put.symm.trans hr)
  subst r
  obtain ⟨u,hu,atByte⟩ : ∃ u < w, sm t.1 (o+u) = l := by
    obtain ⟨st,ys,wrd,stEq,mem,inY⟩ := left
    rw [store] at stEq
    obtain rfl := (Option.some.inj stEq).symm
    have val := List.mem_singleton.mp mem
    cases val
    obtain ⟨u,hu,e⟩ := List.mem_map.mp inY
    exact ⟨u,List.mem_range.mp hu,e⟩
  subst l
  obtain ⟨ho,fit⟩ := slots _ hu
  obtain ⟨s,j,ys,val,small,other⟩ := h.only _ ho _ _ write inside noninit
  obtain ⟨z,hz,right⟩ := wrote (H := H) other inside
  obtain rfl := h.writer ht small hz right ho fit
  refine ⟨j,ys,val,other,?_⟩
  rcases Nat.lt_trichotomy j (pos i) with before|same|after
  · exact .inl before
  · subst j
    exact (ne (CLC.one_own (H := H) other event hr ⟨_,by rw [store]; rfl⟩)).elim
  have serial := h.serial t (by intro eq; rw [eq] at hr; cases hr) ht
  have lt := clock.trans_lt (serial.separated ht ho fit hr left hz right after)
  exact .inr (lt_of_not_ge fun le => lt.not_ge (turn_mono le))

end Lachesis.SparseAttention.Soft
#print axioms Lachesis.SparseAttention.Soft.Scratch.reuse

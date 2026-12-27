import Kernels.AllReduce.CountTail

/-! # Every access to a control byte

This characterization covers writes without knowing where a polling read goes. Applying it to reads requires the second pass. -/

namespace Lachesis.AllReduce.History.Control
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} (A : H.Control)
    {t : S.Thread} {i j r b : Nat} {x : H.E}

private theorem firstVector
    (hl : H.X.In x (none,.heap (8+r) b))
    (src : H.Source x t (if t.1.val % 16 < 8 then pushRead (S := S) C t else entry t.1.val+20)
      (readVec (heapVec t.1.val 8 0 4 4) .weak (A.first t).told)) : A.AccessAt r (b/4) x := by
  obtain ⟨i,hi,ev⟩ := src.load (o := 0)
  rw [Nat.zero_add] at ev
  obtain ⟨rank,idx⟩ := index_own ev hl
  rw [← idx]
  refine ⟨t.1.val/16,.inl ⟨t,?_,?_⟩⟩
  · unfold AllReduce.push AllReduce.norm
    omega
  · rw [atRead,reader,ite_eq_left hi,ite_eq_left hi,Nat.mod_eq_of_lt hi]
    exact ev

private theorem lengthsVector
    (hl : H.X.In x (none,.heap (8+r) b)) (hp : t.1.val % 16 < 8)
    (src : H.Source x t (pushRead (S := S) C t+1)
      (readVec (heapVec t.1.val 8 16 4 2) .weak (A.lengths t).told)) : A.AccessAt r (b/4) x := by
  obtain ⟨i,hi,ev⟩ := src.load (o := 4)
  obtain ⟨rank,idx⟩ := index_own ev hl
  rw [← idx]
  refine ⟨t.1.val/16,.inl ⟨t,.inl ⟨by unfold AllReduce.push; omega,by omega⟩,?_⟩⟩
  rw [atRead,reader,ite_eq_left hp,ite_eq_right (by omega),ite_eq_right (by omega),
    show (4+i)%4 = i by omega]
  exact ev

theorem reaches (hr : r < 8) (hx : H.X.IsMemOp x) (no : ¬H.X.IsInit x)
    (hl : H.X.In x (none,.heap (8+r) b)) (act : A.located ∨ H.X.Writes x) :
    A.AccessAt r (b/4) x := by
  obtain ⟨t,p,lt,site,src⟩ := A.site hx no hr act hl
  unfold wordSite at site
  by_cases hp : t.1.val % 16 < 8
  · rw [ite_eq_left hp] at site
    rcases site with rfl|rfl
    · rw [(A.push t hp).2.1] at src
      exact A.firstVector (t := t) hl (by rw [ite_eq_left hp]; exact src)
    · rw [(A.push t hp).2.2] at src
      exact A.lengthsVector hl hp src
  · rw [ite_eq_right hp] at site
    have hn := Nat.le_of_not_lt hp
    rcases site with rfl|⟨lane,rfl⟩|tail
    · rw [(A.norm t hn).1] at src
      exact A.firstVector (t := t) hl (by rw [ite_eq_right hp]; exact src)
    · obtain ⟨_,v,h⟩ := (A.norm t hn).2.1 lane
      rw [h] at src
      obtain ⟨y,hy,ev⟩ := src.add
      obtain ⟨rank,idx⟩ := index_unit (κ := t.1) (i := 8) ev hl
      exact ⟨t.1.val/16,.inr (.inr ⟨idx.symm,.inl
        ⟨_,t,y,v,by unfold AllReduce.norm; omega,rfl,lane,hy,ev⟩⟩)⟩
    · exact A.tail hr hl hn tail lt src

theorem access {l} (hr : r < 8) (mem : l ∈ globalBytes (8+r) (4*i) 4)
    (hx : H.X.IsMemOp x) (hl : H.X.In x l) (act : A.located ∨ H.X.Writes x) :
    H.X.IsInit x ∨ A.AccessAt r i x := by
  by_cases init : H.X.IsInit x
  · exact .inl init
  obtain ⟨b,hb,rfl⟩ := globalBytes.mem.mp mem
  have h := A.reaches hr hx init hl act
  rw [show (4*i+b)/4 = i by omega] at h
  exact .inr h

end Lachesis.AllReduce.History.Control

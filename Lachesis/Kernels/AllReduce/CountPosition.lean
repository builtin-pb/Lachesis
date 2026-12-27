import Kernels.AllReduce.CountTail

/-! # Reading the earlier records of the captain

The spin, acquire fence and vector stores belong to the prefix whenever a later one is present. A thread that has exited supplies the entire prefix. -/

namespace Lachesis.AllReduce.History.Control
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} (A : H.Control)
    {t : S.Thread} {i j r k p : Nat} {x : H.E}

theorem prior {n e f} (hx : H.X.ev x = .own t (t,i) k e) (lt : p < i)
    (at_ : (((A.path t).recd p).own[n]?).bind (·[j]?) = some f) :
    ∃ y, H.X.ev y = .own t (t,p) n f := by
  have hi := (A.path t).seen (A.aligned t) hx
  exact H.earlier hx (.inl lt) (j := j) (by rw [ownAt,(A.path t).agree _ (lt.trans hi)]; exact at_)

structure Positions (t : S.Thread) : Prop where
  grid : (A.path t).recd (A.grid t) = ⟨[[.asyncWait .grid]],[]⟩
  spin : (A.path t).recd (A.grid t+29) =
    Norm.countRead t.1.val (C.rows.getD (t.1.val/16) 0) (A.reply t)
  acq : (A.path t).recd (A.grid t+34) = ⟨[[.fence (.thread .acquire .gpu)]],[]⟩
  low : (A.path t).recd (A.grid t+42) = writeVec (heapVec t.1.val 8 0 4 4) .weak 4
    (Norm.low ((A.first t).get 0) ((A.first t).get 1) ((A.first t).get 2) ((A.first t).get 3))
  high : (A.path t).recd (A.grid t+47) = writeVec (heapVec t.1.val 8 16 4 4) .weak 4
    (Norm.high (C.rows.getD (t.1.val/16) 0))
  reset : (A.path t).recd (A.grid t+48) = writeVec (heapVec t.1.val 8 32 4 1) .weak 4 [0]

theorem positions (hn : 8 ≤ t.1.val % 16) (hc : t.2.1.val = 0) (hu : t.2.2.val = 0) :
    A.Positions t := by
  obtain ⟨m,p⟩ := (A.norm t hn).2.2.2
  have recd := p.path
  rw [Norm.tail,ite_eq_left ⟨hc,hu⟩,Norm.collect,Norm.write] at recd
  constructor <;> apply fun h => (recd.record h).2.2
  · exact .head _
  · exact .tail _ (.tail _ (.tail _ (.head _)))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

theorem exit {q} (hn : 8 ≤ t.1.val % 16) (hc : t.2.1.val = 0) (hu : t.2.2.val = 0)
    (hx : H.X.ev x = .own t q k .exit) : q = (t,A.grid t+49) ∧ k = 0 := by
  obtain ⟨p,rfl,hr,_,rfl,_⟩ := H.exit_pos hx
  have hi := (A.path t).seen (A.aligned t) hx
  have he := Option.some.inj (((A.path t).agree _ hi).symm.trans hr)
  have le : A.grid t ≤ p := by
    by_contra! lt
    exact (A.norm t hn).2.2.1 _ lt [.exit] (by rw [he]; simp) (by simp)
  obtain ⟨m,w⟩ := (A.norm t hn).2.2.2
  have recd := (w.path.at_step le (A.before_end hn hi)).2
  simp [he,Norm.tail,hc,hu,Norm.collect,Norm.write,Norm.countRead,writeVec,argumentRead] at recd
  rcases recd with ⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩|ok
  all_goals try
    have mem := List.mem_singleton_self (Ev.exit : Ev Location)
    rw [bad] at mem
    obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
    cases eq
  exact ⟨congrArg (Prod.mk t) ok,rfl⟩

theorem read_at (ht : (t.1.val % 16 < 8 ∧ i < 6) ∨ (8 ≤ t.1.val % 16 ∧ i < 4)) :
    ((((A.path t).recd (atRead (S := S) C t i)).own[0]?).bind (·[i%4]?)) =
      some (.acc ⟨heapBytes t.1.val 8 (4*i) 4,.read .weak .ret ((A.reader t i).told.own (i%4))⟩) := by
  rcases ht with ⟨hp,hi⟩|⟨hn,hi⟩
  · rw [atRead,ite_eq_left hp,reader]
    by_cases l : i < 4
    · rw [ite_eq_left l,ite_eq_left l,(A.push t hp).2.1]
      obtain rfl|rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      all_goals rfl
    · rw [ite_eq_right l,ite_eq_right l,(A.push t hp).2.2]
      obtain rfl|rfl : i=4 ∨ i=5 := by omega
      all_goals rfl
  · rw [atRead,ite_eq_right (Nat.not_lt.mpr hn),reader,ite_eq_left hi,(A.norm t hn).1]
    obtain rfl|rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    all_goals rfl

private theorem at_write {κ o j : Nat} {xs : List Nat} (hj : j < 4) (len : xs.length = 4) :
    ((writeVec (heapVec κ 8 (4*o) 4 4) .weak 4 xs).own[0]?).bind (·[j]?) =
      some (.acc ⟨heapBytes κ 8 (4*(o+j)) 4,.write .weak (xs.getD j 0 % 2^32)⟩) := by
  simp only [writeVec,List.getElem?_cons_zero,Option.bind_some]
  rw [List.getElem?_eq_getElem (by simp [List.length_zip,heapVec,len,hj]),
      List.getElem_map,List.getElem_zip,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]
  simp only [heapVec,List.getElem_map,List.getElem_range,Nat.mul_add,Nat.mul_comm j 4]
  rfl

theorem store_at (pos : A.Positions t) (hi : i < 8) :
    ((((A.path t).recd (A.atStore t i)).own[0]?).bind (·[i%4]?)) =
      some (.acc ⟨heapBytes t.1.val 8 (4*i) 4,.write .weak ((A.revised t).getD i 0 % 2^32)⟩) := by
  by_cases l : i < 4
  · rw [atStore,ite_eq_left l,pos.low,A.get_low l,Nat.mod_eq_of_lt l]
    have h := at_write (o := 0) (κ := t.1.val) (xs := Norm.low ((A.first t).get 0)
      ((A.first t).get 1) ((A.first t).get 2) ((A.first t).get 3)) l rfl
    rw [Nat.zero_add] at h
    exact h
  · rw [atStore,ite_eq_right l,pos.high,A.get_high (by omega),show i%4 = i-4 by omega]
    have h := at_write (o := 4) (κ := t.1.val) (xs := Norm.high (C.rows.getD (t.1.val/16) 0))
      (show i-4 < 4 by omega) rfl
    rw [show 4+(i-4) = i by omega] at h
    exact h

end Lachesis.AllReduce.History.Control

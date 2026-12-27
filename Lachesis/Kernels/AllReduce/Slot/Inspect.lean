import Kernels.AllReduce.Slot.Classify

/-! # Inverting a raw slot label

Use the graph's event numbering, including the within-stage component.
When comparing two writes we will use injectivity of that numbering.
-/

namespace Lachesis.AllReduce.History.Buffers
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} (B : Buffers A)
  {t : S.Thread} {i k a b j r : Nat} {e : H.E}

theorem past (A : H.Control) (hp : t.1.val%16 < 8) {x}
    (he : H.X.ev e = .own t (t,i) k x) (lt : entry t.1.val+11 < i) : H.PastGrid e := by
  obtain ⟨d,hd⟩ := (A.path t).event (lt.trans ((A.path t).seen (A.aligned t) he))
    (A.push t hp).1 (show Record.Has _ 0 (.asyncWait .grid) from ⟨0,rfl⟩)
  exact H.past_own he lt hd

private theorem heap_equal {κ c y : Nat} (eq : heapBytes κ a b 4 = heapBytes κ c y 4) :
    a = c ∧ b = y := by
  have hit : some (some κ,Loc.heap a b) = some (some κ,Loc.heap c y) :=
    congrArg (fun l : List Location => l[0]?) eq
  simpa using hit

variable {name : H.E → Name S.Thread Location}
  (hn : ∀ x, S.prog.evAt H.runs (name x) = some ((H.X.ev x).mapE name))
include hn

theorem inspect {op} (ha : a < 8 ∨ 14 ≤ a)
    (he : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val a b 4,op⟩)) :
    ∃ d, name e = .own t i k d ∧ B.Use t i k d (.acc ⟨heapBytes t.1.val a b 4,op⟩) := by
  obtain ⟨n,d,eq,idx,hit⟩ := Prog.own_name hn he
  obtain rfl : i = n := (Prod.mk.inj eq).2
  have mem : (((A.path t).recd i).own[k]?).bind (·[d]?) =
      some (.acc ⟨heapBytes t.1.val a b 4,op⟩) := by
    simpa only [ownAt,(A.path t).agree i ((A.path t).seen (A.aligned t) he),Option.bind_some] using hit
  rcases B.classify (i:=i) (t:=t) ⟨_,_,_,he⟩ with off|only
  · obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp mem
    have out : offSlots t.1.val (heapBytes t.1.val a b 4) :=
      off.1 _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? h)
    obtain ⟨_,lo,hi⟩ := out (some t.1.val) a b (by simp [heapBytes])
    omega
  · exact ⟨d,idx,only.2 mem⟩

theorem sent (he : H.slotSend j r b e) :
    ∃ t : S.Thread, ∃ hp : t.1.val%16 < 8, ∃ i d a v,
      name e = .own t i 0 d ∧ t.1.val/16 = j ∧ StoreAt B t hp i d r b a ∧
      H.X.ev e = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val a b 4,.write (.strong .relaxed .sys) v⟩) ∧
      H.PastGrid e ∧ v < 2^32 ∧ v ≠ 2^31 := by
  obtain ⟨hr,t,i,k,a,v,idx,addr,ev⟩ := he
  obtain ⟨d,at_,use⟩ := B.inspect hn (by omega) ev
  cases use with
  | read _ _ _ eq _ | clear _ _ _ _ _ _ _ _ eq => cases (Access.mk.inj (Ev.acc.inj eq)).2
  | @store r' b' a' v' hp hr' lt hk site eq lt' full =>
    obtain ⟨fp,op⟩ := Access.mk.inj (Ev.acc.inj eq)
    obtain ⟨rfl,rfl⟩ := heap_equal fp
    obtain ⟨_,rfl⟩ := Op.write.inj op
    obtain ⟨l,route⟩ := site.route
    have := route.allocation
    have own : r = r' := by omega
    subst r' k
    exact ⟨t,hp,i,d,a,v,at_,idx,site,ev,past A hp ev lt,lt',full⟩

theorem erased (he : H.slotClear j r b e) :
    ∃ t : S.Thread, ∃ hp : t.1.val%16 < 8, ∃ i p v,
      name e = .own t i 0 0 ∧ t.1.val/16 = j ∧ r = t.1.val%8 ∧
      (B.worker t hp).Given (t.1.val/16) ∧
      (i,Clear.erase t.1.val r b v) ∈ B.sweep t hp p ∧
      H.X.ev e = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val r b 4,
        .rmw (.strong (.relaxed,.relaxed) .sys) (.atom (.alu (.min 32 true)) [2^31] 4)
          (some .ret) v⟩) ∧ H.PastGrid e := by
  obtain ⟨hr,t,i,k,v,idx,ev⟩ := he
  obtain ⟨d,at_,use⟩ := B.inspect hn (.inl hr) ev
  cases use with
  | read _ _ _ eq _ | store _ _ _ _ _ eq _ _ => cases (Access.mk.inj (Ev.acc.inj eq)).2
  | clear hp part rank lt hk hd given mem eq =>
    obtain ⟨fp,op⟩ := Access.mk.inj (Ev.acc.inj eq)
    obtain ⟨rfl,rfl⟩ := heap_equal fp
    cases op
    subst k d
    exact ⟨t,hp,i,part,v,at_,idx,rank,given,mem,ev,past A hp ev lt⟩

include B in
omit hn in
theorem seen (he : H.slotRead j r b e) :
    ∃ t : S.Thread, ∃ q k a s use v, Route C j r b s a t.1.val ∧
      H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r b 4, .read (.strong .relaxed .sys) use v⟩) ∧
      (t.1.val%16 < 8 → H.PastGrid e) := by
  obtain ⟨hr,t,i,k,use,v,rfl,ev⟩ := he
  obtain ⟨_,_,_,names,_⟩ := H.graph
  obtain ⟨_,_,detail⟩ := B.inspect names (.inl hr) ev
  cases detail with
  | clear _ _ _ _ _ _ _ _ eq | store _ _ _ _ _ eq _ _ => cases (Access.mk.inj (Ev.acc.inj eq)).2
  | read _ u lt eq _ =>
    obtain ⟨rfl,rfl⟩ := heap_equal (Access.mk.inj (Ev.acc.inj eq)).1
    exact ⟨t,_,k,_,_,use,v,u,ev,fun hp => past A hp ev (lt hp)⟩

include B in
omit hn in
theorem read_use {q use v} (hr : r < 8)
    (he : H.X.ev e = .own t q k
      (.acc ⟨heapBytes t.1.val r b 4,.read (.strong .relaxed .sys) use v⟩)) :
    use = .ret ∨ use = .test Poll.marker ∨ use = .wait Poll.marker := by
  obtain ⟨_,_,rfl,_⟩ := H.own he
  obtain ⟨_,_,_,names,_⟩ := H.graph
  obtain ⟨_,_,detail⟩ := B.inspect names (.inl hr) he
  cases detail with
  | clear _ _ _ _ _ _ _ _ eq | store _ _ _ _ _ eq _ _ => cases (Access.mk.inj (Ev.acc.inj eq)).2
  | read _ _ _ eq kind =>
    cases (Access.mk.inj (Ev.acc.inj eq)).2
    exact kind

end Lachesis.AllReduce.History.Buffers

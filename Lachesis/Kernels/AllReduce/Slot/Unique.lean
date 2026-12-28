import Kernels.AllReduce.Slot.Inspect

/-! # One component at one instruction of one thread -/

namespace Lachesis.AllReduce.History.Buffers
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {B : Buffers A}
  {t u : S.Thread} {i i' d d' a a' b j r : Nat} {e f : H.E}

private theorem same_thread (H : History S C)
    (ht : t.1.val%16 < 8) (hu : u.1.val%16 < 8) (launch : t.1.val = u.1.val)
    (x : row (S:=S) C t = row (S:=S) C u)
    (l : lane (S:=S) C t = lane (S:=S) C u) : t = u := by
  have hn : rows (S:=S) C t = rows (S:=S) C u := by rw [rows,rows,launch]
  unfold row at x
  unfold lane at l
  rw [hn] at x l
  have := (dims H ht).2.2.2.1
  have := (dims H hu).2.2.2.1
  apply thread_ext launch _ (by omega)
  have hz : t.2.1.val / rows (S:=S) C u = u.2.1.val / rows (S:=S) C u := by omega
  exact Nat.ext_div_mod (n:=rows (S:=S) C u) hz x

theorem StoreAt.unique {hp : t.1.val%16 < 8} {hu : u.1.val%16 < 8}
    (h : StoreAt B t hp i d r b a) (h' : StoreAt B u hu i' d' r b a')
    (call : t.1.val/16 = u.1.val/16) : t = u ∧ i = i' ∧ d = d' := by
  obtain ⟨_,p⟩ := h.route
  obtain ⟨_,p'⟩ := h'.route
  obtain ⟨src,eq⟩ := p.unique H.contract p'
  subst a'
  have launch : t.1.val = u.1.val := by omega
  obtain ⟨_,ht,_,_,lt⟩ := dims H hp
  obtain ⟨_,hx,_,_,lx⟩ := dims H hu
  cases h with
  | shard pos word own kind off =>
    cases h' with
    | sum => omega
    | shard pos' word' own' _ off' =>
      obtain ⟨_,x,l,w⟩ := H.contract.shard_unique ht (Nat.mod_lt _ (by decide : 0 < 8)) lt word hx
        (Nat.mod_lt _ (by decide : 0 < 8)) lx word' (own.symm.trans own') (off.symm.trans off')
      obtain rfl := same_thread H hp hu launch x l
      exact ⟨rfl,pos.trans pos'.symm,w⟩
  | sum last comp word own kind off =>
    cases h' with
    | shard => omega
    | sum last' comp' word' _ _ off' =>
      obtain ⟨_,x,l,w⟩ := H.contract.slot_unique (p:=1) (p':=1) (by decide) ht lt word
        (by decide) hx lx word' (off.symm.trans off')
      obtain rfl := same_thread H hp hu launch x l
      obtain ⟨_,last⟩ := last
      obtain ⟨_,last'⟩ := last'
      exact ⟨rfl,(Prod.mk.inj (Option.some.inj (last.symm.trans last'))).1,by omega⟩

theorem clear_position {hp : t.1.val%16 < 8} {part : Bool} {v : Val}
    (given : (B.worker t hp).Given (t.1.val/16))
    (mem : (i,Clear.erase t.1.val (t.1.val%8) b v) ∈ B.sweep t hp part) :
    ∃ k w, part.toNat < (C.prior (t.1.val/16)).parts ∧
      Calls.stride (rows (S:=S) C t) (row (S:=S) C t) (lane (S:=S) C t) k <
        ((C.prior (t.1.val/16)).due part.toNat+15)/16 ∧ w < 4 ∧
      b = (C.prior (t.1.val/16)).clearBase part.toNat +
        4*Calls.word (((C.prior (t.1.val/16)).due part.toNat+15)/16)
          (Calls.stride (rows (S:=S) C t) (row (S:=S) C t) (lane (S:=S) C t) k) w := by
  obtain ⟨k,w,_,active,lt,hw,eq⟩ := (B.swept t hp part).uses H.contract given mem
  refine ⟨k,w,active,lt,hw,?_⟩
  simp only [Clear.erase,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,Access.mk.injEq,
    and_true] at eq
  have first := congrArg (fun l : List Location => l[0]?) eq.1
  simpa [heapBytes,worker,lane] using first

variable (B)

include B

theorem send_once (he : H.slotSend j r b e) (hf : H.slotSend j r b f) : e = f := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  obtain ⟨t,hp,i,d,a,_,me,ce,src,_⟩ := B.sent hn he
  obtain ⟨u,hu,i',d',a',_,mf,cf,dst,_⟩ := B.sent hn hf
  obtain ⟨rfl,rfl,rfl⟩ := src.unique dst (ce.trans cf.symm)
  exact inj (me.trans mf.symm)

theorem clear_once (he : H.slotClear j r b e) (hf : H.slotClear j r b f) : e = f := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  obtain ⟨t,hp,i,p,v,me,rfl,rfl,g,h,_⟩ := B.erased hn he
  obtain ⟨u,hu,i',p',v',mf,call,rank,g',h',_⟩ := B.erased hn hf
  have launch : t.1.val = u.1.val := by omega
  obtain ⟨_,_,ap,lt,hw,off⟩ := clear_position g h
  rw [rank] at h'
  obtain ⟨_,_,ap',lt',hw',off'⟩ := clear_position g' h'
  have hn' : rows (S:=S) C u = rows (S:=S) C t := by rw [rows,rows,launch]
  rw [call] at ap' lt' off'
  rw [hn'] at lt' off'
  obtain ⟨eq,same⟩ := H.contract.clear_unique (List.getElem?_eq_some_iff.mp (H.contract.row_at t.1)).1.le
    ap (Calls.word_lt lt hw) ap' (Calls.word_lt lt' hw') (off.symm.trans off')
  rw [←eq] at lt' same
  obtain ⟨k,-⟩ := Calls.word_unique lt lt' hw hw' same
  obtain ⟨x,l,_⟩ := Calls.stride_unique (dims H hp).1 (dims H hp).2.2.2.2
    ((dims H hu).1.trans_eq hn') (dims H hu).2.2.2.2 k
  obtain rfl := same_thread H hp hu launch x l
  obtain rfl : p = p' := by cases p <;> cases p' <;> simp_all
  obtain rfl := (B.swept t hp p).once H.contract g h h'
  exact inj (me.trans mf.symm)

end Lachesis.AllReduce.History.Buffers

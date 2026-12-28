import Kernels.AllReduce.Ring.Local

/-! # The reader and clearer of each prior use have actually run -/

namespace Lachesis.AllReduce.History.Slots
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} (B : H.Slots)
  {i j r b s a l : Nat} {x y : H.E}

theorem test (hr : r < 8) (u : Route C i r b s a l)
    (done : ∀ t : S.Thread, t.1.val = l → ∃ q k e, H.X.ev e = .own t q k .exit) :
    ∃ x, B.read i r b x ∧ H.X.rv x ≠ .num (2^31) := by
  have n := u.active
  cases u with
  | shard row source lane word owner eq =>
    subst r b
    obtain ⟨t,⟨idx,tx,ty⟩,-⟩ := H.contract.push_thread n hr row lane
    obtain ⟨q,k,e,he⟩ := done t idx
    exact B.shard_test n row lane source word idx tx ty he
  | sum row lane word eq =>
    subst b
    obtain ⟨t,⟨idx,tx,ty⟩,-⟩ := H.contract.norm_thread n hr row lane
    obtain ⟨q,k,e,he⟩ := done t idx
    exact B.sum_test n hr row lane word idx tx ty he

/-- Invert the division of work in the clear loops. The row count used
for the stride can be very different from the one that made `Due`. -/
theorem wipe (hr : r < 8) (hj : j < C.rows.length) (al : b%4 = 0) (d : Due (C.prior j) b)
    (done : ∀ t : S.Thread, t.1.val = push j r → ∃ q k e, H.X.ev e = .own t q k .exit) :
    ∃ x, B.clear j r b x := by
  have n := List.getElem?_eq_getElem hj
  have pos : 0 < C.rows[j] := lt_of_lt_of_le (by decide)
    (H.contract.rows _ (List.getElem_mem hj)).1
  obtain ⟨p,hp,y,hy,rfl⟩ := H.contract.clear_cover hj.le al d
  obtain ⟨z,hz,w,hw,rfl⟩ := Calls.word_cover hy
  obtain ⟨row,hrow,lane,hlane,i,offset⟩ := Calls.stride_cover pos z
  obtain ⟨t,⟨idx,tx,ty⟩,-⟩ := H.contract.push_thread n hr hrow hlane
  obtain ⟨q,k,e,he⟩ := done t idx
  rw [←offset]
  exact B.cleared n hr hrow hlane hp hw (by rwa [offset]) idx tx ty he

private theorem used (hr : r < 8) (hx : B.send i r b x) (hy : B.clear j r b y) (ij : i < j) :
    ∃ e, B.read i r b e ∧ H.X.rv e ≠ .num (2^31) := by
  obtain ⟨_,_,_,u,-⟩ := B.post hr hx
  have loc := u.receiver
  refine B.test hr u (fun t ht => (B.erase hr hy).done B.released ?_ ?_)
  all_goals unfold push norm at loc; unfold push; omega

private theorem cleaned (hr : r < 8) (al : b%4 = 0)
    (hx : B.send i r b x) (hy : B.read j r b y) (ij : i < j) :
    ∃ c, B.clear (i+1) r b c := by
  obtain ⟨_,_,_,u,-⟩ := B.post hr hx
  obtain ⟨_,_,_,v,p⟩ := B.poll hr hy
  have loc := v.receiver
  have same := (u.phase H.contract).trans (v.phase H.contract).symm
  have := (List.getElem?_eq_some_iff.mp v.active).1
  refine B.wipe hr (by omega) al u.due (fun t ht => p.done B.released ?_ ?_)
  all_goals unfold push norm at loc; unfold push at ht; omega

private theorem first (hr : r < 8) (hb : b < 3*C.size) (al : b%4 = 0)
    (hx : B.read i r b x) :
    ((∀ l ∈ globalBytes r b 4, ∃ w, H.X.IsInit w ∧ H.X.rf w l x) → H.X.rv x = .num (2^31)) ∨
      ∃ c, B.clear 0 r b c ∧ 0 < i := by
  obtain ⟨_,_,_,u,p⟩ := B.poll hr hx
  by_cases d : Due C b
  · have due : Due (C.prior 0) b := by rwa [C.prior_zero]
    have := H.contract.due_phase (Nat.zero_le _) due
    have := u.phase H.contract
    have pos : 0 < i := by omega
    have := (List.getElem?_eq_some_iff.mp u.active).1
    have loc := u.receiver
    unfold push norm at loc
    obtain ⟨c,hc⟩ := B.wipe hr (by omega) al due
      (fun t ht => p.done B.released (by unfold push at ht; omega) (by unfold push at ht; omega))
    exact .inr ⟨c,hc,pos⟩
  · exact .inl (globalBytes.read_init H.graph H.ok (B.read_op hx).1 p.fp
      ((H.contract.empty _ hr _ hb).2 al d) (by decide))

/-- Local facts for the history of any aligned word. -/
theorem good (hr : r < 8) (hb : b < 3*C.size) (al : b%4 = 0) : (B.word r b).Good H.X where
  length := globalBytes.length r b 4
  bytes := globalBytes.eight H.graph
  writes := B.writes hr hb al
  pushes _ _ h := by
    obtain ⟨w,ni,v⟩ := B.send_op h
    obtain ⟨_,_,_,-,p⟩ := B.post hr h
    exact ⟨w,ni,p.fp,v⟩
  clears _ _ h := ⟨(B.clear_op h).1,(B.clear_op h).2,(B.erase hr h).fp,B.marker hr hb al h⟩
  reads _ _ h := by
    obtain ⟨_,_,_,-,p⟩ := B.poll hr h
    exact ⟨(B.read_op h).1,(B.read_op h).2,p.fp⟩
  strong := B.strong hr
  fill _ _ h := by
    rcases h with hp | hx
    · obtain ⟨_,_,_,u,-⟩ := B.post hr hp
      exact u.phase H.contract
    · obtain ⟨_,_,_,u,-⟩ := B.poll hr hx
      exact u.phase H.contract
  erase _ _ h := B.clear_phase hr h
  push_once _ _ _ := B.send_once
  clear_once _ _ _ := B.clear_once
  sender _ _ _ _ := B.sender hr
  owner _ _ _ _ := B.owner hr
  read_clear _ _ _ _ := B.read_clear hr
  clear_read _ _ _ _ := B.clear_read hr
  first _ _ := B.first hr hb al
  used _ _ _ _ := B.used hr
  cleaned _ _ _ _ := B.cleaned hr al

end Lachesis.AllReduce.History.Slots

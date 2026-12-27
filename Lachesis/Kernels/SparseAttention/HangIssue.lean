import Kernels.SparseAttention.HangHouse

/-! # Reaching warp two's permit release and the CTA startup barrier

Recover the two allocator operations on the leader from their
meetings. A partial execution which has reached the startup barrier
must already contain both of them. -/

namespace Lachesis.SparseAttention.History
open Front Warp Exec Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j m : Nat} {r : Rec} {v : Told} {q : Pick}

theorem grant_seen (hw : wp t = 2) (zero : ln t = 0) (past : H.Past t i)
    (hr : (H.runs t)[i]? = some r) (shape : r = releaseRecord t v ∨ r = (releaseRecord t v).fail) :
    ∃ j u y x, (H.runs t)[j]? = some (grantRecord t u y) ∧
      H.X.ev x = .own t (t,j) 2 (.acc ⟨[.alloc t.1 1],.rmw .weak (.alloc (y.num 0) 16)
        (some (.wait (.room 16))) (u.own 2)⟩) ∧
      ((Cond.room 16).eval (u.own 2) = some true → (u.own 2).fits (y.num 0) 16) := by
  have meet : MeetR r (.meet t.1 (wp t) full 4) ⟨124,0⟩ v.ins := by
    refine ⟨0,0,?_⟩
    rcases shape with rfl|rfl <;> rfl
  have cnt := (Loc.meet.inj (H.count hr meet).choose_spec).2.2.2
  obtain ⟨j,le,c⟩ := H.reserve t hw hr meet past (by omega)
  obtain ⟨l,x,_,hi,_,count,hl,node,_⟩ := c.seek le hr (meet_visible meet)
  have lt : l < i := by rcases hi.eq_or_lt with rfl|lt <;> omega
  have clean := (H.grant_ok hw hl node (past l lt)).1
  have eq := node.2.2.2.1
  rw [eq] at clean
  rw [eq,(Tree.meetRecord_ok clean).2.2.2] at hl
  obtain ⟨a,ha⟩ := past l lt l le_rfl (p := 2) (q := 0)
    (z := .acc ⟨[.alloc t.1 1],.rmw .weak (.alloc (x.pick.num 0) 16)
      (some (.wait (.room 16))) (x.told.own 2)⟩)
    (by rw [own_at hl]; simp [Tree.met,Tree.allocTail,zero])
  exact ⟨l,_,_,a,hl,ha,(node.2.2.2.2 zero).2⟩

theorem permit_seen (hw : wp t = 2) (zero : ln t = 0) (past : H.Past t i) (en : H.Entered t i) :
    ∃ j v x, j < i ∧ (H.runs t)[j]? = some (releaseRecord t v) ∧
      H.X.ev x = .own t (t,j) 2
        (.acc ⟨[.alloc t.1 1],.rmw .weak (.relinquish 0) none (v.own 2)⟩) := by
  obtain ⟨m,y,hm,hr⟩ := en
  have meet := bar_meet t m y
  have cnt := (Loc.meet.inj (H.count hr meet).choose_spec).2.2.2
  have large : 5 ≤ m := by
    obtain ⟨x,he,site,_⟩ := (agenda_script H t).offers m hr meet past
    by_contra! small
    rw [agenda,hw,List.getElem?_append_left
      (by exact Nat.lt_succ_of_le (by change m ≤ 5; omega))] at he
    change 125 = x.pc at site
    interval_cases m <;> simp [introCalls,grantCalls] at he <;> subst x <;> contradiction
  obtain ⟨j,le,c⟩ := H.warp_gate hw hr meet past (by omega)
  obtain ⟨l,x,_,hi,_,count,hl,node,after⟩ := c.seek le hr (meet_visible meet)
  have lt : l < i := by rcases hi.eq_or_lt with rfl|lt <;> omega
  have ok := clean_call (H.warpOffers hw) hl node (past l lt)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have receive : H.Cursor t (l+1) 4 (H.receive t) := after ok
  obtain ⟨b,u,lb,hi,_,ct,hb,load,next⟩ := receive.seek lt hr (meet_visible meet)
  have bt : b < i := by rcases hi.eq_or_lt with rfl|lt <;> omega
  have eq : u.recd = ⟨[[.acc ⟨handle t.1,.read .weak .ret (u.told.own 0)⟩]],[]⟩ :=
    load.2.2.2
  have val := received hw hl node.2.2.2 ok lb (past b bt) (hb.trans (congrArg some eq))
  have good : u.Good := by
    refine ⟨by rw [eq]; rfl,?_⟩
    rw [load.2.1]
    intro n hn
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
    unfold values
    rw [val]; rfl
  have rel : H.Cursor t (b+1) 4 (Tree.relinquish t 124 (H.launch t)) := next good
  obtain ⟨j,z,_,hi,_,ct,hj,nod,_⟩ := rel.seek bt hr (meet_visible meet)
  have jt : j < i := by rcases hi.eq_or_lt with rfl|lt <;> omega
  have officers : H.PastOffers t 4 (agrees (some (.fixed 124 0))) := by
    have off : H.PastOffers t 4 (agrees (H.agenda t)[4]?) := (agenda_script H t).offers 4
    rw [agenda,hw,List.getElem?_append_left (by decide : 4 < (introCalls 2).length)] at off
    exact @off
  have clean := (clean_call (fixed_offers officers) hj nod (past j jt)
    (fun _ heard => arg_agrees heard (fun _ _ e => congrArg Offer.arg e))
    (fun _ _ => by split <;> rfl)).1
  have he : z.recd = Tree.meetRecord t 4 124 0 false (ArgOk 0 z.told.ins)
      (if ln t = 0 then
        [[.acc ⟨[.alloc t.1 1],.rmw .weak (.relinquish 0) none (z.told.own 2)⟩]]
      else []) true z.told := nod.2.2.2
  rw [he] at clean
  rw [he,(Tree.meetRecord_ok clean).2.2.2,ite_eq_left zero] at hj
  obtain ⟨a,ha⟩ := past j jt j le_rfl (p := 2) (q := 0)
    (z := .acc ⟨[.alloc t.1 1],.rmw .weak (.relinquish 0) none (z.told.own 2)⟩)
    (by rw [own_at hj]; rfl)
  exact ⟨j,z.told,a,jt,hj,ha⟩

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.permit_seen

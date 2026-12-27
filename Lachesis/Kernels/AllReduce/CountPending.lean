import Kernels.AllReduce.CountStall

/-! # The only possible wait after the grid wait

It belongs to the captain, at the blocking stage of the counter spin. Once the lane zeros are past their increments, that stage cannot be blocked. -/

namespace Lachesis.AllReduce.Stall
open Front Exec
variable {S : Launches} {C : Calls} (σ : Stall S C) (A : σ.H.Control)
    {j n r i k : Nat} {t : S.Thread} {b : σ.E} {x : Ev Location}

private theorem not_write {a : Access Location Empty .thread}
    {ls : List (List Location)} {xs : List Nat} {stage}
    (block : a.op.blocks) (hk : (writeVec ls .weak 4 xs).own[k]? = some stage)
    (mem : Ev.acc a ∈ stage) : False := by
  cases k <;> simp [writeVec] at hk
  subst stage
  obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp mem
  cases eq
  cases block

private theorem tail_wait (hn : 8 ≤ t.1.val%16)
    (wait : σ.X.WaitsAt σ.D b) (hb : σ.X.ev b = .own t (t,i) k x)
    (lo : A.grid t ≤ i) :
    t.2.1.val = 0 ∧ t.2.2.val = 0 ∧ i = A.grid t+29 ∧
      x = .acc ⟨heapBytes t.1.val 8 32 4,
        .read (.strong .relaxed .sys) (.wait (.cmp .lt 32 false (C.rows.getD (t.1.val/16) 0) true))
          ((A.reply t).own 1)⟩ := by
  obtain ⟨m,w⟩ := (A.norm t hn).2.2.2
  have hi := A.before_end hn (σ.wait_seen (A.path t) wait hb)
  obtain ⟨j,hj⟩ := σ.wait_own (A.path t) wait hb
  obtain ⟨stage,hk,hx⟩ := Option.bind_eq_some_iff.mp hj
  have block := wait.2.1
  cases x <;> simp [blocks,acc?,hb] at block
  rename_i a
  have bl : a.op.blocks := by cases a with | mk l op => cases op <;> exact block
  have mem := List.mem_of_getElem? hx
  rcases (w.path.at_step lo hi).2 with empty | act
  · simp [empty] at hk
  simp only [Norm.tail,List.mem_cons,Prod.mk.injEq] at act
  rcases act with ⟨_,eq⟩|act
  · cases k <;> simp [eq] at hk
    subst stage; simp at mem
  by_cases cap : t.2.1.val = 0 ∧ t.2.2.val = 0
  · simp only [ite_eq_left cap,Norm.collect,Norm.write,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false,Prod.mk.injEq] at act
    rcases act with ((⟨_,eq⟩|⟨_,eq⟩|⟨pos,eq⟩|⟨_,eq⟩)|(⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩))|⟨_,eq⟩ <;>
      rw [eq] at hk
    · cases k <;> simp [argumentRead] at hk
      subst stage
      obtain rfl := Ev.acc.inj (List.mem_singleton.mp mem)
      cases bl
    · cases k <;> simp [argumentRead] at hk
      subst stage
      obtain rfl := Ev.acc.inj (List.mem_singleton.mp mem)
      cases bl
    · rcases k with _|_|k <;> simp [Norm.countRead] at hk
      · subst stage
        obtain rfl := Ev.acc.inj (List.mem_singleton.mp mem)
        cases bl
      · subst stage
        exact ⟨cap.1,cap.2,pos,List.mem_singleton.mp mem⟩
    · cases k <;> simp at hk
      subst stage; simp at mem
    · exact (not_write bl hk mem).elim
    · exact (not_write bl hk mem).elim
    · exact (not_write bl hk mem).elim
    · cases k <;> simp at hk
      subst stage; simp at mem
  · simp only [ite_eq_right cap,List.mem_singleton,Prod.mk.injEq] at act
    cases k <;> simp [act.2] at hk
    subst stage; simp at mem

theorem no_count (hr : r < 8) (row : C.rows[j]? = some n)
    (round : σ.Round (2*j+1))
    (advanced : ∀ u : S.Thread, u.1.val = norm j r → u.2.2.val = 0 →
      ∀ b p k x, σ.X.WaitsAt σ.D b → σ.X.ev b = .own u (u,p) k x → entry u.1.val+52 < p)
    (ht : t.1.val = norm j r) (wait : σ.X.WaitsAt σ.D b)
    (hb : σ.X.ev b = .own t (t,i) k x) (lo : A.grid t ≤ i) : False := by
  have hn : 8 ≤ t.1.val%16 := by unfold norm at ht; omega
  have idx : t.1.val/16 = j := by unfold norm at ht; omega
  obtain ⟨hc,hu,rfl,rfl⟩ := σ.tail_wait A hn wait hb lo
  rw [idx,show C.rows.getD j 0 = n by simp [row]] at hb
  refine σ.count (A.counter r hr) row round (fun u h l => σ.advanced_lane A hr h l (advanced u h l))
    ht wait hb ?_
  rintro z ⟨u,eu,cu,lu,ez⟩
  have same : u = t := thread_ext (eu.trans ht.symm) (cu.trans hc.symm) (lu.trans hu.symm)
  subst u
  obtain ⟨_,_,_,_,ro,_⟩ := σ.hx.upTo
  exact Prog.po_own ro hb (σ.hp.own_iff.mp ez) (.inl (by omega))

end Lachesis.AllReduce.Stall
#print axioms Lachesis.AllReduce.Stall.no_count

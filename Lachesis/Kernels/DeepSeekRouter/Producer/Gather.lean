import Kernels.DeepSeekRouter.Producer.Groups

/-! # Four guarded shared lookups per lane

The guard on each group excludes every nonphysical group. Its
fallback is negative infinity, with the original candidate tag. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {S : Launches} {a b : Launched} {t : S.Thread}
    {T : LaneTrack (S := S) t} {i j : Nat} {rs : Acts}

private theorem on_hit {pc : Nat} {b : Regs} {r : Pair}
    (y : Member r) (h : r.value < 8)
    (p : W T g i (j+12) pc 15 b (rs ++ [(j+11,
      read (sharedWord (S:=S) t (256+memberId t r)) y.reply)])) :
    W T g i (nextMember r j) pc 15 b (rs ++ y.events (S:=S) t j) := by
  simp only [nextMember,Member.events,ite_eq_left h]
  exact p

private theorem on_miss {pc : Nat} {b : Regs} {r : Pair}
    (y : Member r) (h : ¬r.value < 8)
    (p : W T g i (j+8) pc 15 b rs) :
    W T g i (nextMember r j) pc 15 b (rs ++ y.events (S:=S) t j) := by
  simp only [nextMember,Member.events,ite_eq_right h,List.append_nil]
  exact p

private theorem id_eq (t : S.Thread) (r : Pair) :
    AluOp.apply (.madLo 32) [32,r.value,lane t] = memberId t r := by
  have h := r.value_lt
  rw [a_mad]
  exact Nat.mod_eq_of_lt (by unfold lane; omega)

private theorem guarding (r : Pair) :
    AluOp.apply (.setp .lt 32 true) [r.value,8] = if r.value < 8 then 1 else 0 := by
  have h := r.value_lt
  rw [a_lts,toInt_small (by omega),toInt_small (by decide)]
  simp [ind]

set_option maxHeartbeats 400000 in
private theorem readA (H : History g S a b) (ht : t.1.val = 0)
    (d : Groups t)
    (p : W T g i j 243 15 (memberBase t d ) rs) :
    ∃ u : Member d.a, W T g i (nextMember d.a (j+0)) 255 15
      (memberA t d u) (rs ++ u.events (S:=S) t (j+0)) := by
  producer_alu p 1
  have p := p.pin (id_eq t d.a)
  producer_alu p 2
  have p := p.pin (guarding d.a)
  by_cases h : d.a.value < 8
  · rw [ite_eq_left h] at p
    producer_alu p 4
    have p := p.branch rfl site_ok rfl
    producer_alu p 3
    have he : 256 + memberId t d.a < 520 := by unfold memberId lane; omega
    obtain ⟨z,s,hs,_,p⟩ := p.load rfl site_ok
      (congrArg some (shared_address he)) (shared_bytes H ht he)
    refine ⟨⟨z,s,by rw [ite_eq_left h]; exact hs⟩,?_⟩
    apply on_hit _ h
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ite_eq_right h] at p
    producer_alu p 4
    have p := p.branch rfl site_ok rfl
    refine ⟨⟨.leftover,4286578688,by rw [ite_eq_right h]⟩,?_⟩
    apply on_miss _ h
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

set_option maxHeartbeats 400000 in
private theorem readB (H : History g S a b) (ht : t.1.val = 0)
    (d : Groups t) (u : Member d.a)
    (p : W T g i j 255 15 (memberA t d u) rs) :
    ∃ v : Member d.b, W T g i (nextMember d.b (j+1)) 268 15
      (memberB t d u v) (rs ++ v.events (S:=S) t (j+1)) := by
  producer_alu p 1
  have p := p.pin d.b.xor_value
  producer_alu p 1
  have p := p.pin (id_eq t d.b)
  producer_alu p 2
  have p := p.pin (guarding d.b)
  by_cases h : d.b.value < 8
  · rw [ite_eq_left h] at p
    producer_alu p 4
    have p := p.branch rfl site_ok rfl
    producer_alu p 3
    have he : 256 + memberId t d.b < 520 := by unfold memberId lane; omega
    obtain ⟨z,s,hs,_,p⟩ := p.load rfl site_ok
      (congrArg some (shared_address he)) (shared_bytes H ht he)
    refine ⟨⟨z,s,by rw [ite_eq_left h]; exact hs⟩,?_⟩
    apply on_hit _ h
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ite_eq_right h] at p
    producer_alu p 4
    have p := p.branch rfl site_ok rfl
    refine ⟨⟨.leftover,4286578688,by rw [ite_eq_right h]⟩,?_⟩
    apply on_miss _ h
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

set_option maxHeartbeats 400000 in
private theorem readC (H : History g S a b) (ht : t.1.val = 0)
    (d : Groups t) (u : Member d.a) (v : Member d.b)
    (p : W T g i j 268 15 (memberB t d u v) rs) :
    ∃ w : Member d.c, W T g i (nextMember d.c (j+1)) 281 15
      (memberC t d u v w) (rs ++ w.events (S:=S) t (j+1)) := by
  producer_alu p 1
  have p := p.pin d.c.xor_value
  producer_alu p 1
  have p := p.pin (id_eq t d.c)
  producer_alu p 2
  have p := p.pin (guarding d.c)
  by_cases h : d.c.value < 8
  · rw [ite_eq_left h] at p
    producer_alu p 4
    have p := p.branch rfl site_ok rfl
    producer_alu p 3
    have he : 256 + memberId t d.c < 520 := by unfold memberId lane; omega
    obtain ⟨z,s,hs,_,p⟩ := p.load rfl site_ok
      (congrArg some (shared_address he)) (shared_bytes H ht he)
    refine ⟨⟨z,s,by rw [ite_eq_left h]; exact hs⟩,?_⟩
    apply on_hit _ h
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ite_eq_right h] at p
    producer_alu p 4
    have p := p.branch rfl site_ok rfl
    refine ⟨⟨.leftover,4286578688,by rw [ite_eq_right h]⟩,?_⟩
    apply on_miss _ h
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

set_option maxHeartbeats 400000 in
private theorem readD (H : History g S a b) (ht : t.1.val = 0)
    (d : Groups t) (u : Member d.a) (v : Member d.b) (w : Member d.c)
    (p : W T g i j 281 15 (memberC t d u v w) rs) :
    ∃ x : Member d.d, W T g i (nextMember d.d (j+1)) 294 15
      (memberD t d u v w x) (rs ++ x.events (S:=S) t (j+1)) := by
  producer_alu p 1
  have p := p.pin d.d.xor_value
  producer_alu p 1
  have p := p.pin (id_eq t d.d)
  producer_alu p 2
  have p := p.pin (guarding d.d)
  by_cases h : d.d.value < 8
  · rw [ite_eq_left h] at p
    producer_alu p 4
    have p := p.branch rfl site_ok rfl
    producer_alu p 3
    have he : 256 + memberId t d.d < 520 := by unfold memberId lane; omega
    obtain ⟨z,s,hs,_,p⟩ := p.load rfl site_ok
      (congrArg some (shared_address he)) (shared_bytes H ht he)
    refine ⟨⟨z,s,by rw [ite_eq_left h]; exact hs⟩,?_⟩
    apply on_hit _ h
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · rw [ite_eq_right h] at p
    producer_alu p 4
    have p := p.branch rfl site_ok rfl
    refine ⟨⟨.leftover,4286578688,by rw [ite_eq_right h]⟩,?_⟩
    apply on_miss _ h
    exact p.keep _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem gather (H : History g S a b) (ht : t.1.val = 0)
    (d : Groups t) (p : W T g i j 242 15 (selectedRegs t d.a d.b d.c d.d) rs) :
    ∃ z : Gather d, W T g i (sortAt d j) 294 15 (memberD t d z.u z.v z.w z.x)
      (rs ++ z.events g j) := by
  have p := p.getPair H ht 192 rfl site_ok rfl (by decide) (by decide)
    H.contract.selectArgs.groups.2.1 H.contract.selectArgs.groups.2.2
  obtain ⟨u,p⟩ := readA H ht d p
  obtain ⟨v,p⟩ := readB H ht d u p
  obtain ⟨w,p⟩ := readC H ht d u v p
  obtain ⟨x,p⟩ := readD H ht d u v w p
  refine ⟨⟨u,v,w,x⟩,?_⟩
  simp only [Gather.events,← List.append_assoc]
  exact p

end Lachesis.Router.Producer

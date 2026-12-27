import Kernels.AllReduce.Bar.Here

/-! # Blocking stages in the norm before its grid wait

The async group waits are ordinary thread events. Only the sum checks, warp arrivals' tests and CTA arrivals' tests can block in this part. -/

namespace Lachesis.AllReduce.Norm
open Front

variable {S : Launches} {C : Calls} {t : S.Thread} {p : Fin S.launches.length}
    {i j k o m x r u : Nat} {a : Access Location Empty .thread}
    {v : Told} {rc : Record}

private def Free (rc : Record) : Prop :=
  ∀ st ∈ rc.own, ∀ b, Ev.acc b ∈ st → b.op.blocks = false

private theorem Free.read {ls} {sm} : Free (readVec ls sm v) := by
  intro st hs b hb
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨_,_⟩,_,h⟩ := List.mem_map.mp hb
  cases h
  rfl

private theorem Free.write {ls} {sm} {xs} : Free (writeVec ls sm k xs) := by
  intro st hs b hb
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨_,_⟩,_,h⟩ := List.mem_map.mp hb
  cases h
  rfl

private theorem Free.loads {f notify d e}
    (h : (i,rc) ∈ loadActs (S:=S) p C j r x u o f notify d e) : Free rc := by
  simp only [loadActs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|
    ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  all_goals first | exact read | simp [Free,argumentRead,copied,Op.blocks]

private theorem Free.save_row {V} (h : (i,rc) ∈ save j x u k V) : Free rc := by
  simp only [save,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact write
  · simp [Free]

private theorem Free.row {f g R}
    (h : (i,rc) ∈ rowActs (S:=S) p C j r x u o f g R) : Free rc := by
  simp only [rowActs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  all_goals first | exact read | exact write | simp [Free,argumentRead,Op.blocks]

private theorem Free.out {f R}
    (h : (i,rc) ∈ outActs (S:=S) p C j r x u o f R) : Free rc := by
  simp only [outActs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  all_goals first | exact read | exact write | simp [Free,argumentRead,Op.blocks]

private theorem Free.contra (h : Free rc)
    (hit : Record.Has rc k (.acc a)) (block : a.op.blocks) : False := by
  obtain ⟨st,hs,ha⟩ := hit.mem
  exact Bool.false_ne_true ((h _ hs _ ha).symm.trans block)

private def WarpWait (t : S.Thread) (k : Nat) (a : Access Location Empty .thread) : Prop :=
  ∃ m v, k = 1 ∧ a = ⟨[(S.prog.env t).meet full m],.read .weak (.wait (.reached 32)) v⟩

private theorem bar_wait (d : CtaBar)
    (hit : Record.Has (barrier (S:=S) t d.meeting v) k (.acc a))
    (block : a.op.blocks) : WarpWait (S:=S) t k a ∨ k = 3 := by
  rcases Nat.lt_or_ge k 2 with lt|ge
  · obtain ⟨j,h⟩ := hit
    rw [d.stages] at h
    rcases k with _|_|k
    · rcases j with _|_|j
      · cases Option.some.inj h
      · cases Option.some.inj h
        cases block
      · contradiction
    · cases j with
      | zero =>
        cases Option.some.inj h
        exact .inl ⟨d.meeting,_,rfl,rfl⟩
      | succ => contradiction
    · omega
  · rcases d.later hit ge with ⟨_,eq⟩|⟨rfl,_⟩
    · cases eq
      cases block
    · exact .inr rfl

private theorem exchange_wait {b}
    (hit : Record.Has (exchange (S:=S) t m b x v) k (.acc a))
    (block : a.op.blocks) : WarpWait (S:=S) t k a := by
  obtain ⟨j,h⟩ := hit
  unfold exchange at h
  split at h <;> rcases k with _|_|_|k <;> rcases j with _|_|j <;>
    first | contradiction | cases Option.some.inj h
  all_goals first | exact ⟨m,_,rfl,rfl⟩ | cases block

private theorem shuffle_wait {b y R z}
    (mem : (i,rc) ∈ shuffle (S:=S) t j m b y R z)
    (hit : Record.Has rc k (.acc a)) (block : a.op.blocks) :
    j ≤ i ∧ WarpWait (S:=S) t k a := by
  simp only [shuffle,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    exact ⟨by omega,exchange_wait hit block⟩

private theorem warp_wait {R g h w}
    (mem : (i,rc) ∈ warp (S:=S) t j R g h v w)
    (hit : Record.Has rc k (.acc a)) (block : a.op.blocks) :
    j ≤ i ∧ (WarpWait (S:=S) t k a ∨ i = atSync t.2.2.val (j+15) ∧ k = 3) := by
  simp only [warp,List.mem_append] at mem
  rcases mem with ((((wait|first)|sub)|bar)|read)|last
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp wait)
    exact (Free.contra (by simp [Free]) hit block).elim
  · obtain ⟨le,mt⟩ := shuffle_wait first hit block
    exact ⟨by omega,.inl mt⟩
  · unfold sharing at sub
    split at sub
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp sub)
      exact (Free.write.contra hit block).elim
    contradiction
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp bar)
    exact ⟨by unfold atSync; split <;> omega,(bar_wait .sums hit block).imp_right (And.intro rfl)⟩
  · unfold reading at read
    split at read
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp read)
      exact (Free.read.contra hit block).elim
    contradiction
  · obtain ⟨le,mt⟩ := shuffle_wait last hit block
    exact ⟨by unfold afterSync atSync at le; split_ifs at le <;> omega,.inl mt⟩

theorem Plan.blocked {H : History S C} {P : H.Prefix t} {n}
    (N : Plan P j r n x u) (hi : i < gridAt u N.saveAt)
    (hit : Record.Has (P.recd i) k (.acc a)) (block : a.op.blocks) :
    (i = entry t.1.val+48 ∨ entry t.1.val+52 < i) ∧
    ((i,P.recd i) ∈ N.tests ∨
      (∃ m v, k = 1 ∧ a = ⟨[(S.prog.env t).meet full m],.read .weak (.wait (.reached 32)) v⟩) ∨
      (i = entry t.1.val+48 ∨ i = atSync t.2.2.val (N.saveAt+61+15)) ∧ k = 3) := by
  have mem := (N.front.path.at_step (Nat.zero_le _) hi).2.resolve_left hit.ne
  simp only [List.mem_append] at mem
  rcases mem with ((((((ad|load)|arr)|poll)|save)|row)|warp)|out
  · unfold admission at ad
    split at ad
    · contradiction
    rw [(Prod.mk.inj (List.mem_singleton.mp ad)).2] at hit
    exact (Free.contra (by simp [Free]) hit block).elim
  · exact ((Free.loads load).contra hit block).elim
  · rcases List.mem_append.mp arr with first|add
    · obtain ⟨pos,eq⟩ := Prod.mk.inj (List.mem_singleton.mp first)
      rw [eq] at hit
      exact ⟨.inl pos,.inr ((bar_wait .count hit block).imp_right (And.intro (.inl pos)))⟩
    split at add
    · rw [(Prod.mk.inj (List.mem_singleton.mp add)).2] at hit
      exact (Free.contra (by simp [Free,countAdd]) hit block).elim
    contradiction
  · have lo := (N.poll.record poll).1
    exact ⟨.inr (by unfold afterArrival at lo; split_ifs at lo <;> omega),.inl poll⟩
  · exact ((Free.save_row save).contra hit block).elim
  · exact ((Free.row row).contra hit block).elim
  · obtain ⟨lo,mt⟩ := warp_wait warp hit block
    exact ⟨.inr (by unfold entry; split <;> omega),.inr (mt.imp_right fun h => ⟨.inr h.1,h.2⟩)⟩
  · exact ((Free.out out).contra hit block).elim

end Lachesis.AllReduce.Norm

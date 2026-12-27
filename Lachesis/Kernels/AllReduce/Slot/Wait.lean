import Kernels.AllReduce.Slot.Build
import Kernels.AllReduce.OrderHangAligned

/-! # A blocked push has already sent its shard

Even without knowing the turn words, a blocking access must be in
the poll. This puts it after the launch notification, hence after the
turn reads, and allows us to recover the actual turn and guarded send.
-/

namespace Lachesis.AllReduce
open Front Exec

variable {S : Launches} {C : Calls} {t : S.Thread} {i k : Nat}

namespace Push.Plan

theorem wait_test {H : History S C} {P : H.Prefix t} {j r n x y u : Nat}
    (K : Plan P j r n x y u) (hi : i < P.cut) {a : Access Location Empty .thread}
    (block : a.op.blocks) (hit : Record.Has (P.recd i) k (.acc a)) :
    x%8 = r ∧ K.mid ≤ i ∧ ∃ tests V, (i,P.recd i) ∈ tests ∧
      Poll.Result (S.prog.env t) 8 (K.w.ptr C r x (128*y+u)) tests V 8 32 := by
  obtain ⟨s,hs,ha⟩ := hit.mem
  have mem := (K.walk.path.at_step (Nat.zero_le i) (hi.trans_le (P.upper K.walk))).2.resolve_left hit.ne
  have active : (i,P.recd i) ∈ K.payload := by
    by_contra miss
    exact Bool.noConfusion ((((K.outside mem miss).2 _ hs _ ha).2 _ rfl).symm.trans block)
  simp only [payload,List.mem_append] at active
  rcases active with ((send|pre)|sums)|post
  · unfold Push.send at send
    split at send
    · rw [(Prod.mk.inj (List.mem_singleton.mp send)).2] at hs
      split at hs
      · obtain rfl := List.mem_singleton.mp hs
        obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp ha
        cases eq
        cases block
      · simp [StepOut.fail] at hs
        subst s
        contradiction
    · contradiction
  · rcases (K.cleared.quiet pre).2 _ hs _ ha with bad|⟨_,_,eq⟩
    · contradiction
    · cases eq
      cases block
  · have owner : x%8 = r := by
      by_contra wrong
      rw [K.sum.skip wrong] at sums
      contradiction
    obtain ⟨l,tests,V,R,eq,path,res,_⟩ := K.sum.owner owner
    rw [eq] at sums
    rcases List.mem_append.mp sums with mem|send
    · exact ⟨owner,(path.record mem).1,tests,V,mem,res⟩
    unfold publishSum at send
    split at send
    · rw [(Prod.mk.inj (List.mem_singleton.mp send)).2,groupStore] at hs
      split at hs
      · obtain rfl := List.mem_singleton.mp hs
        obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp ha
        cases eq
        cases block
      · simp [StepOut.fail] at hs
        subst s
        contradiction
    · contradiction
  · rcases (K.cleared'.quiet post).2 _ hs _ ha with bad|⟨_,_,eq⟩
    · contradiction
    · cases eq
      cases block

end Push.Plan

namespace Stall
open History.Buffers

variable {σ : Stall S C} {A : σ.H.Control} (B : σ.H.Buffers A) {b : σ.E}

theorem push_wait (hp : t.1.val%16 < 8) (hw : σ.Waiting t b) :
    let K := B.plan t hp
    let x := row (S:=S) C t
    let l := lane (S:=S) C t
    (B.worker t hp).Given (t.1.val/16) ∧ x%8 = t.1.val%8 ∧
      ∃ i k y tests V, σ.X.ev b = .own t (t,i) k y ∧ K.z+15 < i ∧
        (i,(A.path t).recd i) ∈ tests ∧
        Poll.Result (S.prog.env t) 8 (K.w.ptr C (t.1.val%8) x l) tests V 8 32 := by
  obtain ⟨pending,th⟩ := hw
  obtain ⟨u,q,k,y,ev⟩ := blocks_thread pending.2.1
  have eq : u = t := by simpa [thOf,ev] using th
  subst u
  obtain ⟨_,_,_,hn,_⟩ := σ.hx.upTo
  obtain ⟨i,j,rfl,idx,at_⟩ := Prog.own_name hn ev
  have block := pending.2.1
  cases y <;> simp [blocks,acc?,ev] at block
  rename_i a
  have bl : a.op.blocks := by cases a with | mk l op => cases op <;> exact block
  let K := B.plan t hp
  have hi := σ.wait_seen (A.path t) pending ev
  obtain ⟨owner,mid,tests,V,mem,res⟩ := K.wait_test hi bl (σ.wait_own (A.path t) pending ev)
  have later := K.through.trans mid
  have after : K.z+15 < i := by
    unfold Push.triggerAt Push.afterSend at later
    split at later <;> omega
  refine ⟨?_,owner,i,k,_,tests,V,ev,after,mem,res⟩
  let j := Push.triggerAt C (t.1.val%8) (row (S:=S) C t) (lane (S:=S) C t) K.w K.z
  have lt : j < i := (Nat.lt_add_of_pos_right (by decide : 0 < 7)).trans_le later
  have tick : (A.path t).recd j = ⟨[[.launchDependents K.first]],[]⟩ := by
    refine (K.walk.path.record ?_).2.2
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))))
  obtain ⟨_,at_⟩ := (A.path t).event (lt.trans hi) tick (k:=0) ⟨0,rfl⟩
  obtain ⟨e,he⟩ := σ.before_wait pending ev (.inl lt) at_
  refine B.given_at hp ⟨e,_,_,he⟩ ?_
  have early : pushRead (S:=S) C t + 1 < K.z := by
    have bound := K.early
    unfold Push.turnAt at bound
    unfold pushRead
    dsimp only
    omega
  unfold j Push.triggerAt Push.afterSend
  split <;> omega

end Stall
end Lachesis.AllReduce

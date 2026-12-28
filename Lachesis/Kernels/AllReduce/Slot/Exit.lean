import Kernels.AllReduce.Slot.Classify
import Kernels.AllReduce.Poll.Seen

/-! # Records guaranteed to be present when a thread exits -/

namespace Lachesis.AllReduce.History.Buffers
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} (B : Buffers A)
  {t : S.Thread} {k d : Nat} {e : H.E}

theorem end_push (hp : t.1.val%16 < 8) {q} (exit : H.X.ev e = .own t q k .exit) :
    (B.worker t hp).Given (t.1.val/16) ∧ (B.plan t hp).last < (A.path t).cut ∧ H.Present t := by
  obtain ⟨i,_,rfl,_⟩ := H.own exit
  obtain rfl : i = (B.plan t hp).last := Nat.succ.inj
    ((A.path t).exit_at_end (A.aligned t) exit (B.plan t hp).walk)
  refine ⟨B.given_at hp ⟨e,k,_,exit⟩ ?_,(A.path t).seen (A.aligned t) exit,(H.exit_last exit).1⟩
  have order := (B.plan t hp).order
  have bound := (B.plan t hp).through
  have lt : pushRead (S:=S) C t + 1 < (B.plan t hp).z := by
    have early := (B.plan t hp).early
    unfold Push.turnAt at early
    unfold pushRead
    dsimp only
    omega
  unfold Push.triggerAt Push.afterSend at bound
  split at bound <;> omega

theorem present (hp : t.1.val%16 < 8) {q} (exit : H.X.ev e = .own t q k .exit)
    {i m : Nat} {rc : Record} {x : Ev Location}
    (mem : (i,rc) ∈ (B.plan t hp).payload) (hit : rc.Has m x) :
    ∃ a, H.X.ev a = .own t (t,i) m x := by
  obtain ⟨_,cut,pr⟩ := B.end_push hp exit
  have h := (B.plan t hp).walk.path.record (List.mem_append_left _ ((B.plan t hp).rest mem))
  obtain ⟨_,ev⟩ := (A.path t).event (h.2.1.trans_le cut) h.2.2 hit
  exact pr ev

theorem shard_exit (hp : t.1.val%16 < 8) {q} (exit : H.X.ev e = .own t q k .exit) (hd : d < 4) :
    ∃ a, H.slotSend (t.1.val/16) (row (S:=S) C t % 8)
      (C.shardSlot (t.1.val/16) (row (S:=S) C t) (t.1.val%8) (lane (S:=S) C t) + 4*d) a ∧
      H.X.wv a = .num (Push.pair (B.plan t hp).v d) := by
  have given := (B.end_push hp exit).1
  have first : ((B.plan t hp).z+15,Push.unicast t.1.val (row (S:=S) C t%8)
      (C.shardSlot (t.1.val/16) (row (S:=S) C t) (t.1.val%8) (lane (S:=S) C t)) (B.plan t hp).v) ∈
      (B.plan t hp).payload := by
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    exact (congrArg (fun rs : Actions => (_,_) ∈ rs) (B.shard given)).mpr (List.mem_singleton_self _)
  obtain ⟨a,ev⟩ := B.present hp exit first ⟨d,Push.unicast_at _ hd⟩
  exact ⟨a,⟨by omega,t,_,_,_,_,rfl,.inl rfl,ev⟩,by rw [wv,acc?,ev]; rfl⟩

theorem sum_exit (hp : t.1.val%16 < 8) {q} (exit : H.X.ev e = .own t q k .exit)
    (owner : row (S:=S) C t%8 = t.1.val%8) :
    ∃ tests V R,
      Poll.Emitted (A.path t) tests ∧
      Poll.Result (S.prog.env t) 8
        ((B.plan t hp).w.ptr C (t.1.val%8) (row (S:=S) C t) (lane (S:=S) C t)) tests V 8 32 ∧
      PushData R ∧ PushNarrow R ∧ PushPack R ∧
      (∀ s < 8, ∀ w < 4, R (150+4*s+w) = V s w) ∧
      ∀ r < 8, ∀ w < 4, ∃ a, H.slotSend (t.1.val/16) r
        (C.sumSlot (t.1.val/16) (row (S:=S) C t) (lane (S:=S) C t) + 4*w) a ∧
        H.X.wv a = .num (bits (R 595) (32*w) 32) := by
  have given := (B.end_push hp exit).1
  obtain ⟨i,tests,V,R,eq,path,res,data,narrow,pack,link⟩ := (B.plan t hp).sum.owner owner
  replace eq := eq.trans (congrArg (tests ++ ·) (B.publish given i (R 595)))
  refine ⟨tests,V,R,⟨fun h => (path.record h).2.2,?_⟩,res,data,narrow,pack,link,?_⟩
  · intro j rc m w x mem hit
    refine B.present hp exit ?_ (show rc.Has m x from ⟨w,hit⟩)
    apply List.mem_append_left
    apply List.mem_append_right
    rw [eq]
    exact List.mem_append_left _ mem
  · intro r hr w hw
    have last : (i+20,Push.broadcast t.1.val
        (C.sumSlot (t.1.val/16) (row (S:=S) C t) (lane (S:=S) C t)) (R 595)) ∈
        (B.plan t hp).payload := by
      apply List.mem_append_left
      apply List.mem_append_right
      rw [eq]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    obtain ⟨a,ev⟩ := B.present hp exit last ⟨4*r+w,Push.broadcast_at hr hw⟩
    exact ⟨a,⟨hr,t,_,_,_,_,rfl,.inr rfl,ev⟩,by rw [wv,acc?,ev]; rfl⟩

theorem end_norm (hn : 8 ≤ t.1.val%16) {q} (exit : H.X.ev e = .own t q k .exit) :
    Poll.Emitted (A.path t) (B.norm t hn).out ∧
    Poll.Located (S.prog.env t) 1
      (fun _ => Norm.ptr C (t.1.val%8) t.2.1.val t.2.2.val (A.first t)) (sums (S:=S) C t) := by
  have cut := (B.norm t hn).exit exit
  refine ⟨Poll.Emitted.of_present (B.norm t hn).path cut (H.exit_last exit).1,?_⟩
  obtain ⟨i,rfl,rec,len,_,_⟩ := H.exit_pos exit
  have lt := (B.norm t hn).later
  have lo := (B.norm t hn).path.le
  have upper := (A.path t).le
  have neq : i ≠ entry t.1.val+20 := by
    intro eq
    have agree := (A.path t).agree i ((A.path t).seen (A.aligned t) exit)
    rw [rec,eq,(A.norm t hn).1] at agree
    have diff : 1 = 4 := congrArg (fun r : Record => (r.own.getD 0 []).length) (Option.some.inj agree)
    omega
  exact norm_locations hn (A.norm_values hn exit (by omega))

theorem tagged (P : H.Prefix t) (rs : Actions) (b : Nat) :
    Poll.Tagged P rs (heapBytes t.1.val (t.1.val%8) b 4)
      (H.slotRead (t.1.val/16) (t.1.val%8) b) :=
  by intro i rc k l use val e _ _ ev; exact ⟨by omega,t,i,k,use,val,rfl,ev⟩

end Lachesis.AllReduce.History.Buffers

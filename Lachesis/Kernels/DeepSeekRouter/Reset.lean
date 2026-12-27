import Kernels.DeepSeekRouter.Observe
import Kernels.DeepSeekRouter.Sync.BarFirst

/-! # Reset and increments of a cluster histogram word -/

namespace Lachesis.Router.Cluster
open Front Exec Lachesis.Flow Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t u : S.Thread} {i j k n r p : Nat} {a b : H.E} {l : Location} {x y : Val}

theorem add_atomic
    (ha : H.X.ev a = .own t (t,i) 0 (.acc ⟨Region.hist.word r p,addOne x⟩))
    (hb : H.X.ev b = .own u (u,j) 0 (.acc ⟨Region.hist.word r p,addOne y⟩)) :
    H.X.AtomicWith a b := by
  have dev := (H.own_device ha).trans (H.own_device hb).symm
  refine .inl ⟨.inr ⟨?_,?_⟩,?_,fun _ _ => ⟨?_,.inl ?_⟩⟩
  · simpa [ScopeIncludes,scope?,acc?,ha,addOne,Op.scope?] using dev
  · simpa [ScopeIncludes,scope?,acc?,hb,addOne,Op.scope?] using dev.symm
  · rw [proxy,proxy,ha,hb]
  · simp [SameFp,In,Region.fp ha,Region.fp hb]
  · rw [address,address,ha,hb]; rfl

theorem add_eval (ha : H.X.ev a = .own t (t,i) 0 (.acc ⟨Region.hist.word r p,addOne x⟩))
    (v : Nat) (read : H.X.rv a = .num v) : H.X.wv a = .num ((v+1)%2^32) := by
  have eq : H.X.rv a = x := by simp [rv,acc?,ha,addOne]
  obtain rfl := eq.symm.trans read
  rw [wv,acc?,ha]
  change Val.num (AluOp.apply (.add 32) [v%2^32,1] % 2^32) = _
  rw [Flow.a_add,Nat.mod_mod,Nat.mod_add_mod]

namespace Watch
variable (D : Watch H)

include D in
theorem bar_after_reset (ht : t.1.val = 1) (hi : i < (D.path t).cut) (h : H.barAt t i) : 41 < i := by
  by_contra! le
  obtain ⟨pc,m,v,r⟩ := h
  have eq := Option.some.inj (((D.path t).agree _ hi).symm.trans r)
  have mt : Warp.MeetR ((D.path t).recd i) ((S.prog.env t).meet full m) ⟨pc,0⟩ v.ins :=
    ⟨0,0,by rw [eq]; rfl⟩
  let V := D.view t ht
  have lt := strict (P:=D.path t) mt (fun _ _ h => V.cta.prior _ h) (show i < 42 by omega)
  rw [V.cta.valid.ordinal] at lt
  obtain rfl := same_step V.toPublisher.shuffle.valid (Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ lt)) hi.le mt V.toPublisher.shuffle.prior
  have six : (D.path t).recd 6 = Dispatch.ballot (S:=S) t 0 4 (warp t) V.first :=
    (V.path.path.record (by simp [headEvents,Cluster.early])).2.2
  rw [six] at eq
  cases congrArg (fun r => r.own.length) eq

include D in
theorem zero_add (ht : t.1.val = 1) (hu : u.1.val = 1) (eq : rank t = rank u)
    (ha : H.X.ev a = .own t (t,41) 0 (.acc ⟨Region.hist.word r p,.write .weak 0⟩))
    (hb : H.X.ev b = .own u (u,76) 0 (.acc ⟨Region.hist.word r p,addOne y⟩)) :
    H.X.Cause a b := by
  have lt := D.before hu hb rfl
  have first : H.barAt u 42 := ⟨40,1,(D.view u hu).block,
    ((D.path u).agree _ (show 42 < (D.path u).cut by omega)).trans (congrArg some (D.view u hu).record_block)⟩
  have idx := Nat.lt_of_le_of_lt (Nat.zero_le _) (H.barIndex_lt u first (by decide : 42 < 76))
  obtain ⟨c,arr,_,path⟩ := H.prior_arrival hb (t:=t) (Fin.ext (ht.trans hu.symm)) eq idx
    (by rw [tcgen05,hb])
  obtain ⟨m,_,atM,_,_,hc⟩ := H.bar_arrival u arr
  have hi : m < (D.path t).cut := by
    by_contra! le
    cases ((D.path t).behind (D.clear t ht) D.frame hc le).2.1
  have po := H.po ha hc (.inl (D.bar_after_reset ht hi atM))
  have before := CausalPo.ordinary po (by rw [tcgen05,ha]) (by rw [tcgen05,hc])
  refine H.ok.base_cause (before.base.trans path) (by rw [proxy,ha]) (by rw [proxy,hb]) ?_
  rw [address,address,ha,hb]; rfl

include D in
theorem unique_zero (ht : t.1.val = 1) (hu : u.1.val = 1)
    (ha : H.X.ev a = .own t (t,41) 0 (.acc ⟨Region.hist.word (rank t) (tid t),.write .weak 0⟩))
    (hb : H.X.ev b = .own u (u,41) 0 (.acc ⟨Region.hist.word (rank u) (tid u),.write .weak 0⟩))
    (eq : rank t = rank u) (word : tid t = tid u) : a = b := by
  have same := thread_ext (ht.trans hu.symm) eq word
  subst u
  have lt := D.before ht ha rfl
  have step : (D.path t).recd 41 = zero (S:=S) t :=
    ((D.view t ht).path.path.record (by simp [headEvents,cleared])).2.2
  exact H.same_event ha hb ⟨_,((D.path t).agree _ lt).trans (congrArg some step),rfl⟩

end Watch
end Lachesis.Router.Cluster

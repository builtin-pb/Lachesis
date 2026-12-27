import Kernels.AllReduce.CountEvents
import Kernels.AllReduce.CountTime

/-! # One rank's calls on word 8

A poll holds the later reset in execution precedence, as both touch the count. In a later call even an early start has the preceding norm's exit, including the thread which resets this word. -/

namespace Lachesis.AllReduce.History.Counter
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {r i j b : Nat}
variable (B : H.Counter r) {x y p a z : H.E}

theorem bounds (hx : B.tag j x) :
    75 ≤ C.rows.getD j 0 ∧ C.rows.getD j 0 ≤ 2048 := by
  obtain ⟨t,_,eq⟩ := (B.place hx).thread
  have hr := B.rank
  unfold norm at eq
  simpa only [show t.1.val / 16 = j by omega] using H.contract.bounds t.1

theorem block (ha : B.inc j b a) :
    (H.X.thOf a).map (fun t => t.2.1.val) = some b ∧ b < C.rows.getD j 0 := by
  obtain ⟨t,i,_,_,_,eq,rfl,hi,he⟩ := B.adds ha
  have hr := B.rank
  unfold norm at eq
  refine ⟨by simp [thOf,he,hi], ?_⟩
  have hc : t.2.1.val < PTX.vol S.launches[t.1].ℓ.grid := t.2.1.isLt
  rw [(H.contract.norming t.1 (by omega)).2.2.1, show t.1.val / 16 = j by omega] at hc
  simpa [PTX.vol] using hc

theorem target (hp : B.poll j p) {n : Nat} (hn : n < 2^32) (hr : H.X.rv p = .num n) :
    C.rows.getD j 0 ≤ n := by
  have := (B.bounds (.inr (.inl hp))).2
  obtain ⟨_,_,_,v,_,he⟩ := B.polls hp
  obtain rfl : v = .num n := by simpa [rv,acc?,he] using hr
  have ans := H.ok.blocks_answers he rfl
  have test : (Cond.cmp .lt 32 false (C.rows.getD j 0) true).eval (.num n) = some true := by
    simpa [Op.answers] using ans
  rwa [count_test (by omega) hn, Option.some.injEq, decide_eq_true_eq] at test

/-- The thread that resets the rank's count and rewrites its other eight words. -/
theorem _root_.Lachesis.AllReduce.History.captain (H : History S C)
    (hr : r < 8) (h : norm i r < S.launches.length) :
    ∃ u : S.Thread, u.1.val = norm i r ∧ u.2.1.val = 0 ∧ u.2.2.val = 0 := by
  let κ : Fin S.launches.length := ⟨norm i r, h⟩
  have hκ : κ.val = norm i r := rfl
  unfold norm at hκ
  obtain ⟨_,_,grid,block,_⟩ := H.contract.norming κ (by omega)
  have hc : 0 < S.launches[κ].ℓ.nctas := by
    change 0 < PTX.vol S.launches[κ].ℓ.grid
    rw [grid]
    have := (H.contract.bounds κ).1
    simp only [PTX.vol, Nat.mul_one]
    omega
  have hu : 0 < S.launches[κ].ℓ.nthreads := by
    change 0 < PTX.vol S.launches[κ].ℓ.block
    rw [block]
    decide
  exact ⟨⟨κ,⟨0,hc⟩,⟨0,hu⟩⟩,rfl,rfl,rfl⟩

theorem prior_reset (hx : B.tag j x) (lt : i < j) : ∃ z, B.reset i z := by
  obtain ⟨t,ht,eq⟩ := (B.place hx).thread
  have hr := B.rank
  have less : norm i r < norm j r := by unfold norm; omega
  obtain ⟨u,idx,c,l⟩ := H.captain hr (less.trans (eq ▸ t.1.isLt))
  unfold norm at eq idx
  obtain ⟨_,_,_,he⟩ := H.norm_exit (u := u) B.released ht (by omega) (by omega) (by omega)
  exact B.done idx c l he

theorem before_reset (hp : B.poll j p) (hz : B.reset j z) : H.X.Before p z := by
  have fp := (B.place (.inr (.inl hp))).fp
  have fz := (B.place (.inr (.inr hz))).fp
  refine .single (.inl (.inl ⟨.inl (B.poll_mem hp).2.2.2,B.later hp hz,.inr
    ⟨.inl (B.reset_mem hz).1,.inr (.inr (.inr ?_))⟩⟩))
  refine ⟨(none,Loc.heap (8+r) 32),?_⟩
  rw [In,In,fp,fz]
  exact ⟨List.Mem.head _,List.Mem.head _⟩

theorem poll_reset (hp : B.poll j p) (hz : B.reset j z) : H.X.ProxyPreserved p z := by
  have h := B.place (.inr (.inl hp))
  have g := B.place (.inr (.inr hz))
  have path := (CausalPo.ordinary (B.later hp hz) h.plain.1 g.plain.1).base
  exact path.reach.one_proxy (H.ok.base_ne path) (h.generic.trans g.generic.symm) (.inl h.generic)
    (h.address.trans g.address.symm)

theorem strong (hx : (∃ b, B.inc i b x) ∨ B.poll i x)
    (hy : (∃ b, B.inc j b y) ∨ B.poll j y) : H.X.MorallyStrong x y := by
  have wx := B.place (hx.imp_right Or.inl)
  have wy := B.place (hy.imp_right Or.inl)
  have scope {i x y} (u : (∃ b, B.inc i b x) ∨ B.poll i x) (eq : H.X.deviceOf x = H.X.deviceOf y) :
      H.X.ScopeIncludes x y := by
    rcases u with ⟨_,h⟩ | h
    · simpa only [ScopeIncludes,(B.add_mem h).2.2.1] using eq
    · simp [ScopeIncludes,(B.poll_mem h).2.2.1]
  have eq := wx.device.trans wy.device.symm
  exact ⟨.inr ⟨scope hx eq,scope hy eq.symm⟩,wx.generic.trans wy.generic.symm,fun _ _ =>
    ⟨fun l => by rw [In,In,wx.fp,wy.fp],.inl (wx.address.trans wy.address.symm)⟩⟩

/-- The successful spins which the induction may use at a given event. -/
def prior (p y : H.E) : Prop :=
  ∃ i, B.poll i p ∧ (B.reset i y ∨ ∃ j, i < j ∧ B.tag j y)

theorem time_irrefl (x : H.E) : ¬CountTime.time H.X B.prior x x := by
  apply CountTime.irrefl H.ok B.tag
  · rintro _ _ ⟨i,h,_⟩; exact ⟨i,.inr (.inl h)⟩
  · rintro _ _ ⟨i,_,h | ⟨j,_,h⟩⟩
    exacts [⟨i,.inr (.inr h)⟩,⟨j,h⟩]
  · intro i a y l h rf hw
    obtain ⟨_,read,hl,hy⟩ := H.ok.wf.rf_wf _ _ _ rf
    rw [In,(B.place h).fp] at hl
    rcases (B.writes hl hw hy).resolve_left (Reads.not_init read) with ⟨j,b,ha⟩ | ⟨j,hz⟩
    exacts [⟨j,.inl ⟨b,ha⟩⟩,⟨j,.inr (.inr hz)⟩]
  · rintro i j a y ha hy (⟨l,rf⟩ | ⟨k,hp,hz | ⟨m,lt,hm⟩⟩)
    · exact ⟨Nat.le_of_not_lt fun lt => H.ok.not_cause_rf rf (.inl (B.ordered hy ha lt)),
        fun _ => .single (.inr (.inr ⟨l,rf⟩))⟩
    · obtain rfl := B.same_call ha (.inr (.inl hp))
      obtain rfl := B.same_call hy (.inr (.inr hz))
      exact ⟨le_rfl,fun _ => B.before_reset hp hz⟩
    · obtain rfl := B.same_call ha (.inr (.inl hp))
      obtain rfl := B.same_call hy hm
      exact ⟨lt.le,fun eq => (lt.ne eq).elim⟩

end Lachesis.AllReduce.History.Counter

import Proofs.Snapshot.Fp8Gemm.Cells.Events
import Proofs.Snapshot.Fp8Gemm.Cells.Load

/-! # The gates of an accumulator

Before each visit's multiplies the leader's MMA lanes pass an after-fence, and before each visit's loads an epilogue
lane passes one. Every access of an earlier turn comes to each of these fences by at most two synchronizations, through the commit
of its visit and the epilogue's returned credit. -/
namespace Lachesis.Gemm.Cells
open Front Project Flow Reader Warp Prologue

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- A complete view of runs without failures, with what its waits have seen. -/
structure Full (v : View h runs G) (win : Nat → Nat → Fin 32) : Prop where
  real : ∀ t, (v.run t).Sound
  total : Total (ℓ.prog program) runs v.name
  rings : Rings v win
  zero : Defined.Handle v
  present : ∀ t, Iterations.Present v t
  elec : Warp.Elections ℓ program runs (won win)
  sch : (ℓ.prog program).Scheduled runs

section
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
theorem full_wait : program.body[1401]? = some (none,.waitLoop .acquire .cta 1134 (.disp 1132 32 0) .parity (.reg 948) [] 1134 false (some (.reg 1133))) := by by_reduction
theorem empty_wait : program.body[887]? = some (none,.waitLoop .relaxed .cluster 748 (.disp 746 32 0) .parity (.reg 713) [] 748 false (some (.reg 747))) := by by_reduction
theorem load_fence : program.body[1402]? = some (none,.fence .tcAfter) := by by_reduction
theorem mul_fence : program.body[901]? = some (none,.fence .tcAfter) := by by_reduction
theorem load_wait : program.body[1736]? = some (none,.tcWait false) := by by_reduction
theorem give_fence : program.body[1737]? = some (none,.fence .tcBefore) := by by_reduction
theorem give_site : program.body[1740]? = some (none,.arrive (.strong (.relaxed,.relaxed) .cluster) .cluster 1534 (.disp 1533 32 0) (.imm 1) (.imm 0)) := by by_reduction
theorem end_after : program.body[1072]? = some (none,.fence .tcAfter) := by by_reduction
theorem end_before : program.body[1073]? = some (none,.fence .tcBefore) := by by_reduction
theorem paths : [(1401,1402),(1402,1737),(1736,1740),(1737,1740),(1402,1403),(1402,1513),(1402,1624),(1402,1735),(1402,1852)].all
    (fun p => under anywhere p.1 p.2) = true := by by_reduction
theorem paths' : [(901,1013),(887,1013),(901,928),(901,947),(901,966),(901,985)].all (fun p => under looping p.1 p.2) = true := by
  by_reduction
theorem tails : intact 1013 1024 [] program.body = true ∧ intact 1736 1852 [] program.body = true := ⟨by by_reduction,by by_reduction⟩
end

theorem epilogue {t : Thread ℓ} (h : Host ℓ program a b c) (four : 4 ≤ t.2.val/32) : View.assigned t .output := by
  have := h.rank_lt t.1
  have : t.2.val < 256 := t.2.isLt.trans_eq (Scheduler.threads h)
  unfold View.assigned job
  split_ifs <;> first | rfl | omega

theorem multiplier {t : Thread ℓ} (zero : t.2.val/32 = 0) : View.assigned t .mma := by
  unfold View.assigned job
  simp [zero]

/-- `f` is the after-fence at line `p` of visit `i`. -/
def Fenced (v : View h runs G) (t : Thread ℓ) (p i : Nat) (f : E) : Prop :=
  ∃ k, Event v t p i k ∧ v.name f = .own t k 0 0 ∧ G.ev f = .own t (t,k) 0 (.fence .tcAfter)

variable {v : View h runs G} {win : Nat → Nat → Fin 32} (F : Full v win) {t x : Thread ℓ} {i j k : Nat} {e f g q s : E}

theorem after_tcgen05 {m : Thread ℓ} {r : Thread ℓ × Nat} {k : Nat} (hf : G.ev f = .own m r k (.fence .tcAfter)) :
    G.tcgen05 f = true ∧ G.tcAfterFence f = true := by
  rw [Exec.tcgen05,Exec.tcAfterFence,hf]; exact ⟨rfl,rfl⟩

include F

/-- **An epilogue lane's fence of a visit has received the visit's commit.** -/
theorem received (four : 4 ≤ x.2.val/32) (at_ : Fenced v x 1402 i f) :
    ∃ m j s g, Leads ℓ x.1 m ∧ won win m = true ∧ Event v m 1013 i j ∧ G.issueOf s = some g ∧
      G.ev g = .own m (m,j) 0 (.issue .commit) ∧ G.Passes s f := by
  obtain ⟨k,here,_,hf⟩ := at_
  obtain ⟨j,lt,before⟩ := here.back F.real (follows x) (epilogue h four)
    (List.all_eq_true.mp paths (1401,1402) (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨q,fp,c',y,pos,hq⟩ := before.wait F.total F.real full_wait
  obtain ⟨m,n,s,g,fp',w,lead,elect,com,_,hs,hg,obs,_⟩ := F.rings.full four before pos
  exact ⟨m,n,s,g,lead,elect,com,by rw [Exec.issueOf,hs],hg,s,.refl,
    by simp [Exec.tcBeforeFence,Exec.issueOf,hs,Exec.asyncOp,hg],(after_tcgen05 hf).2,s,q,.inl rfl,obs,by rw [Exec.blocks,Exec.acc?,hq]; rfl,
    v.index.part.events.order hq hf (.inl lt)⟩

omit F in
/-- A visit that a thread has left behind reached its branch. -/
theorem Event.left {d : Client} {p i' : Nat} (e : Event v t p i k) (role : View.assigned t d) (lt : i' < i) :
    ∃ j < k, Event v t (Reader.sites d).branch i' j := by
  have m := (v.grows t).monotone (show i'+1 ≤ i from lt)
  have := e.visit.lo
  obtain ⟨z,eq,atZ,low,_⟩ := v.boundary t role (lt.le.trans e.visit.bound) ((v.lower t i).trans (e.visit.lo.trans e.live.le))
  have := e.live
  exact ⟨z,by omega,⟨lt.le.trans e.visit.bound,low,by omega⟩,by omega,atZ (by omega)⟩

/-- An epilogue lane's fences follow one another through its visits. -/
theorem since {i' : Nat} (four : 4 ≤ x.2.val/32) (at_ : Fenced v x 1402 i f) (le : i' ≤ i) :
    ∃ f', Fenced v x 1402 i' f' ∧ Relation.ReflGen G.BasePath f' f := by
  rcases le.eq_or_lt with rfl|lt
  · exact ⟨f,at_,.refl⟩
  obtain ⟨k,here,_,hf⟩ := at_
  obtain ⟨j,before,past⟩ := here.left (epilogue h four) lt
  obtain ⟨n,ln,back⟩ := past.back F.real (follows x) (epilogue h four) (z := 1852) (p := 1402)
    (List.all_eq_true.mp paths (1402,1852) (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨f',pos,h'⟩ := back.fence F.total load_fence
  refine ⟨f',⟨n,back,pos,h'⟩,.single (Exec.CausalPo.base (.of (v.index.part.events.order h' hf (.inl (ln.trans before))) (.inl ?_) (Exec.allocator_fence h')))⟩
  rw [(after_tcgen05 h').1,(after_tcgen05 hf).1]

/-- **The credit an epilogue lane returns** carries its fence of that visit, and what its loads' completion carries, to
the fence behind any wait that has seen the credit. -/
theorem returned {n : Nat} (four : 4 ≤ x.2.val/32) (give : Event v x 1740 i n) (hs : v.name s = .own x n 0 0) (obs : G.Obs s q)
    (blk : G.blocks q = true) (po : G.po q g) (aft : G.tcAfterFence g = true) :
    (∃ f, Fenced v x 1402 i f ∧ G.Passes f g) ∧
    ∃ e j, Event v x 1736 i j ∧ G.ev e = .own x (x,j) 2 (.asyncWait (.tc false)) ∧ G.Passes e g := by
  have role := epilogue h four
  have ok := F.real x (List.getElem?_eq_getElem give.live)
  obtain ⟨u,hs'⟩ : ∃ u, G.ev s = .own x (x,n) 0 (.acc u) := by
    obtain ⟨⟨y,w⟩,step⟩ := Flow.took (by rw [give.line]; exact give_site) rfl ok.fault ok
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq,_⟩ := step
    exact ⟨_,v.index.own hs (List.getElem?_eq_getElem give.live) (by rw [← eq]; rfl)⟩
  obtain ⟨j2,l2,e2⟩ := give.back F.real (follows x) role (z := 1740) (p := 1737)
    (List.all_eq_true.mp paths (1737,1740) (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨b',_,hb⟩ := e2.fence F.total give_fence
  have bs : G.po b' s := v.index.part.events.order hb hs' (.inl l2)
  have bb : G.tcBeforeFence b' = true := by simp [Exec.tcBeforeFence,hb]
  constructor
  · obtain ⟨j1,l1,e1⟩ := e2.back F.real (follows x) role (z := 1737) (p := 1402)
      (List.all_eq_true.mp paths (1402,1737) (by decide)) (by decide) (by decide) (by decide)
    obtain ⟨f,pos,hf⟩ := e1.fence F.total load_fence
    exact ⟨f,⟨j1,e1,pos,hf⟩,b',.single (Exec.CausalPo.base (.of (v.index.part.events.order hf hb (.inl l1))
      (.inl (by rw [(after_tcgen05 hf).1,Exec.tcgen05,hb])) (Exec.allocator_fence hf))),bb,aft,s,q,.inr bs,obs,blk,po⟩
  obtain ⟨j1,l1,e1⟩ := e2.back F.real (follows x) role (z := 1740) (p := 1736)
    (List.all_eq_true.mp paths (1736,1740) (by decide)) (by decide) (by decide) (by decide)
  have row := List.getElem?_eq_getElem e1.live
  have good := F.real x row
  have at_ : ((runs x)[j1]'e1.live).own[2]? = some [.asyncWait (.tc false)] := by
    obtain ⟨mt,step⟩ := Flow.took (by rw [e1.line]; exact load_wait) rfl good.fault good
    simp only [Instr.step,meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at step
    obtain ⟨_,_,_,_,_,_,step⟩ := step
    split at step
    · rw [← (Prod.mk.inj step).1]; rfl
    exfalso
    have := (F.real x).clean (v.run x) (show j1+1 < (runs x).length by have := give.live; omega)
    rw [← (Prod.mk.inj step).2] at this
    cases this
  obtain ⟨e,_,he⟩ := emitted F.total row (st := 2) (n := 0) (by rw [at_]; rfl)
  exact ⟨e,j1,e1,he,b',.single (Exec.tc_wait_order he hb (v.index.part.events.order he hb (.inl l1))).base,bb,aft,s,q,.inr bs,obs,blk,po⟩

end Lachesis.Gemm.Cells

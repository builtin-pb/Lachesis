import Proofs.Snapshot.Fp8Gemm.Sound

/-! # Every barrier update is in its phase's window

A machine's word takes no mbarrier update (`Words.reached`). Every other event that writes outside the control bytes either
is a store or a copy, which reads nothing, or belongs to the Tensor Memory allocator.
So each update is at a control byte, where the ledgers give its window. -/
namespace Lachesis.Gemm.Accum
open Front Project Flow Traffic Output

variable {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) {runs : Thread ℓ → List (StepOut Loc)}
  (hr : (ℓ.prog program).Runs runs) {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (hx : (ℓ.prog program).Executes runs G) (ad : G.Admitted)
include h hr hx ad

/-- **`Sound.windows`: each barrier update after a barrier's first phase follows a query that answered true on its phase.** -/
theorem windows : ¬G.UnwaitedPhase := by
  rintro ⟨e,mb,high,missing⟩
  obtain ⟨u,upd,obj⟩ : ∃ u, G.upd? e = some u ∧ u.obj := by
    rcases mb with ⟨_,_,eq⟩|eq <;> exact ⟨_,eq,rfl⟩
  obtain ⟨rd,wr,_,_⟩ := Protocol.update_facts upd obj
  have ni := Exec.Reads.not_init rd
  obtain ⟨l,at_⟩ : ∃ l, G.In e l := by
    rcases ad.wf.rv_wf e rd with ⟨_,_,l,rf,_⟩|⟨⟨_,eq,_⟩,_⟩
    · exact ⟨l,(ad.wf.rf_wf _ _ _ rf).2.2.2⟩
    rw [eq] at high; simp [Val.phase] at high
  obtain ⟨v,win,F⟩ := full h hr hx ad
  have whole : Whole v := ⟨F.total,F.real,hr.2.2⟩
  obtain ⟨_,team⟩ := Iterations.Workers.issued v (Exist.Cluster.frame decoded h.admits.tiles h.admits.even h.elements)
    hr.2.2 F.total
  have outer (out : Outer l) : False := by
    rcases whole.outer_access (.inr wr) ni at_ out with ⟨_,_,_,sent⟩|⟨no,_⟩
    · obtain ⟨_,_,_,ev⟩ := sent.ev
      simp [Exec.Reads,Exec.acc?,ev,Op.reads] at rd
    exact no wr
  by_cases far : Warp.windowLoc l = false
  · -- a machine's word takes its own steps alone
    obtain ⟨t,rec,k,op,ev,kept⟩ := Project.Words.reached hr hx h.admits.tiles far (.inl rd) ni at_
    have upd' : ∃ sm o x, op = .rmw sm u o x := by
      cases op <;> simp [Exec.upd?,Exec.acc?,ev,Op.mapR] at upd ⊢
      exact upd
    obtain ⟨sm,o,x,rfl⟩ := upd'
    rcases kept with near|⟨l',eq,fit⟩|⟨_,_,_,_,⟨_,_,no⟩|⟨_,_,_,_,_,_,_,no⟩⟩
    · rw [near l (List.mem_singleton_self _)] at far; cases far
    · obtain rfl := (List.singleton_inj.mp eq)
      rcases mb with ⟨n,q,eq⟩|eq <;> cases upd.symm.trans eq <;> cases l <;> cases fit
    · cases no
    cases no
  cases l with
  | heap => exact outer (.inl ⟨_,_,rfl⟩)
  | cell home row col =>
    obtain ⟨_,_,_,acc⟩ := Cells.cover F at_ (.inl rd) ni
    cases acc with
    | grant _ _ _ _ _ _ ev | free _ _ _ _ _ ev =>
      rcases mb with ⟨_,_,eq⟩|eq <;> simp [Exec.upd?,Exec.acc?,ev,Op.mapR] at eq
    | mul _ _ _ _ _ _ _ _ ev _ kind =>
      rcases kind with ⟨_,op⟩|⟨⟨_,op⟩,_⟩
      · simp [Exec.Reads,Exec.acc?,ev,op,Op.reads] at rd
      simp [Exec.Writes,Exec.acc?,ev,op,Op.writes] at wr
    | load _ _ _ _ _ _ _ ev => simp [Exec.Writes,Exec.acc?,ev,Op.writes] at wr
  | byte name home off =>
    match home with
    | none => exact outer (.inr (.inl ⟨_,_,rfl⟩))
    | some (u,some t) => exact outer (.inr (.inr ⟨_,_,_,_,rfl⟩))
    | some (u,none) =>
      by_cases one : name = "_ZN7cutlass4smemE"
      swap; · exact Shared.absent v one at_ (.inl rd) ni
      subst one
      change G.In e (octet u off) at at_
      rcases Nat.lt_or_ge off 344 with a'|a'
      · exact missing ((controlled_bytes h hr hx ad u off a').window mb at_ high)
      rcases Nat.lt_or_ge off 352 with b'|b'
      · exact untouched whole (.inl rd) ni at_ a' b'
      rcases Nat.lt_or_ge off 384 with c'|c'
      · obtain ⟨_,_,here⟩ := Shared.slot_byte (Shared.replied v wr ni at_ b' c') h b' c'
        obtain ⟨_,dep⟩ := CLC.by_age v _ wr ni here at_
        obtain ⟨_,_,_,_,ev⟩ := CLC.data_event v _ dep
        simp [Exec.Reads,Exec.acc?,ev,Op.reads] at rd
      rcases Nat.lt_or_ge off 512 with d'|d'
      · obtain ⟨_,_,_,⟨_,_,_,_,_,_,_,_,_,_,_,_,ev⟩|⟨_,_,_,no⟩⟩ := Shared.address_access v whole (.inl rd) ni at_ c' d'
        · simp [Exec.Reads,Exec.acc?,ev,Op.reads] at rd
        exact no wr
      rcases Nat.lt_or_ge off 33792 with e'|e'
      · obtain ⟨_,_,_,_,_,_,_,_,store⟩ := stored v wr ni at_ d' e'
        obtain ⟨_,_,ev⟩ := store.ev
        simp [Exec.Reads,Exec.acc?,ev,Op.reads] at rd
      obtain ⟨_,_,_,_,fill,_⟩ := Shared.filled v team wr ni at_ e'
      obtain ⟨_,_,⟨_,ev⟩|ev⟩ := Shared.fill_event fill <;> simp [Exec.Reads,Exec.acc?,ev,Op.reads] at rd
  | _ => exact far rfl

end Lachesis.Gemm.Accum

import Proofs.Snapshot.Fp8Gemm.Accounted
import Proofs.Snapshot.Fp8Gemm.Accum.Rings
import Proofs.Snapshot.Fp8Gemm.Permit.Account

/-! # Every control byte of shared memory is accounted

The first 352 bytes of a CTA's shared memory are 43 mbarrier words and 8 unused bytes. Whatever writes a word after the
prologue is a payment of the input ring's ledger, the scheduler's two, or the accumulator ring's and the teardown's; a
word none of them writes is only initialized and perhaps queried, so its ledger is empty. Either way it is settled,
keeps its phases' windows and is always defined. -/
namespace Lachesis.Gemm.Accum
open Front Project Flow Traffic Prologue Output Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type} {h : Host ℓ program a b c}
  {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {v : View h runs G} {win : Nat → Nat → Fin 32} {home j : Nat} {e x y : E}

/-- What a control byte guarantees. -/
structure Controlled (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (l : Loc) : Prop where
  settled : Settled G l
  window : ∀ {e}, G.mbUpdate e → G.In e l → 1 ≤ (G.rv e).phase → Protocol.Trace.Window G e
  defined : ∀ {e}, G.IsMemOp e → ¬G.IsInit e → G.In e l → ∀ x ∈ G.acc? e, x.2.defined = true
  kept : ∀ {x y}, G.co x y → G.In y l → (G.wv x).obj → G.Reads y

theorem _root_.Lachesis.Gemm.Account.controlled {W R : Type} {L : Protocol.Trace W R E} (A : Account v L)
    (M : L.Matched G) (whole : Whole v) {w : W} {l : Loc} (mem : l ∈ A.location w) : Controlled G l :=
  ⟨A.settled whole mem,A.window M whole mem,A.defined M whole mem,A.kept whole mem⟩

/-- The ledger of a word that nothing updates. -/
noncomputable def idle (E : Type) (r off : Nat) : Protocol.Trace Unit Unit E where
  kind _ := .mbar (amount r off)
  batch _ _ := .uniform {()} (amount r off).val
  mark _ _ _ _ := False
  Ask _ _ _ := False
  unique no := no.elim

theorem idle_matched {r off : Nat} : (idle E r off).Matched G :=
  ⟨fun ⟨_,_,no⟩ => no.2.elim,fun no => no.2.elim,fun no => no.elim,fun no => no.2.elim⟩

def idle_account (u : Fin ℓ.nctas) (off : Nat) (al : Aligned off)
    (none : ∀ {e l}, G.Writes e → ¬G.IsInit e → l ∈ bytes u off 8 → G.In e l → early v e) : Account v (idle E (ℓ.clusters.rank u) off) where
  owner _ := u
  offset _ := off
  aligned _ := al
  count _ := rfl
  cover wr real mem point := .inl (none wr real mem point)
  pay no := no.2.elim
  test no := no.elim

/-- **Whatever writes a control byte after the prologue is a payment of one of the four ledgers.** -/
theorem paid (all : ∀ u, Team v u win) (wr : G.Writes e) (real : ¬G.IsInit e) (at_ : G.In e (octet home j)) (hi : j < 344)
    (late : ¬early v e) : ∃ u, (∃ w, (Inputs.ledger v u win).Edit w e) ∨ (∃ w, (CLC.ledger v u).Edit w e) ∨
      (∃ w, (Permit.ledger v u).Edit w e) ∨ ∃ w, (ledger v u win).Edit w e := by
  by_cases ring : schedulerByte j
  · rcases CLC.classify_source v wr at_ real ring with first|⟨u,edit|⟨r,k,put⟩⟩
    · exact (late first).elim
    · exact ⟨u,.inr (.inl edit)⟩
    obtain ⟨_,_,_,_,he⟩ := CLC.data_event v u put
    rw [Exec.In,Exec.fp,he] at at_
    have := (within at_).2
    unfold Scheduler.payload at this
    omega
  obtain ⟨t,k,out,pos,hr,hit⟩ := Touch.write v.index.atName wr at_ real
  have ne := hit.not_empty
  obtain ⟨u,x,rfl⟩ : ∃ u x, place h u x = t := ⟨t.1,place_covers h rfl⟩
  have here := local_to h u x
  refine ⟨u,?_⟩
  rcases (writers h (u := (place h u x).1) (t := (place h u x).2) (v.run _) (v.start _) hit hr).control hit hi ring with
    pre|⟨_,act⟩|⟨_,_,pc⟩|⟨_,_,pc⟩|⟨_,_,pc⟩|⟨_,_,pc⟩|⟨_,_,pc⟩|⟨_,pc⟩
  · exact (late ⟨_,_,pos,pre⟩).elim
  · exact .inl (Inputs.sourced (all u).toWorkers here wr pos hr hit at_ hi (.inl act))
  · exact .inl (Inputs.sourced (all u).toWorkers here wr pos hr hit at_ hi (.inr pc))
  · exact .inr (.inr (.inr (sourced (all _) wr pos hr ne (.inl pc))))
  · exact .inr (.inr (.inr (sourced (all _) wr pos hr ne (.inr (.inl pc)))))
  · exact .inr (.inr (.inl (Permit.actor v _ wr at_ ring pos hr hit (.inl pc))))
  · exact .inr (.inr (.inl (Permit.actor v _ wr at_ ring pos hr hit (.inr pc))))
  exact .inr (.inr (.inr (sourced (all _) wr pos hr ne (.inr (.inr pc)))))

/-- The unused bytes between the last word and the replies: nothing touches them. -/
theorem untouched (whole : Whole v) (op : G.IsMemOp e) (real : ¬G.IsInit e) (at_ : G.In e (octet home j)) (lo : 344 ≤ j)
    (hi : j < 352) : False := by
  by_cases wr : G.Writes e
  · obtain ⟨t,k,out,_,row,hit⟩ := Touch.write v.index.atName wr at_ real
    rcases (writers h (u := t.1) (t := t.2) (v.run t) (v.start t) hit row).data hit lo with _|_|⟨_,_,_,_,_⟩|_ <;> omega
  obtain ⟨_,_,_,_,_,_,_,_,_⟩ := control_query whole op wr at_ hi
  omega

/-- No thread touches a CTA the launch does not have. -/
theorem nowhere (op : G.IsMemOp e) (whole : Whole v) (real : ¬G.IsInit e) (at_ : G.In e (octet home j)) (hi : j < 344)
    (first : G.Writes e → early v e) : home < ℓ.nctas := by
  by_cases wr : G.Writes e
  · obtain ⟨t,k,out,pos,row,hit⟩ := Touch.write v.index.atName wr at_ real
    obtain ⟨t',k',pos',low⟩ := first wr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (pos.symm.trans pos'))
    cases writers h (u := t.1) (t := t.2) (v.run t) (v.start t) hit row with
    | store pos => have := pos.bounds; omega
    | alloc pc => omega
    | tile pc | signal pc => unfold inboundPC at pc; omega
    | commit k => omega
    | arrive k => omega
    | init _ _ _ _ m => rw [(within m).1]; exact t.1.isLt
    | ack k => simp [credit] at k; omega
    | arm k => omega
    | reply k => omega
  obtain ⟨rd,th,_⟩ := (Shared.kinds whole op at_ (by omega)).resolve_left wr
  obtain ⟨t,i,r,_,row,hit⟩ := Inspects.record v.index.atName rd th at_ wr
  rw [(examines h (v.run t) (v.start t) hit row).1]
  exact t.1.isLt

/-- An updated word's account answers for all its bytes. -/
theorem _root_.Lachesis.Gemm.Account.answers {W R : Type} {L : Protocol.Trace W R E} (A : Account v L) (M : L.Matched G)
    (whole : Whole v) {w : W} {l : Loc} (edit : L.Edit w e) (point : G.In e l) (same : l ∈ bytes home (j/8*8) 8) :
    Controlled G (octet home j) := by
  refine A.controlled M whole (w := w) ?_
  obtain ⟨_,_,pay⟩ := edit
  rw [Exec.In,(A.pay pay).2.1] at point
  have al := A.aligned w
  unfold Prologue.Aligned at al
  obtain ⟨i,lt,rfl⟩ := List.mem_map.mp same
  have := List.mem_range.mp lt
  obtain ⟨eq,lo,hi⟩ := within point
  rw [Account.location,← eq]
  exact List.mem_map.mpr ⟨j-A.offset w,List.mem_range.mpr (by omega),by simp only [octet]; congr 1; omega⟩

/-- **Every control byte is settled, keeps its phases' windows and is always defined.** -/
theorem controls (whole : Whole v) (all : ∀ u, Team v u win) (hi : j < 344) : Controlled G (octet home j) := by
  by_cases used : ∃ e l, G.Writes e ∧ ¬G.IsInit e ∧ l ∈ bytes home (j/8*8) 8 ∧ G.In e l ∧ ¬early v e
  · obtain ⟨e,l,wr,real,mem,point,late⟩ := used
    obtain ⟨i,lt,rfl⟩ := id (List.mem_map.mp mem)
    have := List.mem_range.mp lt
    obtain ⟨u,⟨w,edit⟩|⟨w,edit⟩|⟨w,edit⟩|⟨w,edit⟩⟩ := paid all wr real point (by omega) late
    · exact (Inputs.account (all u).toWorkers).answers (Inputs.matched (all u).toWorkers) whole edit point mem
    · exact (CLC.account v u).answers (CLC.matched v u) whole edit point mem
    · exact (Permit.account v u).answers (Permit.matched v u) whole edit point mem
    exact (account (all u)).answers (matched (all u)) whole edit point mem
  have none {e l} (wr : G.Writes e) (real : ¬G.IsInit e) (mem : l ∈ bytes home (j/8*8) 8) (point : G.In e l) : early v e := by
    by_contra late
    exact used ⟨e,l,wr,real,mem,point,late⟩
  have mem : octet home j ∈ bytes home (j/8*8) 8 :=
    List.mem_map.mpr ⟨j%8,List.mem_range.mpr (by omega),by simp only [octet]; congr 1; omega⟩
  by_cases small : home < ℓ.nctas
  · exact (idle_account (v := v) ⟨home,small⟩ (j/8*8) ⟨by omega,by omega⟩ none).controlled idle_matched whole (w := ()) mem
  have never {e} (op : G.IsMemOp e) (real : ¬G.IsInit e) (at_ : G.In e (octet home j)) : False :=
    small (nowhere op whole real at_ hi fun wr => none wr real mem at_)
  have writes {e} (rd : G.Reads e) := Shared.not_init rd
  refine ⟨⟨?_,?_⟩,?_,fun op real at_ => (never op real at_).elim,?_⟩
  · rintro ⟨_,_,wx,_,nx,_,ax,_⟩
    exact never (.inr wx) nx ax
  · intro _ _ rf _ _
    obtain ⟨_,rd,_,at_⟩ := v.admitted.wf.rf_wf _ _ _ rf
    exact never (.inl rd) (writes rd) at_
  · intro e mb at_ _
    have rd : G.Reads e := by rcases mb with ⟨_,_,eq⟩|eq <;> exact (Protocol.update_facts eq rfl).1
    exact (never (.inl rd) (writes rd) at_).elim
  intro x y co at_ _
  obtain ⟨wx,wy,p,px,py⟩ := v.admitted.wf.co_wf _ _ co
  by_cases ny : G.IsInit y
  · have ne : y ≠ x := by rintro rfl; exact v.admitted.wf.co_irrefl _ co
    exact (v.admitted.wf.co_irrefl _ (v.admitted.wf.co_trans _ _ _ (v.admitted.wf.co_init _ _ ny wx ⟨p,py,px⟩ ne) co
      ⟨p,py,py⟩)).elim
  exact (never (.inr wy) ny at_).elim

/-- A complete view of runs without failures, with each cluster's elections. -/
theorem teams (h : Host ℓ program a b c) (hr : (ℓ.prog program).Runs runs) (hx : (ℓ.prog program).Executes runs G)
    (ad : G.Admitted) : ∃ (v : View h runs G) (win : Nat → Nat → Fin 32), Whole v ∧ ∀ u, Team v u win := by
  obtain ⟨v,whole⟩ := whole h hr hx ad
  have geo : Exist.Cluster.Frame ℓ program := Exist.Cluster.frame decoded h.admits.tiles h.admits.even h.elements
  have sch : (ℓ.prog program).Scheduled runs := hr.2.2
  obtain ⟨win,team⟩ := Workers.issued v geo sch whole.total
  exact ⟨v,win,whole,fun u => .issued geo sch whole.total (team u)⟩

/-- `Sound.settled`, and what `Sound.windows` and `Sound.valid` ask there, on every control byte of shared memory. -/
theorem controlled_bytes (h : Host ℓ program a b c) (hr : (ℓ.prog program).Runs runs) (hx : (ℓ.prog program).Executes runs G)
    (ad : G.Admitted) (home j : Nat) (hi : j < 344) : Controlled G (octet home j) :=
  let ⟨_,_,whole,all⟩ := teams h hr hx ad; controls whole all hi

/-- And the eight unused bytes before the replies. -/
theorem settled_gap (h : Host ℓ program a b c) (hr : (ℓ.prog program).Runs runs) (hx : (ℓ.prog program).Executes runs G)
    (ad : G.Admitted) (home j : Nat) (lo : 344 ≤ j) (hi : j < 352) : Settled G (octet home j) := by
  obtain ⟨v,_,whole,_⟩ := teams h hr hx ad
  refine ⟨?_,?_⟩
  · rintro ⟨_,_,wx,_,nx,_,ax,_⟩
    exact untouched whole (.inr wx) nx ax lo hi
  intro _ _ rf _ _
  obtain ⟨_,rd,_,at_⟩ := v.admitted.wf.rf_wf _ _ _ rf
  exact untouched whole (.inl rd) (Shared.not_init rd) at_ lo hi

end Lachesis.Gemm.Accum

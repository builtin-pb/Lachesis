import Kernels.GemmFp4.SumsAll

/-! # A load returns the final accumulated cell for its turn -/
namespace Lachesis.GemmFp4.Elements
open Front Static Warp Exec Cells
open Flow (Took State)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {ℓ : KLaunch} {E : Type} {runs : Thread ℓ → List (StepOut Loc)} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {nm : E → Name (Thread ℓ) Loc}
  (adm : ℓ.Admits text.program) (h : Contract ℓ text.program)
  (hr : (ℓ.prog text.program).Runs runs) (hx : (ℓ.prog text.program).Executes runs G) (ad : G.Admitted)
  (key : ∀ e, (ℓ.prog text.program).evAt runs (nm e) = some ((G.ev e).mapE nm))
  (inj : Function.Injective nm)
  (total : ∀ v, ((ℓ.prog text.program).evAt runs v).isSome → ∃ e, nm e = v)
  {y : Val}
  {s t t' : Thread ℓ} {i i' k k' q q' j j' n n' m m' u a b : Nat} {p p' : Spot}
  {e f g g' x c w : E} {o o' : AsyncOp} {X Y : Access Loc E .unit} {r r' : StepOut Loc}

/-- Write `w` is the half of turn `i`'s last multiply that lands in CTA `2·pair t + q`. -/
def Last (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (runs : Thread ℓ → List (StepOut Loc)) (nm : E → Name (Thread ℓ) Loc) (t : Thread ℓ) (i q : Nat) (w : E) : Prop :=
  q < 2 ∧ i < turns ℓ (pair t) ∧ ∃ (fp : List Loc) (n : Nat), Work G runs nm t i (steps ℓ - 1) 604 q (sumOp i 3) w ⟨fp,.write .weak n⟩

include adm h hr hx ad key inj total
/-- **A load of a turn's accumulator reads the turn's last multiply.** -/
theorem load_source (low : kind s < 4) (did : Did runs s ⟨1,i,1,k,734⟩ m r) (few : k < 8)
    (issue : G.ev g = .own s (s,m) 0 (.issue .tcLd)) (ev : G.ev c = .unit g ⟨[.cell s.1 a b],.read .weak (.feed .tmem) y⟩) (row : a < 128)
    (col : 208 * (i % 2) + 32 * strip i k ≤ b ∧ b < 208 * (i % 2) + 32 * strip i k + 32) (rf : G.rf w (.cell s.1 a b) c) :
    ∃ t, pair t = pair s ∧ Last G runs nm t i (rank s) w := by
  have ac := (ad.wf.rf_wf _ _ _ rf).2.2.2
  have load : Of G runs nm s.1 a b ((2*i+2 : Nat)) c := ⟨ac,row,.load low rfl did few issue ev col⟩
  -- the turn's last multiply
  obtain ⟨_,_,_,d,hf,_⟩ := load_starts adm h hr hx ad key total low did issue ev (unit_data ev rfl)
  obtain ⟨t,_,_,_,_,lead,same,com,_⟩ := received adm h hr hx ad key inj total d hf low
  have pos := GemmFp4.steps_pos h
  obtain ⟨_,_,_,d₂⟩ := com.prior adm h hr hx ad (((made_mma lead.warp lead.first (same ▸ did.inside)).2 (steps ℓ - 1) (by omega)).2 lead.won 604 (by decide)) (by earlier)
  have two : rank s < 2 := rank_lt s
  have mine : s.1.val = 2 * pair t + rank s := by rw [same]; exact (own_eq s).symm
  obtain ⟨z,_,_,nz,iss,evz,_⟩ := d₂.writeSum h key inj total (j := 3) rfl two
  have wz := d₂.work h key (j := 3) rfl two iss evz
  have hz : G.Writes z := by rw [wz.writes]; rfl
  have col' : 208 * (i % 2) ≤ b ∧ b < 208 * (i % 2) + 256 := by
    have : strip i k < 8 := by unfold strip; split <;> omega
    omega
  have inz : G.In z (.cell s.1 a b) := by
    rw [Exec.In,Exec.fp,evz,mine]; exact mem_sumCells.mpr ⟨a,row,b - 208 * (i % 2),by omega,by congr 1; omega⟩
  have last : Of G runs nm s.1 a b ((2*i+1 : Nat)) z := ⟨inz,row,.sum rfl wz two mine col' (.inl ⟨_,rfl⟩)⟩
  have ne : z ≠ c := by rintro rfl; rw [unit_writes ev] at hz; cases hz
  suffices w = z by subst this; exact ⟨t,same,two,same ▸ did.inside,_,_,wz⟩
  refine turn_source adm h hr hx ad key inj total last load hz ne (order adm h hr hx ad key inj total (by omega) last load (.inl hz)) rf fun κ use wr lo hi => ?_
  obtain ⟨_,_,use⟩ := use
  cases use with
  | load _ _ _ _ _ ev' => rw [unit_writes ev'] at wr; cases wr
  | use _ work _ _ op => obtain ⟨_,op⟩ := op; rw [work.writes,op] at wr; cases wr
  | fill _ _ _ _ col'' => omega
  | @sum t' i' k' j' l q' _ X at_ work two' home _ op =>
    obtain rfl : i' = i := by omega
    obtain rfl := lead_one work.lead wz.lead (by omega)
    obtain rfl : q' = rank s := by omega
    have opX := (sum_op op).2.resolve_right fun o => by rw [work.writes,o.2] at wr; cases wr
    have := work.step; have := (sums_line at_).2.2.2
    by_cases end' : k' = steps ℓ - 1 ∧ j' = 3
    · obtain ⟨rfl,rfl⟩ := end'
      cases at_
      obtain ⟨_,_,D,nw⟩ := work.wrote h key inj total (j := 3) rfl two wr
      obtain ⟨rfl,rfl⟩ := D.same d₂
      exact .inl (inj (nw.trans nz.symm))
    · exact .inr (.inl (Exec.BasePath.reach (work.pipe hx wz (sums_order at_ (j := 3) rfl (by omega)) (sum_pipe (.inl opX.1) (.inl rfl) (.inl opX.1)))))


end Lachesis.GemmFp4.Elements

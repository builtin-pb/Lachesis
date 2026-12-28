import Kernels.GemmFp4.CellsSettled

/-! # Every cell read has a preceding data write -/
namespace Lachesis.GemmFp4.Cells
open Front Static Warp Exec Stall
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
  {s t t' : Thread ℓ} {i i' k k' q q' j j' n n' m m' u a b : Nat} {p p' : Spot}
  {e f g g' x y w : E} {o o' : AsyncOp} {X Y : Access Loc E .unit} {r r' : StepOut Loc}

theorem Acc.split (use : Acc G runs nm u a b n x) :
    b < 512 ∧ ((∃ t i k m r g X, kind t < 4 ∧ t.1.val = u ∧ Did runs t ⟨1,i,1,k,738⟩ m r ∧ G.ev g = .own t (t,m) 0 (.issue .tcLd) ∧ G.ev x = .unit g X ∧ X.op.obj = false ∧ moves X.op) ∨
      ∃ t i k n q o X, Work G runs nm t i k n q o x X ∧ 458 < n ∧ n < 631 ∧ o.tcgen05 = true ∧ o.committed = true ∧ u / 2 = pair t ∧ X.op.obj = false ∧ moves X.op) := by
  cases use with
  | load low home did few issue ev col =>
    exact ⟨by unfold strip at col; split at col <;> omega, .inl ⟨_,_,_,_,_,_,_,low,home,did,issue,ev,rfl,rfl⟩⟩
  | sum at_ work two home col op =>
    obtain ⟨_,late,early,_⟩ := sums_line at_
    refine ⟨by omega,.inr ⟨_,_,_,_,_,_,_,work,by omega,early,rfl,rfl,by omega,(sum_op op).1,?_⟩⟩
    rcases op with ⟨_,op⟩ | ⟨_,_,op⟩ <;> rw [op] <;> rfl
  | use at_ work home col op =>
    obtain ⟨_,late,early,few⟩ := sums_line at_
    obtain ⟨_,op⟩ := op
    exact ⟨by omega,.inr ⟨_,_,_,_,_,_,_,work,by omega,early,rfl,rfl,home,by rw [op]; rfl,by rw [op]; rfl⟩⟩
  | fill at_ work home unit col whole op =>
    obtain ⟨_,late,early,few⟩ := fills_line at_
    obtain ⟨_,op,_⟩ := op
    exact ⟨by omega,.inr ⟨_,_,_,_,_,_,_,work,late,by omega,rfl,rfl,home,by rw [op]; rfl,by rw [op]; rfl⟩⟩

theorem Of.moves_data (ax : Of G runs nm u a b n x) : CellUse G x := by
  rcases ax.use.split.2 with ⟨_,_,_,_,_,_,_,_,_,_,_,ev,_,mv⟩|⟨_,_,_,_,_,_,_,work,_,_,_,_,_,_,mv⟩
  · exact ⟨_,_,ev,mv⟩
  obtain ⟨_,_,_,_,_,_,ev,_⟩ := work.issued
  exact ⟨_,_,ev,mv⟩

include hx in
theorem Of.generic (ax : Of G runs nm u a b n x) : G.proxy x = .generic := by
  obtain ⟨g,⟨ls,op⟩,ev,mv⟩ := ax.moves_data
  apply proxy_tmem ax.here (spaced hx)
  · intro a
    change moves op at mv
    rw [operand?,acc?,ev]
    change op.operand? ≠ _
    cases op <;> simp [moves,Op.operand?] at mv ⊢
    split at mv <;> simp_all
  · simp [proxy,ev]; split_ifs <;> decide

include adm h hr hx ad key inj total in
theorem fill (ae : Of G runs nm u a b n e) (rd : G.Reads e) :
    ∃ m w, Of G runs nm u a b m w ∧ G.Writes w ∧ w ≠ e ∧ G.BaseCause w e := by
  obtain ⟨inE,low,ae⟩ := ae
  /- The write that opens a turn of the accumulator. -/
  have opened {t : Thread ℓ} {i m : Nat} {r : StepOut Loc} (hu : u / 2 = pair t) (col : 208 * (i % 2) ≤ b ∧ b < 208 * (i % 2) + 256)
      (d : Did runs t ⟨1,i,1,0,559⟩ m r) : ∃ w X, Work G runs nm t i 0 559 (u % 2) (sumOp i 0) w X ∧ X.op.operand? = none ∧ X.op.obj = false ∧ G.Writes w ∧
        Of G runs nm u a b (2*i+1) w := by
    obtain ⟨⟨w,X,work,⟨z,op⟩,c⟩,_⟩ := d.summed h key total (j := 0) rfl (q := u % 2) (Nat.mod_lt _ (by decide))
    have of : Of G runs nm u a b (2*i+1) w := ⟨(c _).mpr ⟨a,b,by congr 1; omega,low,col⟩,low,
      .sum rfl work (Nat.mod_lt _ (by decide)) (by omega) col (.inl ⟨z,op⟩)⟩
    have wr : G.Writes w := by rw [work.writes,op]; rfl
    exact ⟨w,X,work,by rw [op]; rfl,by rw [op]; rfl,wr,of⟩
  cases ae with
  | @sum t i k j n q _ X at_ work two home col op =>
    refine ⟨(2*i+1),?_⟩
    have not_first : ¬(j = 0 ∧ k = 0) := by
      rcases op with ⟨w,op⟩ | ⟨no,_⟩
      · obtain ⟨_,_,_,_,_,_,ev,_⟩ := work.issued
        rw [Exec.Reads,Exec.acc?,ev] at rd; dsimp only at rd; rw [op] at rd; cases rd
      · exact no
    obtain ⟨m,r,_,did,_⟩ := work.issued
    have steps_pos : 0 < steps ℓ := by have := work.step; omega
    have before : (⟨1,i,1,0,559⟩ : Spot) < ⟨1,i,1,k,n⟩ := by
      rcases Nat.eq_zero_or_pos k with rfl | pos
      · have := sums_rise (j := 0) (n := 559) rfl at_; earlier
      · earlier
    obtain ⟨m',r',_,d⟩ := did.prior adm h hr hx ad (((made_mma work.lead.warp work.lead.first did.inside).2 0 steps_pos).2 work.lead.won 559 (by decide)) before
    obtain ⟨w,Y,first,oy,plain,wr,of⟩ := opened (by omega) col d
    have pipe := Exec.BasePath.reach (first.pipe hx work before (sum_pipe (.inl oy) ((sum_op op).2.imp And.left And.left) (.inl oy)))
    refine ⟨w,of,wr,?_,pipe⟩
    rintro rfl
    rcases op with ⟨z,op⟩ | ⟨_,z,op⟩
    · obtain ⟨_,_,_,_,_,_,ev,_⟩ := work.issued
      rw [Exec.Reads,Exec.acc?,ev] at rd; dsimp only at rd; rw [op] at rd; cases rd
    · rw [work.writes,op] at wr; cases wr
  | @load t i k m r _ g z low' home did few issue ev col =>
    refine ⟨(2*i+1),?_⟩
    obtain ⟨m₁,r₁,f,d,hf,st⟩ := load_starts adm h hr hx ad key total low' did issue ev (unit_data ev rfl)
    obtain ⟨t',m₂,r₂,_,_,lead,same,com,_⟩ := received adm h hr hx ad key inj total d hf low'
    have steps_pos := GemmFp4.steps_pos h
    obtain ⟨m₃,r₃,_,d₃⟩ := com.prior adm h hr hx ad (((made_mma lead.warp lead.first (same ▸ did.inside)).2 0 steps_pos).2 lead.won 559 (by decide)) (by earlier)
    have col' : 208 * (i % 2) ≤ b ∧ b < 208 * (i % 2) + 256 := by unfold strip at col; split at col <;> omega
    obtain ⟨w,Y,first,oy,plain,wr,of⟩ := opened (by rw [same]; unfold pair; omega) col' d₃
    obtain ⟨m₄,r₄,g',d₄,_,hg,ev',_⟩ := first.issued
    refine ⟨w,of,wr,?_,((filled adm h hr hx ad key inj total lead d₄ (by earlier) hg rfl ev' (unit_data ev' plain) ⟨_,of.here,spaced hx⟩ d hf low' same)).path st⟩
    · rintro rfl; rw [unit_writes ev] at wr; cases wr
  | @fill _ _ _ _ _ _ _ X _ work _ _ _ _ op =>
    obtain ⟨_,_,_,_,_,_,ev,_⟩ := work.issued
    obtain ⟨_,op,_⟩ := op
    rw [Exec.Reads,Exec.acc?,ev] at rd; dsimp only at rd; rw [op] at rd; cases rd
  | @use t i k j n q _ X at_ work home col op =>
    obtain ⟨m,r,_,did,_⟩ := work.issued
    obtain ⟨_,above,_,few⟩ := sums_line at_
    obtain ⟨w₀,op⟩ := op
    have small : (b - 464) / 4 < 12 := by omega
    obtain ⟨l,hl⟩ : ∃ l, fills[(b - 464) / 4]? = some l := ⟨_,List.getElem?_eq_getElem (l := fills) small⟩
    obtain ⟨on,_,below,_⟩ := fills_line hl
    have before : (⟨1,i,1,k,l⟩ : Spot) < ⟨1,i,1,k,n⟩ := by earlier
    obtain ⟨m',r',_,d⟩ := did.prior adm h hr hx ad (((made_mma work.lead.warp work.lead.first did.inside).2 k work.step).2 work.lead.won l on) before
    obtain ⟨w,Y,copy,⟨z,oy,rz⟩,c⟩ := d.copied h key total hl (q := 4 * (u % 2) + a / 32) (by omega)
    rw [show 2 * pair t + (4 * (u % 2) + a / 32) / 4 = u by omega,show (4 * (u % 2) + a / 32) % 4 = a / 32 by omega] at c
    have inW : G.In w (.cell u a b) := (c _).mpr ⟨a,b,rfl,low,rfl,by omega,by omega⟩
    obtain rfl : j = reader ((b - 464) / 4) := by unfold reader; split <;> omega
    have of : Of G runs nm u a b (2*(i * steps ℓ + k)+1) w := ⟨inW,low,.fill hl copy home rfl (by omega) c ⟨z,oy,rz⟩⟩
    have wr : G.Writes w := by rw [copy.writes,oy]; rfl
    refine ⟨_,w,of,wr,
      ?_,
      Exec.BasePath.reach (fill_use hx copy work before (by rw [oy]; rfl) (by rw [op]; rfl) ⟨_,inW,inE⟩)⟩
    rintro rfl
    obtain ⟨_,_,_,_,_,_,ev,_⟩ := copy.issued
    obtain ⟨_,_,_,_,_,_,ev',_⟩ := work.issued
    rw [ev] at ev'; cases ev'; rw [oy] at op; cases op


end Lachesis.GemmFp4.Cells

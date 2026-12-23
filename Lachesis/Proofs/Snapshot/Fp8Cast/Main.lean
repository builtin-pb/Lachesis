import Proofs.Snapshot.Fp8Cast.Safe

/-! # The claim -/

namespace Lachesis.Cast
open Front Flow Pipeline Exec Protocol

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc}
  {h : Host ℓ} {inputs : Warp.Inputs ℓ program runs} {tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t)} {done : Prop}

theorem shs_ne {u a k : Nat} (h : 0 < k) : shs u a k ≠ [] := by simp [shs]; omega
theorem gls_ne {a k : Nat} (h : 0 < k) : gls ℓ a k ≠ [] := by simp [gls]; omega

/-- What an access touches, and that only a payment updates an mbarrier. -/
theorem Seen.touches {S : Story ℓ program runs} {e : E} (s : Seen S G name e) :
    G.fp e ≠ [] ∧ (G.mbUpdate e → ∃ (u : Fin ℓ.nctas) (q : Nat) (i : _), q < 4 ∧ Pays S G name u q i e) := by
  have own {t p k fp op} (o : S.Own G name t p k (.acc ⟨fp,op⟩) e) : G.fp e = fp ∧ G.acc? e = some ⟨.thread,op.mapR Empty.elim⟩ := by
    obtain ⟨_,he⟩ := Own.ev o; exact ⟨by simp [Exec.fp,he,Ev.fp],by simp [Exec.acc?,he]⟩
  have unit {f : E} {fp : List Loc} {op} (he : G.ev e = .unit f ⟨fp,op⟩) : G.fp e = fp ∧ G.acc? e = some ⟨.unit,op⟩ :=
    ⟨by simp [Exec.fp,he],by simp [Exec.acc?,he]⟩
  cases s with
  | arg _ hp o =>
    obtain ⟨f,ac⟩ := own o
    obtain ⟨_,-,hb⟩ := Option.bind_eq_some_iff.mp hp
    have := Warp.mapM_length hb
    exact ⟨by rw [f]; rintro rfl; simp at this,fun up => by simp [Exec.mbUpdate,Exec.upd?,ac,Op.mapR] at up⟩
  | flag _ o | factor _ o => obtain ⟨f,ac⟩ := own o; exact ⟨by rw [f]; exact gls_ne (by decide),fun up => by simp [Exec.mbUpdate,Exec.upd?,ac,Op.mapR] at up⟩
  | make _ _ o | drop _ _ o | test _ o | await _ o => obtain ⟨f,ac⟩ := own o; exact ⟨by rw [f]; exact shs_ne (by decide),fun up => by simp [Exec.mbUpdate,Exec.upd?,ac,Op.mapR] at up⟩
  | @pay t q v hq o => obtain ⟨f,ac⟩ := own o; exact ⟨by rw [f]; exact shs_ne (by decide),fun _ => ⟨t.1,q,some t.2,hq,v,o⟩⟩
  | @fill t q f lead hq o s =>
    cases s with
    | read _ he => obtain ⟨f,ac⟩ := unit he; exact ⟨by rw [f]; exact gls_ne (by decide),fun up => by simp [Exec.mbUpdate,Exec.upd?,ac] at up⟩
    | write _ _ he => obtain ⟨f,ac⟩ := unit he; exact ⟨by rw [f]; exact shs_ne (by decide),fun up => by simp [Exec.mbUpdate,Exec.upd?,ac] at up⟩
    | signal w he => exact ⟨by rw [(unit he).1]; exact shs_ne (by decide),fun _ => ⟨t.1,q,none,hq,t.2,f,w,lead,o,he⟩⟩
  | fetch _ _ o | peek _ _ o => obtain ⟨f,ac⟩ := own o; exact ⟨by rw [f]; exact shs_ne (by decide),fun up => by simp [Exec.mbUpdate,Exec.upd?,ac,Op.mapR] at up⟩
  | keep _ _ o | save _ _ o => obtain ⟨f,ac⟩ := own o; exact ⟨by rw [f]; exact shs_ne (by decide),fun up => by simp [Exec.mbUpdate,Exec.upd?,ac,Op.mapR] at up⟩
  | ship _ _ _ s =>
    cases s with
    | read _ he => obtain ⟨f,ac⟩ := unit he; exact ⟨by rw [f]; exact shs_ne (by decide),fun up => by simp [Exec.mbUpdate,Exec.upd?,ac] at up⟩
    | write _ _ he => obtain ⟨f,ac⟩ := unit he; exact ⟨by rw [f]; exact gls_ne (by decide),fun up => by simp [Exec.mbUpdate,Exec.upd?,ac] at up⟩
  | raise _ _ o | publish _ _ o => obtain ⟨f,ac⟩ := own o; exact ⟨by rw [f]; exact gls_ne (by decide),fun up => by simp [Exec.mbUpdate,Exec.upd?,ac,Op.mapR] at up⟩

/-- Asked for no cast, a thread runs its first ten lines and leaves. -/
theorem idle_line (idle : ∀ t, (kindOf ℓ t (value (tape t) 9)).noop = .skip) {t : Thread ℓ} {p k : Nat} {x : Ev Loc} {e : E}
    (o : (story h inputs tape).Own G name t p k x e) : p < 10 ∨ p = 1113 := by
  obtain ⟨_,_,a,_,row,-,-,-⟩ := o
  have is := sort (kind_mem ℓ t _) row.act
  have no := idle t
  cases is <;> first | exact absurd no ‹_› | omega

/-- … so its accesses are loads of the arguments and of the flag. -/
theorem idle_seen (idle : ∀ t, (kindOf ℓ t (value (tape t) 9)).noop = .skip) {e : E} (s : Seen (story h inputs tape) G name e) :
    (∃ (t : Thread ℓ) (i : Nat) (fp : List Loc) (v : Val), ((ℓ.prog program).env t).bytes (.sp .param) 8 8 (slot i) = some fp ∧ (story h inputs tape).Own G name t i 0 (ld fp v) e) ∨
      ∃ t v, noop ℓ ≠ 0 ∧ (story h inputs tape).Own G name t 9 0 (ld (gls ℓ (noop ℓ) 4) v) e := by
  have no {t p k x} {f : E} (o : (story h inputs tape).Own G name t p k x f) (h' : 10 ≤ p ∧ p < 1113) : False := by
    have := idle_line idle o; omega
  cases s with
  | arg _ hp o => exact .inl ⟨_,_,_,_,hp,o⟩
  | flag pass o => exact .inr ⟨_,_,pass,o⟩
  | factor _ o => exact (no o (by omega)).elim
  | make _ _ o => exact (no o (by omega)).elim
  | drop _ _ o => exact (no o (by omega)).elim
  | @pay t q _ hq o =>
    refine (no o ?_).elim
    have : ∀ q < 4, 10 ≤ fillLine q ∧ fillLine q < 1000 ∧ 10 ≤ joinLine q ∧ joinLine q < 1000 := by decide
    have := this q hq
    unfold payLine; split <;> omega
  | @test t q _ hq o => have := stage_lines q hq; exact (no o (by omega)).elim
  | @await t q _ hq o => have := stage_lines q hq; exact (no o (by omega)).elim
  | @fill t q _ _ hq o => have := stage_lines q hq; exact (no o (by omega)).elim
  | @fetch t q i _ hq hi o => have := stage_lines q hq; have := fetch_lines q hq i hi; exact (no o (by omega)).elim
  | @keep t q i hq hi o => have := stage_lines q hq; have := keep_lines q hq i hi; exact (no o (by omega)).elim
  | @ship t q _ _ hq o => have : ∀ q < 4, 10 ≤ shipLine q ∧ shipLine q < 1113 := by decide
                          exact (no o (this q hq)).elim
  | save _ _ o => exact (no o (by omega)).elim
  | peek _ _ o => exact (no o (by omega)).elim
  | raise _ _ o => exact (no o (by omega)).elim
  | publish _ _ o => exact (no o (by omega)).elim

include h inputs in
theorem idle_flag (idle : ∀ t, (kindOf ℓ t (value (tape t) 9)).noop = .skip) (P : Pipeline.Part program runs G name) (ad : G.Admitted)
    (pass : noop ℓ ≠ 0) {l : Loc} (hl : l ∈ gls ℓ (noop ℓ) 4) : G.Cell l done := by
  have use {m : Loc} (hm : m ∈ gls ℓ (noop ℓ) 4) {e : E} (real : ¬G.IsInit e) (hin : G.In e m) :
      ∃ t v, (story h inputs tape).Own G name t 9 0 (ld (gls ℓ (noop ℓ) 4) v) e := by
    obtain ⟨j,hj,rfl⟩ := gls_at hm
    obtain ⟨_,_,form⟩ := gl_form (ℓ := ℓ) (noop ℓ + j)
    rcases seen (h := h) (inputs := inputs) (fun t no => (no (idle t)).elim) P real (.inl (List.ne_nil_of_mem hin)) with ⟨m,hf,obj⟩|s
    · have : gl ℓ (noop ℓ + j) = m := by simpa [Exec.In,hf] using hin
      rw [form] at this; subst this
      rcases obj with ⟨_,_,_,h⟩|⟨_,h⟩ <;> cases h
    rcases idle_seen idle s with ⟨_,_,_,_,hp,o⟩|⟨t,v,_,o⟩
    · obtain ⟨_,_,h'⟩ := param_form hp ((in_own o).mp hin)
      rw [form] at h'; cases h'
    · exact ⟨t,v,o⟩
  have start {m : Loc} (hm : m ∈ gls ℓ (noop ℓ) 4) {w : E} (hi : G.IsInit w) (hin : G.In w m) : ∃ n, G.wv w = .num n := by
    obtain ⟨j,hj,rfl⟩ := gls_at hm
    rw [P.init hi hin]
    exact (held_num (h.flag (noop ℓ,4) (by simp [float?,pass])) (j := j) hj).2
  have quiet {m : Loc} (hm : m ∈ gls ℓ (noop ℓ) 4) {e : E} (real : ¬G.IsInit e) (hin : G.In e m) : G.Data e ∧ ¬G.Writes e := by
    obtain ⟨_,_,o⟩ := use hm real hin
    obtain ⟨_,he⟩ := Own.ev o
    exact ⟨.read he,by simp [Exec.Writes,Exec.acc?,he,Op.mapR,Op.writes]⟩
  refine .read_only ?_ (start hl) (quiet hl) (fun {e} real hin rd => number ad rd fun w m hf => ?_) ad
  · obtain ⟨j,-,rfl⟩ := gls_at hl
    obtain ⟨_,_,form⟩ := gl_form (ℓ := ℓ) (noop ℓ + j)
    rw [P.space,form]; exact fun h => by rcases h with h|h <;> cases h
  · obtain ⟨hw,-,hin',hl'⟩ := ad.wf.rf_wf _ _ _ hf
    obtain ⟨_,_,o⟩ := use hl real hin
    have mem := (in_own o).mp hl'
    exact start mem (by by_contra real'; exact (quiet mem real' hin').2 hw) hin'

/-- A shared byte is safe wherever it lies. -/
theorem Play.shared_cell (pl : Play h inputs tape G name) {u : Fin ℓ.nctas} {a k : Nat} (hi : 1024 ≤ a ∧ a + k ≤ 25648) {e : E} {l : Loc}
    (real : ¬G.IsInit e) (hl : G.In e l) (mem : l ∈ shs u a k) : G.Cell l done := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  have := List.mem_range.mp hj
  rcases Nat.lt_or_ge (a+j) 17408 with h1|h1
  · exact pl.in_cell (by omega)
  rcases Nat.lt_or_ge (a+j) 25600 with h2|h2
  · exact pl.out_cell (by omega)
  rcases Nat.lt_or_ge (a+j) 25632 with h3|h3
  · exact pl.gate_cell (by omega) real hl
  refine pl.staging_cell ?_ (by omega)
  cases pl.shared (by omega) real hl with
  | staging am _ _ => exact am
  | input | output | gate => omega

theorem Play.buffer_cell (pl : Play h inputs tape G name) {a k : Nat} (all : ∀ j < k, (ℓ.allocLoc 1 (a+j)).isSome) {l : Loc} (mem : l ∈ gls ℓ a k) :
    G.Cell l done := by
  obtain ⟨j,hj,rfl⟩ := gls_at mem; exact pl.global_cell (all j hj)

/-- **Every location is safe**, whether the launch casts or not. -/
theorem cells (hr : (ℓ.prog program).Runs runs) (he : (ℓ.prog program).Executes runs G) (ad : G.Admitted) (P : Pipeline.Part program runs G name)
    (mode : Play h inputs tape G name ∨ ∀ t, (kindOf ℓ t (value (tape t) 9)).noop = .skip)
    {e : E} {l : Loc} (real : ¬G.IsInit e) (hl : G.In e l) : G.Cell l done := by
  have go : ∀ t, (kindOf ℓ t (value (tape t) 9)).noop ≠ .skip → ¬Skipped ℓ program := fun t => by
    rcases mode with pl|idle
    · exact fun _ => pl.casts
    · exact fun no => (no (idle t)).elim
  have word {m} (hf : G.fp e = [m]) (obj : (∃ c w n, m = .meet c w n) ∨ ∃ c, m = .bar c 0) : G.Cell l done := by
    obtain rfl : l = m := by simpa [Exec.In,hf] using hl
    rcases obj with ⟨c,w,m,rfl⟩|⟨c,rfl⟩
    · exact meet_cell hr he ad c w m
    · obtain ⟨t,p,i,r,_,_,_,rfl,row,-⟩ := Story.bar_cases (S := story h inputs tape) P hl real
      rcases mode with pl|idle
      · exact pl.bar_cell t.1
      · cases sort (kind_mem ℓ t _) row.act with
        | bar no _ => exact (no (idle t)).elim
  have mem : l ∈ G.fp e := hl
  rcases mode with pl|idle
  · cases pl.place real hl with
    | word hf obj => exact word hf obj
    | param hp o => exact arg_cell (h := h) (inputs := inputs) P go ad hp ((in_own o).mp hl)
    | shared hi fe _ => exact pl.shared_cell hi real hl (fe ▸ mem)
    | input hp hi fe => exact pl.buffer_cell (fun j hj => by rw [Nat.add_assoc]; exact (held_num (h.read_only_held pl.casts hp) (by omega)).1) (fe ▸ mem)
    | output fe all => exact pl.buffer_cell all (fe ▸ mem)
  rcases seen (h := h) (inputs := inputs) go P real (.inl (List.ne_nil_of_mem hl)) with ⟨m,hf,obj⟩|s
  · exact word hf obj
  rcases idle_seen idle s with ⟨_,_,_,_,hp,o⟩|⟨_,_,pass,o⟩
  · exact arg_cell (h := h) (inputs := inputs) P go ad hp ((in_own o).mp hl)
  · exact idle_flag (h := h) (inputs := inputs) idle P ad pass ((in_own o).mp hl)

/-- **The cast is safe for every launch its host makes.** -/
theorem safe (h : Host ℓ) : (ℓ.prog program).Safe := by
  refine Prog.safe_of_sound program.body.length (no_cancel ℓ) (defined h) (fun runs hr E G he ad => ?_)
    fun runs hr E G he D hang ends => never_stalls h hr he hang ends
  have T := h.told (issued := runs) (fun _ => List.prefix_rfl) hr.later he ad
  choose z run using hr.1
  choose tape _ using fun t => Flow.of_run (run t)
  obtain ⟨name,P,cov⟩ := Part.full he
  have nc := he.coherent hr (no_nc ℓ)
  have kind (t) : (kindOf ℓ t (value (tape t) 9)).noop = .skip ↔ Skipped ℓ program := by rw [T.kind t (tape t)]; exact skips h t
  have mode : Play h T.inputs tape G name ∨ ∀ t, (kindOf ℓ t (value (tape t) 9)).noop = .skip := by
    by_cases skip : Skipped ℓ program
    · exact .inr fun t => (kind t).mpr skip
    · have W := Story.whole (S := story h T.inputs tape) P (.full he)
      exact .inl ⟨⟨P,ad,W.kept,skip,fun t e => skip ((kind t).mp e),T.meets h tape skip⟩,W,cov,nc⟩
  have go : ∀ t, (kindOf ℓ t (value (tape t) 9)).noop ≠ .skip → ¬Skipped ℓ program := fun t no skip => no ((kind t).mpr skip)
  have access {e : E} (mem : G.IsMemOp e) (real : ¬G.IsInit e) := seen (h := h) (inputs := T.inputs) go P real (.inr mem)
  have cancel : ∀ e l, ¬G.CancelIn e l := by
    rintro e l ⟨_,i,r,hi,ha⟩
    obtain ⟨b,he'⟩ := unitOf_some hi
    obtain ⟨_,_,_,_,_,-,⟨_,_,_,_,_,_,_,-,o,-⟩|⟨_,_,_,_,_,-,o,-⟩⟩ := (story h T.inputs tape).unit_shape P he' <;>
    · obtain ⟨_,hf⟩ := Own.ev o
      simp [Exec.asyncOp,hf] at ha
  have wide : ∀ e, G.IsMemOp e → G.fp e ≠ [] := by
    intro e mem
    by_cases real : G.IsInit e
    · obtain ⟨_,_,he⟩ := real; simp [Exec.fp,he]
    rcases access mem real with ⟨l,hf,-⟩|s
    · simp [hf]
    · exact s.touches.1
  obtain ⟨race,left,valid,fin⟩ := he.sound ad (KLaunch.initial_clear ℓ program) cancel wide
    (fun real _ hl => cells (h := h) (inputs := T.inputs) hr he ad P mode real hl)
  refine ⟨fun t => (next h hr he ad t).1,race,left,?_,valid,nc,fin⟩
  rintro ⟨a,up,late,-⟩
  have mem : G.IsMemOp a := by
    rcases up with ⟨_,_,up⟩|up
    · have := update_facts up rfl; exact .inl this.1
    · have := update_facts up rfl; exact .inl this.1
  have real : ¬G.IsInit a := by
    rintro ⟨_,_,he⟩; rcases up with ⟨_,_,up⟩|up <;> simp [Exec.upd?,Exec.acc?,he] at up
  rcases access mem real with ⟨l,hf,obj⟩|s
  · have hl : G.In a l := by simp [Exec.In,hf]
    rcases obj with ⟨c,w,m,rfl⟩|⟨c,rfl⟩
    · rcases (Warp.meet_counted hr.later he.upTo c w m).acc a hl real with ⟨_,_,_,_,_,ha⟩|⟨_,_,_,_,_,ha⟩|⟨_,_,_,_,_,_,ha⟩ <;>
        simp [Exec.mbUpdate,Exec.upd?,Exec.acc?,ha,Op.mapR] at up
    · obtain ⟨_,_,_,_,_,_,_,-,-,-,⟨-,ha⟩|⟨-,ha⟩⟩ := Story.bar_cases (S := story h T.inputs tape) P hl real <;>
        simp [Exec.mbUpdate,Exec.upd?,Exec.acc?,ha,Op.mapR] at up
  rcases mode with pl|idle
  · obtain ⟨u,q,i,hq,pay⟩ := s.touches.2 up
    obtain ⟨s,rv,ph,-⟩ := pl.pay_open hq pay
    rw [rv] at late; change 0 < s.phase at late; omega
  · rcases idle_seen idle s with ⟨_,_,_,_,-,o⟩|⟨_,_,-,o⟩ <;>
    · obtain ⟨_,ha⟩ := Own.ev o
      simp [Exec.mbUpdate,Exec.upd?,Exec.acc?,ha,Op.mapR] at up

/-- **The kernel's claim**: it decodes, the contract admits launches, and each is safe and has a complete run. -/
theorem kernel_claim : KernelClaim text Contract := claim fun _ h => safe h

end Lachesis.Cast

import Kernels.Cast.Defined
import Kernels.Cast.Gates
import Kernels.Cast.Pipeline.Progress

/-! # The cast never hangs

A stall's least waiting thread would wait at a stage's mbarrier, the rendezvous and the barrier being ruled out. All that
pays there is at earlier lines, so it has been paid. -/

namespace Lachesis.Cast
set_option maxRecDepth 16384
open Front Flow Pipeline Exec text

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {name : E → Name (Thread ℓ) Loc} {D : E → Prop}

/-- A thread's arrival for stage `q`. -/
theorem has_pay {k : Kind} {q : Nat} (go : k.noop ≠ .skip) (hq : q < 4) : (if k.lead then fillLine q + 1 else joinLine q,
    .arrive (.lit (25600 + 8*q)) (.lit (if k.lead then 8192 else 0))) ∈ script k := by
  have at_ {z : Nat × Act Term} (l : Leg) (hl : l ∈ legs k) (hz : z ∈ l.acts) : z ∈ script k := List.mem_flatMap.mpr ⟨l,hl,hz⟩
  interval_cases q
  · exact at_ (readyLeg k.lead k.scale) (by simp [legs,go]) (by cases h : k.lead <;> simp [readyLeg,refill,fillLine,joinLine])
  · exact at_ (readyLeg k.lead k.scale) (by simp [legs,go]) (by cases h : k.lead <;> simp [readyLeg,refill,fillLine,joinLine])
  · exact at_ (turnLeg k.lead 0) (by simp [legs,go]) (by cases h : k.lead <;> simp [turnLeg,refill,fillLine,joinLine])
  · exact at_ (turnLeg k.lead 1) (by simp [legs,go]) (by cases h : k.lead <;> simp [turnLeg,refill,fillLine,joinLine])

theorem before_await {q : Nat} (hq : q < 4) : 24 + 2*q < awaitLine q ∧ fillLine q + 1 < awaitLine q ∧ joinLine q < awaitLine q ∧
    awaitLine q < 1053 := by interval_cases q <;> decide

variable {h : Host ℓ} {inputs : Warp.Inputs ℓ program runs} {tape : ∀ t, Tape ((ℓ.prog program).env t) (runs t)}

/-- **No thread is left waiting for a copy.** -/
theorem Scene.supplied {H : Exec (ids (Thread ℓ) Nat Nat Loc) {e // D e}} (sc : Scene h inputs tape H fun e => name e.1)
    (whole : (story h inputs tape).Whole H fun e => name e.1) (P : Layout program runs G name)
    (cov : ∀ n, ((ℓ.prog program).evAt runs n).isSome → ∃ e, name e = n) (res : G.RestrictsTo D H)
    {q k i : Nat} (hq : q < 4) (F : (story h inputs tape).Front G D (awaitLine q) k) {t : Thread ℓ} {r : StepOut Loc}
    (R : (story h inputs tape).Row t i (awaitLine q) (.wait (.lit (25600 + 8*q))) r) {b : E} (un : ¬D b) {w : Val}
    (hb : G.ev b = .own t (t,i) 1 (.acc ⟨Cast.gate t.1 q,.read (.strong .acquire .cta) (.wait (.parity false)) w⟩)) : ¬G.Blocked D H b := by
  intro stuck
  obtain ⟨early,l1,l2,l3⟩ := before_await hq
  obtain ⟨u,τ⟩ := t
  let τ₀ : Fin ℓ.nthreads := ⟨0,by rw [h.threads]; decide⟩
  have lead := Scene.lead_kind (tape := tape) (t := (u,τ₀)) rfl
  -- the mbarrier is made, and not ended: its end is past a bar the waiting thread has not come to
  obtain ⟨n,r₀,make,ev⟩ := F.did P cov res (has_make (sc.go (u,τ₀)) hq lead) early
  obtain ⟨fp,c,hm,hc,rfl⟩ := id make.record
  obtain rfl := h.bytes_shared hm (by change 25600 + 8*q + 8 ≤ _; omega)
  obtain rfl : c = parties := by cases hc; rfl
  obtain ⟨z,-,oz⟩ := ev (j := 0) (m := 0) rfl
  have clean : ∀ e, ¬Drops (story h inputs tape) H (fun e => name e.1) u q e := by
    rintro e ⟨σ,v,-,o⟩
    obtain ⟨n,r',y,a,bar,oa,ho,hr⟩ := (sc.meets u).reached sc.part (sc.keeps _) sc.ad (t := (u,τ)) o rfl rfl (β := 1053)
      (by simp [meetsAt,bars]) (by omega)
    obtain ⟨fp,v,w',hm,rfl⟩ := id R.record
    obtain ⟨e',o'⟩ := whole.prior oa ho hr R (k' := 1) (j := 0) (.inl l3) rfl
    obtain ⟨i',j',_,_,R',hx,hn,-⟩ := o'
    obtain ⟨rfl,_,rfl⟩ := R'.same R
    obtain ⟨_,j,eq,hb',at_⟩ := Prog.own_name P.at_ hb
    cases eq
    simp only [ownAt,R.row,Option.bind_some] at at_
    suffices e'.1 = b from un (this ▸ e'.2)
    apply P.inj
    cases j with
    | succ => cases at_
    | zero => cases j' with
      | succ => cases hx
      | zero => exact hn.trans hb'.symm
  obtain ⟨i,no⟩ := Gate.lacks (sc.gate hq clean (τ := τ₀) rfl oz) sc.ad hb stuck
  apply no
  cases i with
  | some σ =>
    have act := has_pay (sc.go (u,σ)) hq
    have who : (kindOf ℓ (u,σ) (value (tape (u,σ)) 9)).lead = (σ.val == 0) := rfl
    obtain ⟨n,r',R',ev⟩ := F.did P cov res act (by split <;> assumption)
    obtain ⟨fp,v,hm,rfl⟩ := id R'.record
    obtain rfl := h.bytes_shared hm (by change 25600 + 8*q + 8 ≤ _; omega)
    obtain ⟨e,-,o⟩ := ev (j := 0) (m := 0) rfl
    refine ⟨e,v,?_⟩
    unfold payLine
    rw [who] at o
    by_cases s : σ.val = 0 <;> simpa [s,Term.eval,Cast.gate,shs] using o
  | none =>
    obtain ⟨n,r',R',ev⟩ := F.did P cov res (has_fill (sc.go (u,τ₀)) hq lead) (by omega)
    obtain ⟨ls,ld,lm,v,w',-,-,hm,rfl⟩ := id R'.record
    obtain rfl := h.bytes_shared hm (by change 25600 + 8*q + 8 ≤ _; omega)
    obtain ⟨f,hf,o⟩ := ev (j := 0) (m := 0) rfl
    -- the copy it started is done
    have third : ((tileRec ls ld (Cast.gate u q) [] ((Term.lit 8192).eval ((story h inputs tape).ρ (u,τ₀)) % 2^32) v w').unit[0]?).bind (·[2]?) =
        some (.signal (Cast.gate u q) (.mb 0 (-8192)) w') := rfl
    obtain ⟨e,he⟩ := cov (.unit (u,τ₀) n 0 2) (by simp only [Prog.evAt,R'.row,Option.bind_some]; rfl)
    obtain ⟨f₀,b₀,ev₀,hf₀,-⟩ := Prog.unit_ev P.at_ he R'.row third
    obtain rfl := P.inj (hf₀.trans hf.symm)
    have de : D e := F.hang.2.2.1 e f f.2 (by simp [Exec.issueOf,ev₀])
    obtain ⟨f₁,⟨fp,op⟩,ev₁,hf₁,eq⟩ := Prog.unit_ev (P.restrict res).at_ (e := ⟨e,de⟩) he R'.row third
    obtain rfl := (P.restrict res).inj (hf₁.trans hf.symm)
    refine ⟨⟨e,de⟩,τ₀,f₁,w',rfl,o,?_⟩
    rw [ev₁]
    cases op <;> simp [Op.mapR,Access.signal] at eq ⊢
    exact eq

theorem never_stalls (h : Host ℓ) (hr : (ℓ.prog program).Runs runs) (hx : (ℓ.prog program).Executes runs G) (hang : G.HangAt D)
    (nf : ∀ e t r k, D e → G.ev e ≠ .own t r k .fail)
    (ends : ∀ t, (∀ e, G.thOf e = some t → D e) → ∃ s, Run ((ℓ.prog program).env t) ((ℓ.prog program).env t).start (runs t) s ∧
      ∀ r y, ¬Valid ((ℓ.prog program).env t) s r y) : False := by
  have T := h.told_stall hr hx hang
  have : ∀ t, ∃ x : Tape ((ℓ.prog program).env t) (runs t), (∀ e, G.thOf e = some t → D e) → Exited ((ℓ.prog program).env t) (x.st (runs t).length) := by
    intro t
    by_cases all : ∀ e, G.thOf e = some t → D e
    · obtain ⟨s,run,out⟩ := ends t all
      obtain ⟨x,rfl⟩ := of_run run
      have quiet : ∀ r ∈ runs t, r.fails = false := by
        simpa using quiet_before hx nf (i := (runs t).length) (t := t) (fun he _ => all _ (by simp [Exec.thOf,he]))
      exact ⟨x,fun _ => (T.steps h x quiet).resolve_right fun ⟨r,y,v⟩ => out r y v⟩
    · obtain ⟨x,-⟩ := of_run (hr.1 t).choose_spec
      exact ⟨x,fun a => (all a).elim⟩
  choose tape gone using this
  obtain ⟨t,i,p,k,x,b,wait,hb,at_,F⟩ := (story h T.inputs tape).front nf hx hang gone
  obtain ⟨r,a,row,mem,kind⟩ := (story h T.inputs tape).waits (F.live wait hb) hx.upTo hb wait.2.1
  rw [at_] at mem kind
  have is := sort (kind_mem ℓ t (value (tape t) 9)) mem
  have cast : ¬Skipped ℓ program := fun skip => by
    have stop : (kindOf ℓ t (value (tape t) 9)).noop = .skip := by rw [T.kind]; exact (skips h t).mpr skip
    rcases kind with ⟨m,-⟩|⟨-,rfl,-⟩|⟨_,_,_,rfl,-⟩
    · cases is <;> first | (exact absurd stop (by assumption)) | cases m
    · cases is; exact absurd stop (by assumption)
    · cases is; exact absurd stop (by assumption)
  obtain ⟨name,P,cov⟩ := Layout.full hx
  obtain ⟨H,res,ad,stuck⟩ := id hang.2.2.2.2
  have W := Story.whole (S := story h T.inputs tape) (P.stall hx hang nf res) (Protocol.Prefix.stall hx hang res)
  have sc : Scene h T.inputs tape H fun e => name e.1 := ⟨P.stall hx hang nf res,ad,W.kept,cast,
    fun t e => cast ((skips h t).mp (by rw [← T.kind t (tape t)]; exact e)),T.meets h tape cast⟩
  rcases kind with ⟨m,sync,rfl,v,rfl⟩|⟨R,-,rfl⟩|⟨m,fp,w,rfl,R,rfl,hm,rfl⟩
  · exact (F.warp (.unpaired single.2) hr res ad (fun t u _ => T.crew h tape t u) at_ mem m sync row wait hb).not_blocked (stuck b wait trivial)
  · exact (F.bar P (T.meets h tape cast t.1) res ad R wait hb).not_blocked (stuck b wait trivial)
  · cases is with
    | await _ hq =>
      obtain rfl := h.bytes_shared hm (by change 25600 + 8*_ + 8 ≤ _; omega)
      exact sc.supplied W P cov res hq F R wait.1 hb (stuck b wait trivial)

#print axioms never_stalls
end Lachesis.Cast

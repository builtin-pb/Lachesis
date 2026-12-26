import Kernels.GemmFp4.Published

/-! # Ruling out a stalled parity wait from the phase history -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {stop : Thread ℓ → Nat} {name : E → Name (Thread ℓ) Loc} {runs : Thread ℓ → List (StepOut Loc)}

/-- Every object operation on a live word has an isolated initialization. -/
theorem Window.seeded (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
    (hr : (ℓ.prog text.program).Runs runs) (hx : Window ℓ text.program runs X stop) (ad : X.Admitted)
    (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
    (inj : Function.Injective name) (limit : ∀ t, stop t ≤ (runs t).length)
    (w : Word) (real : w.Real ℓ) (e : E) (at_ : X.fp e = w.fp) (obj : X.obj e) :
    ∃ z, (ledger stop X name).Word X w z ∧ X.fp z = w.fp := by
  have hl : octet w.home w.off ∈ w.fp := Word.mem_fp.mpr ⟨rfl,le_rfl,by omega⟩
  obtain ⟨z,t,k,seed,ev,_⟩ := hx.observed_init a h hr ad named inj limit real obj
    (by rw [Exec.In,at_]; exact hl)
  have word : X.fp z = w.fp := by rw [Exec.fp,ev]; rfl
  have here : X.In z (octet w.home w.off) := by rw [Exec.In,word]; exact hl
  refine ⟨z,⟨⟨_,here⟩,by rw [Exec.Writes,acc?,ev]; rfl,by simp [Exec.Reads,acc?,ev,Op.reads],
    ?_,?_,?_,?_,?_⟩,word⟩
  · rw [wv,acc?,ev]
    change Val.mbar (MbState.fresh _) = w.mode.state 0 ∅
    simp [Word.mode,Ring.Mode.state,Ring.Mode.came,Ring.Mode.debt,Ring.Mode.brought,MbState.fresh]
  · rintro b wr ⟨l,mem,inz⟩
    by_cases ni : X.IsInit b
    · exact .inl ⟨ni,not_init_own ev⟩
    rw [Exec.In,word] at inz
    obtain ⟨j,lt,rfl⟩ := mem_bytes.mp inz
    have lo : w.off + j < 104 := by have := (Word.bounds real).2; omega
    rcases hx.written a h hr ad named lo ni wr mem with ⟨_,q,o,n,origin,began,left,right⟩|⟨u,re,arr⟩
    · have eq := seeds_apart _ origin _ (Word.seed real) (by dsimp only; omega) (by dsimp only; omega)
      cases eq
      exact .inr (.inl (began.one inj origin seed))
    obtain ⟨_,_,pay⟩ := arr
    have fp := (hx.update a h hr ad named pay).2
    obtain rfl := Word.apart real re inz (by rw [← fp]; exact mem)
    exact .inr (.inr ⟨_,_,pay⟩)
  · intro b ob same _
    obtain ⟨z',_,_,other,_,before⟩ := hx.observed_init a h hr ad named inj limit real ob ((same _).mpr here)
    exact .inr ((other.one inj (Word.seed real) seed) ▸ before)
  · rintro b ⟨_,_,pay⟩ l
    rw [Exec.In,Exec.In,word,(hx.update a h hr ad named pay).2]
  · rintro b ⟨_,_,_,_,_,_,_,_,_,_,_,_,test⟩ l
    rw [Exec.In,Exec.In,word,Exec.fp,test]; rfl

theorem Window.rules (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
    (hr : (ℓ.prog text.program).Runs runs) (hx : Window ℓ text.program runs X stop) (ad : X.Admitted)
    (named : ∀ e, (ℓ.prog text.program).evAt runs (name e) = some ((X.ev e).mapE name))
    (inj : Function.Injective name) (limit : ∀ t, stop t ≤ (runs t).length) :
    (ledger stop X name).Rules X := by
  have seed := hx.seeded a h hr ad named inj limit
  refine ⟨hx.events.finite_noninitial,Word.valid,?_,fun ar => ledger_bounds ar,
    fun ar ar' => ledger_unique inj ar ar',fun ar ar' => ledger_seat ar ar',
    fun ar => (hx.update a h hr ad named ar).1,fun wait => ledger_test wait,
    fun ar pre => hx.reuse a h hr ad named limit ar pre,fun wait _ => hx.floor a h hr ad limit wait⟩
  rintro w ⟨e,⟨n,p,ar⟩|⟨n,wait⟩⟩
  · obtain ⟨upd,fp⟩ := hx.update a h hr ad named ar
    exact (seed w ar.1 e fp (upd.modifies (Ring.Mode.upd_obj w.mode p)).obj).imp fun _ s => s.1
  · obtain ⟨real,_,_,_,_,_,_,_,_,_,_,ev⟩ := wait
    exact (seed w real e (by rw [Exec.fp,ev]; rfl) (by rw [Exec.obj,Exec.acc?,ev];rfl)).imp fun _ s => s.1

namespace Stall
variable {C : Stall ℓ} {t : Thread ℓ} {c : Slot} {k : Nat}

theorem First.no_parity (first : C.First t c k)
    (a : ℓ.Admits text.program) (h : Contract ℓ text.program) : c.spot.pc ∉ asks := by
  have seed := C.window.seeded a h C.run C.admitted C.named
    (fun _ _ eq => Subtype.ext (C.exec.choose_spec.1 eq)) C.limit
  have rules := C.window.rules a h C.run C.admitted C.named
    (fun _ _ eq => Subtype.ext (C.exec.choose_spec.1 eq)) C.limit
  intro line
  obtain ⟨w,n,real,ask,b,wait,e,o,sc,x,y,poll,ev⟩ := first.parity h line
  obtain ⟨z,word,fp⟩ := seed w real e (by rw [Exec.fp,poll]; rfl) (by rw [Exec.obj,acc?,poll]; rfl)
  apply Exec.AnswersLast.not_blocked _ (C.blocked b wait)
  refine rules.parity_answer C.admitted word (m := n) rfl
    (fun l => by rw [Exec.In,Exec.In,fp,Exec.fp,ev]; rfl) ⟨_,_,_,_,_,_,_,ev⟩ ?_ ?_
  · rintro j rfl
    exact first.filled a h real ask (fun lt slot op hf pay => present a h lt slot op real hf pay)
  exact fun full => spared a h (returned_waits a h rules) real ask first.here (supplied full)

end Stall
end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Stall.First.no_parity

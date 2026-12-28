import Kernels.GemmFp4.Spared

/-! # The parity operand of every poll and blocking read -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2800000
variable {ℓ : KLaunch} {t : Thread ℓ} {p : Spot} {x : Nat → Nat}

/-- The waits that acquire: for a stage, by its loader and its reader, and for the pair's last word. The others are relaxed. -/
def heeds : List Nat := [226,227,457,608,885]

/-- The parity a wait asks for, and that every one but the relay's has the cluster's scope. -/
theorem asked {w : Word} {n : Nat} (real : w.Real ℓ) (a : Asks ℓ w n t p) :
    (∃ o sc d b, callAt t p x = wait o sc d (place (rank t) w.off) b ∧ (b % 2 == 1) = (n % 2 == 0) ∧ (p.pc ∈ heeds → o = .acquire) ∧ (p.pc = 608 ∨ sc = .cluster)) ∧ w.home = t.1.val ∧ p.pc ∈ control ∧ 146 < p.pc := by
  have own := own_eq t
  have bit {a b : Nat} (e : a % 2 = 1 ↔ b % 2 = 0) : (a % 2 == 1) = (b % 2 == 0) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]; exact e
  have step (N : Nat) : N / steps ℓ * steps ℓ + N % steps ℓ = N := by rw [Nat.mul_comm]; exact Nat.div_add_mod ..
  cases w with
  | full u g =>
    have g5 : g < 5 := real.2
    obtain ⟨rfl,⟨_,_,rfl⟩ | ⟨_,q,rfl,rfl⟩⟩ := a
    · refine ⟨⟨.acquire,.cluster,209,((5*n+g) / 5 + 1) % 2,?_,bit (by omega),fun _ => rfl,.inr rfl⟩,rfl,(by decide : 227 ∈ control),(by decide : 146 < 227)⟩
      change wait _ _ _ (place (rank t) (full' (((5*n+g) / steps ℓ * steps ℓ + (5*n+g) % steps ℓ) % 5))) ((((5*n+g) / steps ℓ * steps ℓ + (5*n+g) % steps ℓ) / 5 + 1) % 2) = _
      rw [step,show (5*n+g) % 5 = g by omega]; rfl
    refine ⟨?_,rfl,?_⟩
    · split
      · refine ⟨.acquire,.cluster,421,(5*q+g) / 5 % 2,?_,bit (by omega),fun _ => rfl,.inr rfl⟩
        change wait _ _ _ (place (rank t) (full' (((5*q+g) / steps ℓ * steps ℓ + (5*q+g) % steps ℓ) % 5))) (((5*q+g) / steps ℓ * steps ℓ + (5*q+g) % steps ℓ) / 5 % 2) = _
        rw [step,show (5*q+g) % 5 = g by omega]; rfl
      · refine ⟨.acquire,.cta,568,(5*q+g) / 5 % 2,?_,bit (by omega),fun _ => rfl,.inl rfl⟩
        change wait _ _ _ (place (rank t) (full' (((5*q+g) / steps ℓ * steps ℓ + (5*q+g) % steps ℓ) % 5))) (((5*q+g) / steps ℓ * steps ℓ + (5*q+g) % steps ℓ) / 5 % 2) = _
        rw [step,show (5*q+g) % 5 = g by omega]; rfl
    · split <;> [exact ⟨(by decide : 457 ∈ control),(by decide : 146 < 457)⟩; exact ⟨(by decide : 608 ∈ control),(by decide : 146 < 608)⟩]
  | empty u g =>
    obtain ⟨w5,rfl,rest⟩ := a
    have g5 : g < 5 := real.2
    rcases rest with ⟨_,rfl⟩ | ⟨j,hj,e,rfl⟩
    · refine ⟨⟨.acquire,.cluster,208,((5*n+g) / 5 + 1) % 2,?_,bit (by omega),fun _ => rfl,.inr rfl⟩,rfl,(by decide : 226 ∈ control),
        (by decide : 146 < 226)⟩
      change wait _ _ _ (place (rank t) (empty' (((5*n+g) / steps ℓ * steps ℓ + (5*n+g) % steps ℓ) % 5))) ((((5*n+g) / steps ℓ * steps ℓ + (5*n+g) % steps ℓ) / 5 + 1) % 2) = _
      rw [step,show (5*n+g) % 5 = g by omega]; rfl
    · refine ⟨⟨.relaxed,.cluster,293 + 9*j,((turns ℓ (pair t) * steps ℓ + 0 + j) / 5 + 1) % 2,?_,bit (by omega),fun no => absurd no ((by decide : ∀ j < 5, 325 + 9*j ∉ heeds) j hj),.inr rfl⟩,rfl,?_⟩
      · have : (turns ℓ (pair t) * steps ℓ + 0 + j) % 5 = g := by omega
        rw [Word.off,← this]
        interval_cases j <;> rfl
      · exact ⟨(by decide : ∀ j < 5, 325 + 9*j ∈ control) j hj,show 146 < 325 + 9*j by omega⟩
  | accFull u =>
    obtain ⟨_,rfl,i,rfl,rfl⟩ := a
    exact ⟨⟨.relaxed,.cluster,676,i % 2,rfl,bit (by omega),fun no => absurd no (by decide : 728 ∉ heeds),.inr rfl⟩,rfl,(by decide : 728 ∈ control),(by decide : 146 < 728)⟩
  | accEmpty z =>
    obtain ⟨w4,r0,rfl,⟨_,rfl⟩ | ⟨rfl,rfl⟩⟩ := a
    · exact ⟨⟨.relaxed,.cluster,414,(n+1) % 2,rfl,bit (by omega),fun no => absurd no (by decide : 448 ∉ heeds),.inr rfl⟩,by rw [Word.home]; omega,(by decide : 448 ∈ control),(by decide : 146 < 448)⟩
    · exact ⟨⟨.relaxed,.cluster,591,(turns ℓ (pair t)+1) % 2,rfl,bit (by omega),fun no => absurd no (by decide : 640 ∉ heeds),.inr rfl⟩,by rw [Word.home]; omega,(by decide : 640 ∈ control),(by decide : 146 < 640)⟩
  | paired u =>
    obtain ⟨w0,rfl,rfl,rfl⟩ := a
    exact ⟨⟨.acquire,.cluster,850,0,rfl,rfl,fun _ => rfl,.inr rfl⟩,rfl,(by decide : 885 ∈ control),(by decide : 146 < 885)⟩


def Word.fp (w : Word) := bytes w.home w.off 8

theorem wait_steps {env : Env Reg Loc} {s z : State} {r : StepOut Loc}
    {a b d : Nat} {o : Rd} {sc : Scope} {fp : List Loc}
    (mb : env.mbar (.sp .shared) a = some fp) (v : Took env s (wait o sc d a b) r z) :
    ∃ x y, r.own = [[.acc ⟨fp,.read (.strong .relaxed sc) (.test (.parity (b % 2 == 1))) x⟩],
      [.acc ⟨fp,.read (.strong o sc) (.wait (.parity (b % 2 == 1))) y⟩]] := by
  obtain ⟨told,pick,step⟩ := v
  simp only [wait,Instr.step,TState.val,mb,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := step
  exact ⟨_,_,rfl⟩

theorem Asks.record (h : Contract ℓ text.program) {w : Word} {n : Nat} (real : w.Real ℓ) (a : Asks ℓ w n t p)
    {s z : State} {r : StepOut Loc}
    (v : Took ((ℓ.prog text.program).env t) s (callAt t p (data s)) r z) :
    ∃ o sc x y, r.own = [[.acc ⟨w.fp,.read (.strong .relaxed sc) (.test (.parity (n % 2 == 0))) x⟩],
      [.acc ⟨w.fp,.read (.strong o sc) (.wait (.parity (n % 2 == 0))) y⟩]] ∧ (p.pc ∈ heeds → o = .acquire) ∧ (p.pc = 608 ∨ sc = .cluster) := by
  obtain ⟨⟨o,sc,d,b,call,par,acq⟩,home,_⟩ := asked (x := data s) real a
  rw [call] at v
  have mb := h.mbar (t := t) .own real.off.1 real.off.2
  simp only [Word.fp,home,← par]
  obtain ⟨x,y,own⟩ := wait_steps mb v
  exact ⟨o,sc,x,y,own,acq⟩

theorem Stall.First.parity {C : Stall ℓ} {c : Slot} {k : Nat} (first : C.First t c k)
    (h : Contract ℓ text.program) (line : c.spot.pc ∈ Stall.asks) :
    ∃ (w : Word) (n : Nat), w.Real ℓ ∧ Asks ℓ w n t c.spot ∧
      ∃ b, C.X.WaitsAt C.D b ∧ ∃ e o sc x y, C.H.ev e = .own t (t,C.stop t) 0
        (.acc ⟨w.fp,.read (.strong .relaxed sc) (.test (.parity (n % 2 == 0))) x⟩) ∧
        C.X.ev b = .own t (t,C.stop t) 1 (.acc ⟨w.fp,.read (.strong o sc) (.wait (.parity (n % 2 == 0))) y⟩) := by
  obtain ⟨w,n,real,ask⟩ := word_at h first.toPaused.made line
  obtain ⟨b,j,y,pause,ev,blocks,r,s,z,row,hit,clock,v,site,took,kept⟩ := first.wait
  obtain ⟨o,sc,x,x',shape,_⟩ := ask.record h real took
  have stage : k = 1 ∧ y = ⟨w.fp,.read (.strong o sc) (.wait (.parity (n % 2 == 0))) x'⟩ := by
    rw [shape] at hit
    rcases k with _|_|k <;> rcases j with _|j <;> simp at hit
    all_goals subst y; first | exact ⟨rfl,rfl⟩ | cases blocks
  obtain ⟨rfl,rfl⟩ := stage
  obtain ⟨e,he⟩ := C.exec.own_event (t := t) (i := C.stop t) (k := 0) (j := 0)
    (x := .acc ⟨w.fp,.read (.strong .relaxed sc) (.test (.parity (n % 2 == 0))) x⟩)
    (by rw [ownAt,row,Option.bind_some,shape]; rfl)
  have done := pause.2.2 e (C.exec.upTo.order he ev (.inr ⟨rfl,by decide⟩))
  exact ⟨w,n,real,ask,b,pause,⟨e,done⟩,o,sc,x,x',C.restriction.own_iff.mpr he,ev⟩

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Stall.First.parity

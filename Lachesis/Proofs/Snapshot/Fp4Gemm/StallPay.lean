import Proofs.Snapshot.Fp4Gemm.StallWord

/-! # The payments a wait lacks are due earlier

By the timetable every payment of a lap before the one a wait asks for has an earlier time than the wait (`sooner`), and that
lap is one the tapes pay (`used`). So a thread stopped at an mbarrier lacks a thread stopped earlier (`word_behind`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {t t' : Thread ℓ} {p p' : Spot} {w : Word} {n k : Nat} {s : Seat} {r : Ref}

/-- Steps in order, by turn and step. -/
theorem steps_le {S a b : Nat} (le : a ≤ b) : a / S < b / S ∨ a / S = b / S ∧ b % S = a % S + (b - a) := by
  rcases (Nat.div_le_div_right (c := S) le).lt_or_eq with lt | eq
  · exact .inl lt
  · refine .inr ⟨eq,?_⟩
    have x := Nat.div_add_mod a S; have y := Nat.div_add_mod b S
    rw [← eq] at y; omega

theorem time_turn (t : Thread ℓ) (i sub k pc a : Nat) : time t ⟨1,i,sub,k,pc⟩ a =
    toLex (i+1,toLex (phase (kind t) (steps ℓ) sub k,toLex (pc,tick t pc a))) := rfl

theorem time_tail (t : Thread ℓ) (i sub k pc a : Nat) : time t ⟨2,i,sub,k,pc⟩ a = toLex (i+1,toLex (0,toLex (pc,tick t pc a))) := rfl

theorem phase5 (S k : Nat) : phase 5 S 1 k = 2*k+1 := rfl
theorem phase4 (S k : Nat) : phase 4 S 2 0 = 2*S+2 ∧ phase 4 S 1 k = 2*k+2 := ⟨rfl,rfl⟩
theorem phase0 {q : Nat} (low : q < 4) (S k : Nat) : phase q S 0 0 = 2*S+3 ∧ phase q S 1 k = 2*S+4+k := by
  have a : q ≠ 5 := by omega
  have b : q ≠ 4 := by omega
  simp [phase,a,b]

/-- **A payment of an earlier lap is due earlier than the wait.** -/
theorem sooner (h : Host ℓ) (real : w.Real ℓ) (hs : s ∈ due w) (asks : Asks ℓ w n t p) (pay : Pays ℓ w k s t' p' r) (less : k < n) (a : Nat) :
    time t' p' 0 < time t p a := by
  have S := steps_pos h
  cases w with
  | full z g =>
    obtain ⟨w4,_,_,q,rfl,rfl⟩ := asks
    obtain ⟨w5,_,_,rfl,_⟩ := pay
    have o := steps_le (S := steps ℓ) (show 5*k+g ≤ 5*q+g by omega)
    rw [inStep,inStep,time_turn,time_turn,w5,w4,time_lt,phase5,(phase4 _ _).2]; omega
  | empty u g =>
    obtain ⟨w5,cta,rest⟩ := asks
    obtain ⟨w4,_,_,rfl,_⟩ := pay
    rcases rest with ⟨_,rfl⟩ | ⟨j,hj,e,rfl⟩
    · have o := steps_le (S := steps ℓ) (show 5*k+g ≤ 5*n+g by omega)
      rw [inStep,inStep,time_turn,time_turn,w5,w4,time_lt,phase5,(phase4 _ _).2]; omega
    · rw [inStep,farewell,time_turn,time_tail,time_lt]
      have := (Nat.div_lt_iff_lt_mul S).mpr (show 5*k+g < turns ℓ (pair t) * steps ℓ by omega)
      omega
  | accFull u =>
    obtain ⟨low,_,i,rfl,rfl⟩ := asks
    obtain ⟨w4,_,_,rfl,_⟩ := pay
    rw [closing,opening,time_turn,time_turn,w4,time_lt,(phase4 _ 0).1,(phase0 low _ 0).1]; omega
  | accEmpty z =>
    obtain ⟨w4,_,_,⟨_,rfl⟩ | ⟨rfl,rfl⟩⟩ := asks <;> obtain ⟨_,_,_,rfl,_⟩ := pay
    · rw [opening,time_turn,time_turn,time_lt]; omega
    · rw [farewell,time_turn,time_tail,time_lt]
      obtain rfl : pair t = z := by assumption
      omega
  | paired u =>
    obtain ⟨_,cta,rfl,rfl⟩ := asks
    obtain ⟨_,pz,_,_,rfl,_⟩ := pay
    have : pair t = pair t' := by unfold pair at pz ⊢; omega
    rw [farewell,farewell,time_tail,time_tail,time_lt,this]; omega

/-- The laps before the one a tape's wait asks for are paid on the tapes. -/
theorem used {win : Bool} (h : Host ℓ) (real : w.Real ℓ) (asks : Asks ℓ w n t p) (made : Made t win p) (less : k < n) : InUse ℓ w k := by
  cases w with
  | full z g =>
    obtain ⟨w4,_,rfl,q,rfl,rfl⟩ := asks
    have := ((calls_step h (by omega) (by decide)).mp made).1
    change 5*k+g < turns ℓ (pair t) * steps ℓ; omega
  | empty u g =>
    obtain ⟨_,rfl,rest⟩ := asks
    change 5*k+g < turns ℓ (pair t) * steps ℓ
    have g5 := real.2
    omega
  | accFull u =>
    obtain ⟨_,rfl,i,rfl,rfl⟩ := asks
    have := ((calls_opening (by decide)).mp made).1
    change k < turns ℓ (pair t); omega
  | accEmpty z =>
    obtain ⟨_,_,rfl,_⟩ := asks
    change k < turns ℓ (pair t); omega
  | paired u => obtain ⟨_,_,rfl,_⟩ := asks; change k = 0; omega

variable {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool} {c : Slot}

/-- The word and the lap a wait's place asks for. -/
theorem word_at (h : Host ℓ) {win : Bool} (made : Made t win p) (line : p.pc ∈ asks) : ∃ (w : Word) (n : Nat), w.Real ℓ ∧ Asks ℓ w n t p := by
  have z := h.pair_lt t
  have S := steps_pos h
  have u : t.1.val < 2 * crowd ℓ := by have := t.1.isLt; have := h.ctas; omega
  have five (n : Nat) : n % 5 < 5 := Nat.mod_lt _ (by decide)
  have lap (n : Nat) : 5 * (n/5) + n%5 = n := Nat.div_add_mod ..
  have step {i k : Nat} (hi : i < turns ℓ (pair t)) (hk : k < steps ℓ) : i * steps ℓ + k < turns ℓ (pair t) * steps ℓ := by
    have := Nat.mul_le_mul_right (steps ℓ) (Nat.succ_le_of_lt hi); rw [Nat.succ_mul] at this; omega
  have drain {j : Nat} (hj : j < 5) (line : p.pc = 338 + 9*j) : ∃ (w : Word) (n : Nat), w.Real ℓ ∧ Asks ℓ w n t p := by
    have q : p = farewell t (338 + 9*j) ∧ kind t = 5 := by
      interval_cases j <;> (locate made line with q; first | exact q | exact ⟨q.1,q.2⟩)
    exact ⟨.empty t.1 ((turns ℓ (pair t) * steps ℓ+j) % 5),(turns ℓ (pair t) * steps ℓ+j)/5,⟨u,five _⟩,q.2,rfl,.inr ⟨j,hj,lap _,q.1⟩⟩
  simp only [asks,List.mem_cons,List.not_mem_nil,or_false] at line
  rcases line with line | line | line | line | line | line | line | line | line | line | line
  · locate made line with q
    obtain ⟨i,hi,k,hk,rfl,w5⟩ := q
    replace hk : k < steps ℓ := by simpa [w5] using hk
    exact ⟨.empty t.1 ((i*steps ℓ+k) % 5),(i*steps ℓ+k)/5,⟨u,five _⟩,w5,rfl,.inl ⟨by rw [lap]; exact step hi hk,(lap_step hk 238).symm⟩⟩
  · exact drain (j := 0) (by decide) line
  · exact drain (j := 1) (by decide) line
  · exact drain (j := 2) (by decide) line
  · exact drain (j := 3) (by decide) line
  · exact drain (j := 4) (by decide) line
  · locate made line with q
    obtain ⟨i,hi,rfl,w4,r0⟩ := q
    exact ⟨.accEmpty (pair t),i,z,w4,r0,rfl,.inl ⟨hi,rfl⟩⟩
  · locate made line with q
    obtain ⟨i,hi,k,hk,rfl,w4,r0⟩ := q
    replace hk : k < steps ℓ := by simpa [w4] using hk
    refine ⟨.full (pair t) ((i*steps ℓ+k) % 5),(i*steps ℓ+k)/5+1,⟨z,five _⟩,w4,r0,rfl,_,rfl,?_⟩
    exact (lap_step hk 464).symm
  · locate made line with q
    obtain ⟨e,w4,r0⟩ := q
    exact ⟨.accEmpty (pair t),turns ℓ (pair t),z,w4,r0,rfl,.inr ⟨rfl,e⟩⟩
  · locate made line with q
    obtain ⟨i,hi,rfl,no⟩ := q
    refine ⟨.accFull t.1,i+1,u,?_,rfl,i,rfl,rfl⟩
    have := (Host.kind_role t true).2
    simp only [role,List.mem_cons,List.not_mem_nil,or_false] at this
    omega
  · locate made line with q
    exact ⟨.paired t.1,1,u,by simpa using q.2,rfl,rfl,q.1⟩

namespace Halt
variable (H : Halt C v live wins) (T : Tale v live wins) (P : (ledger T).Projects C.H)
include H T P

/-- **A thread stopped at an mbarrier lacks a thread stopped at an earlier time.** -/
theorem word_behind (payers : Payers ℓ) (seeds : Seeds T) {a : Nat} (wait : C.At t (live t) a) (hc : (tape t (wins t))[live t]? = some c)
    (line : c.spot.pc ∈ asks) : ∃ t', ∃ b ∈ tapes wins t', ∃ k', C.Behind (tapes wins) t' b.spot k' ∧ time t' b.spot k' < time t c.spot a := by
  obtain ⟨c',r,hc',op,row,_,_,run⟩ := H.here T wait.waiting
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have made : Made t (wins t) c.spot := ⟨c,List.mem_of_getElem? hc,op,rfl⟩
  obtain ⟨w,n,real,asks⟩ := word_at H.host made line
  obtain ⟨⟨o,sc,d,b,call,parity⟩,home,_⟩ := asked (x := data ((v.run t).st (live t))) real asks
  rw [call] at run
  obtain ⟨x₀,x₁,shape,_⟩ := Shape.wait (H.host.mbar .own real.off.1 real.off.2) run
  have spare := H.spared T P real asks hc
  /- The poll is done, the wait is not. -/
  obtain ⟨b₀,j,pause,pos⟩ := id wait
  obtain ⟨y,occ,evb⟩ := C.current pause pos
  have stage : a = 1 ∧ y = .acc ⟨bytes t.1.val w.off 8,.read (.strong o sc) (.wait (.parity (b % 2 == 1))) x₁⟩ := by
    have blocks := pause.2.1
    rw [Exec.blocks,Exec.acc?,evb] at blocks
    rw [ownAt,row,Option.bind_some,shape] at occ
    rcases a with _|_|a <;> rcases j with _|j <;> simp at occ <;> subst occ <;> first | (cases blocks; done) | exact ⟨rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := stage
  obtain ⟨e₀,he₀,ev₀⟩ := C.prior pause pos (.inr ⟨rfl,Nat.zero_lt_one⟩) (l := 0) (show ownAt C.runs t (live t) 0 0 = some _ by rw [ownAt,row,Option.bind_some,shape]; rfl)
  obtain ⟨z,O,start,fz⟩ := seeds w real ⟨e₀,by rw [Exec.obj,Exec.acc?,ev₀]; rfl,by rw [Exec.fp,ev₀,home]; rfl⟩
  obtain ⟨k,less,f,hf,no⟩ := P.missing C.admitted O start (b := b₀) (n := n) (strength := .strong o sc) (v := x₁) (c := .parity (b % 2 == 1))
    (fun l => by rw [Exec.In,Exec.In,fz,Exec.fp,evb,home]; rfl) (by rw [Exec.acc?,evb]; rfl)
    (.inl ⟨_,rfl,by rw [parity],spare⟩) (C.denied b₀ pause)
  obtain ⟨t',p',x,pay,made'⟩ := payers wins H.picks w k f real (used H.host real asks made less) hf
  obtain ⟨c',mem,_,rfl⟩ := id made'
  refine ⟨t',c',mem,0,H.owes T hf pay made' ?_,sooner H.host real hf asks pay less 1⟩
  rintro ⟨e,he⟩
  exact no ⟨e,hf,real,hf,t',c'.spot,x,pay,he⟩

end Halt
end Lachesis.Fp4

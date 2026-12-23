import Proofs.Snapshot.Fp4Gemm.LedgerTurns
import Proofs.Snapshot.Fp4Gemm.HandleLoad

/-! # What the control lines ask for

`gives`: the call at a payment's line is an arrival, a commit or a load, and each word it tells is owed that payment there
(`Pays`). `leaves`: every other call writes no mbarrier, or initializes one (`Leaves`). `asked`: the call at a wait's place. -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool} {p : Spot} {x : Nat → Nat}

def payLines : List Nat := 244 :: ships ++ [611,628,757,878]

/-- Step `k` of turn `i` is step `i·steps + k` of all. -/
theorem lap_step {i k : Nat} (hk : k < steps ℓ) (q : Nat) :
    inStep ℓ (5 * ((i * steps ℓ + k) / 5) + (i * steps ℓ + k) % 5) q = ⟨1,i,1,k,q⟩ := by
  rw [Nat.div_add_mod,inStep,Nat.mul_comm,Nat.mul_add_div (by omega),Nat.mul_add_mod,Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt hk,Nat.add_zero]

/-- A call that pays. -/
inductive Gives (t : Thread ℓ) (p : Spot) : Instr Nat → Prop
  | arrive {w : Word} {n r x d : Nat} {s : Seat} {q : Strength (Rd × Wr)} {sp : Win} (real : w.Real ℓ) (due : s ∈ due w) (names : Names t sp r w.home)
      (pay : Pays ℓ w n s t p (.own 0 0)) (told : (batchOf w).weight s = 1 ∧ (batchOf w).bytes s = x ∧ x < 2^32) :
      Gives t p (.arrive q sp d (.imm (place r w.off)) (.imm 1) (.imm x))
  | commit {o : Nat} (all : ∀ q < 2, ∃ w : Word, ∃ n s, w.Real ℓ ∧ s ∈ due w ∧ w.home = 2 * pair t + q ∧ w.off = o ∧ Pays ℓ w n s t p (.unit q 0) ∧
        (batchOf w).weight s = 1 ∧ (batchOf w).bytes s = 0) :
      Gives t p (.commit (.imm (place (rank t) o)) (some (.imm 3)))
  | load {i n dst a total : Nat} {m : Tmap} {tile : List Nat} {f : Nat → Option Nat} (hi : i < 5) (real : pair t < crowd ℓ) (pay : Pays ℓ (.full (pair t) i) n (rank t,p.pc) t p (.unit 0 2))
      (brings : (p.pc,total) ∈ boxes) (into : 1024 ≤ dst ∧ dst + total ≤ 228352) (placed : ((ℓ.prog program).env t).tmap a = some m)
      (box : Lays m (tile.map (toInt 32)) (place (rank t) dst) total f) :
      Gives t p (load (rank t) i dst a tile)

theorem brings_due {z g r q total : Nat} (hr : r < 2) (b : (q,total) ∈ boxes) : (r,q) ∈ due (.full z g) ∧
    (batchOf (.full z g)).weight (r,q) = 0 ∧ (batchOf (.full z g)).bytes (r,q) = -(total : Int) := by
  have : r = 0 ∨ r = 1 := by omega
  simp only [boxes,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at b
  rcases this with rfl | rfl <;> rcases b with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    exact ⟨(by decide : _ ∈ due (.full 0 0)),rfl,by simp [batchOf,boxes,List.lookup]⟩

/-- **What each line of a payment pays.** -/
theorem gives (h : Host ℓ) (made : Made t win p) (pay : p.pc ∈ payLines) : Gives t p (callAt t p x) := by
  have z := h.pair_lt t
  have r := rank_lt t
  have five (n : Nat) : n % 5 < 5 := Nat.mod_lt _ (by decide)
  have pos := steps_pos h
  have two (q : Nat) (hq : q < 2) : 2 * pair t + q < 2 * crowd ℓ ∧ (2 * pair t + q) % 2 = q ∧ (2 * pair t + q) / 2 = pair t := by omega
  have line : p.pc = 244 ∨ (p.pc = 257 ∨ p.pc = 266 ∨ p.pc = 279 ∨ p.pc = 291 ∨ p.pc = 301) ∨ p.pc = 611 ∨ p.pc = 628 ∨
      p.pc = 757 ∨ p.pc = 878 := by simpa [payLines,ships,or_assoc] using pay
  rcases line with line | line | line | line | line | line
  · locate made line with w
    obtain ⟨i,hi,k,hk,rfl,w5,win,r0⟩ := w
    replace hk : k < steps ℓ := by simpa [w5] using hk
    refine Gives.arrive (w := .full (pair t) ((i * steps ℓ + k) % 5)) (n := (i * steps ℓ + k) / 5) (s := (0,244)) ⟨z,five _⟩ (by simp [due]) ?_ ?_ ?_
    · rw [Word.home,home_even r0]; exact .own
    · exact ⟨w5,rfl,r0,(lap_step hk 244).symm,rfl⟩
    · exact ⟨rfl,rfl,by decide⟩
  · have look := h.maps'
    have load' {i k q dst a total : Nat} {m : Tmap} {tile : List Nat} {f : Nat → Option Nat} (hk : k < steps ℓ) (w5 : kind t = 5) (brings : (q,total) ∈ boxes)
        (placed : ℓ.maps.lookup a = some m) (into : 1024 ≤ dst ∧ dst + total ≤ 228352) (box : Lays m (tile.map (toInt 32)) (place (rank t) dst) total f) :
        Gives t ⟨1,i,1,k,q⟩ (load (rank t) ((i * steps ℓ + k) % 5) dst a tile) :=
      .load (n := (i * steps ℓ + k) / 5) (five _) z ⟨w5,rfl,rfl,(lap_step hk q).symm,(ite_eq_right (by rintro rfl; simp [boxes] at brings)).symm⟩ brings into placed box
    rcases line with line | line | line | line | line <;> (
      locate made line with w
      obtain ⟨i,hi,k,hk,rfl,w5,win⟩ := w
      replace hk : k < steps ℓ := by simpa [w5] using hk
      have s5 := five (i * steps ℓ + k))
    · exact load' (total := 16384) (dst := bufA _) hk w5 (by decide) look.1 (by unfold bufA; omega) (numbers_lays (by unfold bufA place; omega))
    · exact load' (total := 16384) (dst := bufB _) hk w5 (by decide) look.2.1 (by unfold bufB; omega) (numbers_lays (by unfold bufB place; omega))
    · exact load' (total := 2048) (dst := bufSA _) hk w5 (by decide) look.2.2.1 (by unfold bufSA; omega) (factors_lays (by unfold bufSA place; omega))
    · exact load' (total := 2048) (dst := bufSB _) hk w5 (by decide) look.2.2.2.1 (by unfold bufSB; omega) (factors_lays (by unfold bufSB place; omega))
    · exact load' (total := 2048) (dst := bufSB _ + 2048) hk w5 (by decide) look.2.2.2.1 (by unfold bufSB; omega) (factors_lays (by unfold bufSB place; omega))
  · locate made line with w
    obtain ⟨i,hi,k,hk,rfl,⟨w4,r0⟩,win⟩ := w
    replace hk : k < steps ℓ := by simpa [w4] using hk
    exact Gives.commit (o := empty' ((i * steps ℓ + k) % 5)) fun q hq => ⟨.empty (2 * pair t + q) ((i * steps ℓ + k) % 5),(i * steps ℓ + k) / 5,(0,611),⟨(two q hq).1,five _⟩,
      by simp [due],rfl,rfl,⟨w4,r0,(two q hq).2.2.symm,(lap_step hk 611).symm,by rw [(two q hq).2.1]⟩,rfl,rfl⟩
  · locate made line with w
    obtain ⟨i,hi,rfl,⟨w4,r0⟩,win⟩ := w
    exact Gives.commit (o := Fp4.accFull) fun q hq => ⟨.accFull (2 * pair t + q),i,(0,628),(two q hq).1,
      by simp [due],rfl,rfl,⟨w4,r0,(two q hq).2.2.symm,rfl,by rw [(two q hq).2.1]⟩,rfl,rfl⟩
  · locate made line with w
    obtain ⟨i,hi,hk,rfl,w4,w5⟩ := w
    refine Gives.arrive (w := .accEmpty (pair t)) (n := i) (s := (rank t,t.2.val)) z ?_ (.pair 0 (by decide)) ⟨rfl,rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,by decide⟩
    simp only [due,Finset.mem_product,Finset.mem_range]
    have := t.2.isLt; have := h.threads
    refine ⟨r,?_⟩
    unfold kind at w4 w5; split_ifs at w4 w5 <;> omega
  · locate made line with w
    obtain ⟨rfl,w0⟩ := w
    have : (2 * pair t + (1 - rank t)) < 2 * crowd ℓ ∧ pair t = (2 * pair t + (1 - rank t)) / 2 ∧ rank t = 1 - (2 * pair t + (1 - rank t)) % 2 := by omega
    refine Gives.arrive (w := .paired (2 * pair t + (1 - rank t))) (n := 0) (s := (0,t.2.val)) this.1 ?_ (.pair _ (by omega)) ⟨rfl,this.2.1,this.2.2,rfl,rfl,rfl⟩ ⟨rfl,rfl,by decide⟩
    simp only [due,Finset.mem_product,Finset.mem_singleton,Finset.mem_range,true_and]
    unfold kind at w0; split_ifs at w0 <;> omega

/-- Calls that write no shared memory and take no step at an object there. -/
def idle (i : Instr Nat) : Bool := mute i && !(i matches .waitLoop ..)

/-- A call that pays nothing. -/
inductive Leaves (t : Thread ℓ) (p : Spot) : Instr Nat → Prop
  | idle {i : Instr Nat} (quiet : idle i) : Leaves t p i
  | keep {s j : Nat} {xs : List Nat} {x : Nat → Nat} (hs : s < 4) (hj : j < 4) (four : xs.length = 4) : Leaves t p (keep (rank t) t.2.val s j xs x)
  | alloc : Leaves t p (.alloc (.imm (place (rank t) hand)) (.imm 512))
  | wait {o : Rd} {sc : Scope} {d a b : Nat} (late : 156 < p.pc) (fits : a + 8 ≤ 104 ∧ a % 8 = 0) : Leaves t p (wait o sc d (place (rank t) a) b)
  | init {o n : Nat} (seed : (p.pc,o,n) ∈ seeds0 ++ seeds5) : Leaves t p (.mbInit (.imm (place (rank t) o)) (.imm n))

/-- **Every other call of the table pays nothing.** -/
theorem leaves (no : p.pc ∉ payLines) : Leaves t p (callAt t p x) := by
  unfold callAt
  by_lines first
    | exact .idle rfl
    | exact .keep (Nat.mod_lt _ (by decide)) (by decide) rfl
    | exact .alloc
    | exact .wait (by omega) (by first | decide | (unfold full'; omega) | (unfold empty'; omega))
    | (rename_i e; first | exact .init (by rw [e]; decide) | exact (no (by rw [e]; decide)).elim)

/-- **What a wait asks**: its word is of the thread's CTA, and the parity it awaits is that of the laps it asks for. -/
theorem asked {w : Word} {n : Nat} (real : w.Real ℓ) (a : Asks ℓ w n t p) :
    (∃ o sc d b, callAt t p x = wait o sc d (place (rank t) w.off) b ∧ (b % 2 == 1) = (n % 2 == 0)) ∧ w.home = t.1.val ∧ p.pc ∈ control ∧ 156 < p.pc := by
  have own := own_eq t
  have bit {a b : Nat} (e : a % 2 = 1 ↔ b % 2 = 0) : (a % 2 == 1) = (b % 2 == 0) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]; exact e
  have step (N : Nat) : N / steps ℓ * steps ℓ + N % steps ℓ = N := by rw [Nat.mul_comm]; exact Nat.div_add_mod ..
  cases w with
  | full z g =>
    obtain ⟨w4,r0,rfl,q,rfl,rfl⟩ := a
    have g5 : g < 5 := real.2
    refine ⟨?_,by rw [Word.home]; omega,?_⟩
    · refine ⟨.acquire,.cta,429,(5*q+g) / 5 % 2,?_,bit (by omega)⟩
      change wait _ _ _ (place (rank t) (full' (((5*q+g) / steps ℓ * steps ℓ + (5*q+g) % steps ℓ) % 5))) (((5*q+g) / steps ℓ * steps ℓ + (5*q+g) % steps ℓ) / 5 % 2) = _
      rw [step,show (5*q+g) % 5 = g by omega]; rfl
    · exact ⟨(by decide : 464 ∈ control),(by decide : 156 < 464)⟩
  | empty u g =>
    obtain ⟨w5,rfl,rest⟩ := a
    have g5 : g < 5 := real.2
    rcases rest with ⟨_,rfl⟩ | ⟨j,hj,e,rfl⟩
    · refine ⟨⟨.acquire,.cluster,221,((5*n+g) / 5 + 1) % 2,?_,bit (by omega)⟩,rfl,(by decide : 238 ∈ control),
        (by decide : 156 < 238)⟩
      change wait _ _ _ (place (rank t) (empty' (((5*n+g) / steps ℓ * steps ℓ + (5*n+g) % steps ℓ) % 5))) ((((5*n+g) / steps ℓ * steps ℓ + (5*n+g) % steps ℓ) / 5 + 1) % 2) = _
      rw [step,show (5*n+g) % 5 = g by omega]; rfl
    · refine ⟨⟨.acquire,.cta,306 + 9*j,((turns ℓ (pair t) * steps ℓ + 0 + j) / 5 + 1) % 2,?_,bit (by omega)⟩,rfl,?_⟩
      · have : (turns ℓ (pair t) * steps ℓ + 0 + j) % 5 = g := by omega
        rw [Word.off,← this]
        interval_cases j <;> rfl
      · exact ⟨(by decide : ∀ j < 5, 338 + 9*j ∈ control) j hj,show 156 < 338 + 9*j by omega⟩
  | accFull u =>
    obtain ⟨_,rfl,i,rfl,rfl⟩ := a
    exact ⟨⟨.acquire,.cta,675,i % 2,rfl,bit (by omega)⟩,rfl,(by decide : 724 ∈ control),(by decide : 156 < 724)⟩
  | accEmpty z =>
    obtain ⟨w4,r0,rfl,⟨_,rfl⟩ | ⟨rfl,rfl⟩⟩ := a
    · exact ⟨⟨.relaxed,.cluster,422,(n+1) % 2,rfl,bit (by omega)⟩,by rw [Word.home]; omega,(by decide : 455 ∈ control),(by decide : 156 < 455)⟩
    · exact ⟨⟨.acquire,.cta,589,(turns ℓ (pair t)+1) % 2,rfl,bit (by omega)⟩,by rw [Word.home]; omega,(by decide : 637 ∈ control),(by decide : 156 < 637)⟩
  | paired u =>
    obtain ⟨w0,rfl,rfl,rfl⟩ := a
    exact ⟨⟨.acquire,.cluster,848,0,rfl,rfl⟩,rfl,(by decide : 879 ∈ control),(by decide : 156 < 879)⟩

end Lachesis.Fp4

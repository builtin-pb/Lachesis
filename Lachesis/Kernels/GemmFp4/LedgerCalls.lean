import Kernels.GemmFp4.Positions

/-! # What the control lines ask for

`gives`: the call at a payment's line is an arrival, a commit or a load, and each word it tells is owed that payment there
(`Pays`). `leaves`: every other call writes no mbarrier, or initializes one (`Leaves`). -/
namespace Lachesis.GemmFp4
open Front Static Warp
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {t : Thread ℓ} {win : Bool} {p : Spot} {x : Nat → Nat}

def payLines : List Nat := 232 :: ships ++ [602,616,631,761,884]

/-- A call that pays. -/
inductive Gives (t : Thread ℓ) (p : Spot) : Instr Nat → Prop
  | arrive {w : Word} {n r x d : Nat} {s : Seat} {wr : Wr} {sc : Scope} {sp : Win} (real : w.Real ℓ) (due : s ∈ due w) (names : Names t sp r w.home)
      (pay : Pays ℓ w n s t p (.own 0 0)) (told : w.mode.upd (w.position s) = .mb 1 x ∧ x < 2^32) :
      Gives t p (.arrive (.strong (.relaxed,wr) sc) sp d (.imm (place r w.off)) (.imm 1) (.imm x))
  | commit {o : Nat} (all : ∀ q < 2, ∃ w : Word, ∃ n s, w.Real ℓ ∧ s ∈ due w ∧ w.home = 2 * pair t + q ∧ w.off = o ∧ Pays ℓ w n s t p (.unit q 0) ∧
        w.mode.upd (w.position s) = .mb 1 0) :
      Gives t p (.commit (.imm (place (rank t) o)) (some (.imm 3)))
  | load {i n dst a total : Nat} {m : Tmap} {tile : List Nat} {f : Nat → Option Nat} {cast : Bool} (hi : i < 5) (real : t.1.val < 2 * crowd ℓ) (pay : Pays ℓ (.full t.1.val i) n (rank t,p.pc) t p (.unit 0 2))
      (brings : (p.pc,total) ∈ boxes) (into : 1024 ≤ dst ∧ dst + total ≤ 228352) (placed : ((ℓ.prog text.program).env t).tmap a = some m)
      (box : Lays m (tile.map (toInt 32)) (place (rank t) dst) total f) :
      Gives t p (load cast (rank t) i dst a tile)

theorem brings_due {u g q total : Nat} (b : (q,total) ∈ boxes) : (u%2,q) ∈ due (.full u g) ∧
    (Word.full u g).mode.upd ((Word.full u g).position (u%2,q)) = .mb 0 (-(total : Int)) := by
  have all : ∀ r < 2, ∀ x ∈ boxes, (r,x.1) ∈ due (.full r 0) ∧ (Word.full r 0).mode.upd ((Word.full r 0).position (r,x.1)) = .mb 0 (-(x.2 : Int)) := by decide
  have two := Nat.mod_lt u (show 0 < 2 by decide)
  obtain ⟨d,e⟩ := all _ two _ b
  refine ⟨by rw [due_rank]; exact d,?_⟩
  simpa [Word.mode,Word.size,Word.position] using e

/-- **What each line of a payment pays.** -/
theorem gives (h : Contract ℓ text.program) (made : Made t win p) (pay : p.pc ∈ payLines) : Gives t p (callAt t p x) := by
  have z := h.pair_lt t
  have r := rank_lt t
  have five (n : Nat) : n % 5 < 5 := Nat.mod_lt _ (by decide)
  have pos := steps_pos h
  have two (q : Nat) (hq : q < 2) : 2 * pair t + q < 2 * crowd ℓ ∧ (2 * pair t + q) % 2 = q ∧ (2 * pair t + q) / 2 = pair t := by omega
  have line : p.pc = 232 ∨ (p.pc = 244 ∨ p.pc = 253 ∨ p.pc = 266 ∨ p.pc = 278 ∨ p.pc = 288) ∨ p.pc = 602 ∨ p.pc = 616 ∨ p.pc = 631 ∨
      p.pc = 761 ∨ p.pc = 884 := by simpa [payLines,ships,or_assoc] using pay
  have u : t.1.val < 2 * crowd ℓ := by have := t.1.isLt; have := h.ctas; omega
  have own := own_eq t
  rcases line with line | line | line | line | line | line | line
  · locate made line with w
    obtain ⟨i,hi,k,hk,rfl,w5,win⟩ := w
    replace hk : k < steps ℓ := by simpa [w5] using hk
    refine Gives.arrive (w := .full t.1.val ((i * steps ℓ + k) % 5)) (n := (i * steps ℓ + k) / 5) (s := (rank t,232)) ⟨u,five _⟩ (by simp [due,rank]) .own
      ⟨w5,rfl,rfl,(lap_step hk 232).symm,rfl⟩ ⟨?_,by decide⟩
    simp [Word.mode,Word.position,Ring.Mode.upd,boxes]
  · have look := h.maps'
    have load' {i k q dst a total : Nat} {m : Tmap} {tile : List Nat} {f : Nat → Option Nat} {cast : Bool} (hk : k < steps ℓ) (w5 : kind t = 5) (brings : (q,total) ∈ boxes)
        (placed : ℓ.maps.lookup a = some m) (into : 1024 ≤ dst ∧ dst + total ≤ 228352) (box : Lays m (tile.map (toInt 32)) (place (rank t) dst) total f) :
        Gives t ⟨1,i,1,k,q⟩ (load cast (rank t) ((i * steps ℓ + k) % 5) dst a tile) :=
      have no : q ≠ 232 ∧ q ≠ 616 := (by decide : ∀ x ∈ boxes, x.1 ≠ 232 ∧ x.1 ≠ 616) _ brings
      .load (n := (i * steps ℓ + k) / 5) (five _) u ⟨by rw [ite_eq_right no.2]; exact w5,rfl,rfl,(lap_step hk q).symm,(ite_eq_right (by simpa using no)).symm⟩ brings into placed box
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
    exact Gives.commit (o := empty' ((i * steps ℓ + k) % 5)) fun q hq => ⟨.empty (2 * pair t + q) ((i * steps ℓ + k) % 5),(i * steps ℓ + k) / 5,(0,602),⟨(two q hq).1,five _⟩,
      by simp [due],rfl,rfl,⟨w4,r0,(two q hq).2.2.symm,(lap_step hk 602).symm,by rw [(two q hq).2.1]⟩,rfl⟩
  · locate made line with w
    obtain ⟨i,hi,k,hk,rfl,⟨w4,r1⟩,win⟩ := w
    replace hk : k < steps ℓ := by simpa [w4] using hk
    have even : 2 * pair t % 2 = 0 ∧ 2 * pair t / 2 = pair t := by omega
    refine Gives.arrive (w := .full (2 * pair t) ((i * steps ℓ + k) % 5)) (n := (i * steps ℓ + k) / 5) (s := (1,616)) (r := 1 - rank t)
      ⟨by omega,five _⟩ (by simp [due]) ?_ ⟨w4,even.2.symm,by omega,(lap_step hk 616).symm,rfl⟩ ⟨?_,by decide⟩
    · rw [show 1 - rank t = 0 by omega]; exact .pair 0 (by decide)
    · simp [Word.mode,Word.position,Ring.Mode.upd,Word.size]
  · locate made line with w
    obtain ⟨i,hi,rfl,⟨w4,r0⟩,win⟩ := w
    exact Gives.commit (o := GemmFp4.accFull) fun q hq => ⟨.accFull (2 * pair t + q),i,(0,631),(two q hq).1,
      by simp [due],rfl,rfl,⟨w4,r0,(two q hq).2.2.symm,rfl,by rw [(two q hq).2.1]⟩,rfl⟩
  · locate made line with w
    obtain ⟨i,hi,hk,rfl,w4,w5⟩ := w
    refine Gives.arrive (w := .accEmpty (pair t)) (n := i) (s := (rank t,t.2.val)) z ?_ (.pair 0 (by decide)) ⟨rfl,rfl,rfl,rfl,rfl⟩ ⟨?_,by decide⟩
    all_goals have := t.2.isLt; have := h.threads
    swap
    · apply Ring.Mode.upd_ring (c := 256)
      change 128 * rank t + t.2.val < 256
      unfold kind at w4 w5; split_ifs at w4 w5 <;> omega
    simp only [due,Finset.mem_product,Finset.mem_range]
    have := t.2.isLt; have := h.threads
    refine ⟨r,?_⟩
    unfold kind at w4 w5; split_ifs at w4 w5 <;> omega
  · locate made line with w
    obtain ⟨rfl,w0⟩ := w
    have : (2 * pair t + (1 - rank t)) < 2 * crowd ℓ ∧ pair t = (2 * pair t + (1 - rank t)) / 2 ∧ rank t = 1 - (2 * pair t + (1 - rank t)) % 2 := by omega
    refine Gives.arrive (w := .paired (2 * pair t + (1 - rank t))) (n := 0) (s := (0,t.2.val)) this.1 ?_ (.pair _ (by omega)) ⟨rfl,this.2.1,this.2.2,rfl,rfl,rfl⟩ ⟨?_,by decide⟩
    swap
    · apply Ring.Mode.upd_ring (c := 32)
      change t.2.val < 32
      unfold kind at w0; split_ifs at w0 <;> omega
    simp only [due,Finset.mem_product,Finset.mem_singleton,Finset.mem_range,true_and]
    unfold kind at w0; split_ifs at w0 <;> omega

/-- Calls that write no shared memory and take no step at an object there. -/
def idle (i : Instr Nat) : Bool := mute i && !(i matches .waitLoop ..)

/-- A call that pays nothing. -/
inductive Leaves (t : Thread ℓ) (p : Spot) : Instr Nat → Prop
  | idle {i : Instr Nat} (quiet : idle i) : Leaves t p i
  | keep {s j : Nat} {xs : List Nat} {x : Nat → Nat} (hs : s < 4) (hj : j < 4) (four : xs.length = 4) : Leaves t p (keep (rank t) t.2.val s j xs x)
  | alloc : Leaves t p (.alloc (.imm (place (rank t) hand)) (.imm 512))
  | wait {o : Rd} {sc : Scope} {d a b : Nat} (late : 146 < p.pc) (fits : a + 8 ≤ 104 ∧ a % 8 = 0) : Leaves t p (wait o sc d (place (rank t) a) b)
  | init {o n : Nat} (seed : (p.pc,o) ∈ seeds0 ++ seeds5) (small : n < 2^32) : Leaves t p (.mbInit (.imm (place (rank t) o)) (.imm n))

/-- **Every other call of the table pays nothing.** -/
theorem leaves (no : p.pc ∉ payLines) : Leaves t p (callAt t p x) := by
  unfold callAt
  by_lines first
    | exact .idle rfl
    | exact .keep (Nat.mod_lt _ (by decide)) (by decide) rfl
    | exact .alloc
    | exact .wait (by omega) (by first | decide | (unfold full'; omega) | (unfold empty'; omega))
    | (rename_i e; first | exact .init (by rw [e]; decide) (by first | decide | omega) | exact (no (by rw [e]; decide)).elim)

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.gives

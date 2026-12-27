import Kernels.GatedDelta.BlockWalk

/-! # A body cut into pieces, each checked for the residues that it uses

A cut names the line, the control registers with their numbers, and the
other registers that later pieces read. -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n m pc pc' D D' : Nat} {F : Nat → Nat} {q : Tree}
  {fin fin' free : Regs} {as : List Code}

/-- The control at a cut: numbers `fin`, and the registers `D` written. -/
def Ctl.cut (pc : Nat) (fin : Regs) (D : Nat) : Ctl :=
  { pc := pc, B := pack fin, C := bits1 (keys fin) 0, D := bits1 (keys fin) D }

/-- From one cut the actions lead to the next, and leave the registers of the mask `keep` as they are. -/
noncomputable def piece (w l pc pc' : Nat) (fin fin' : Regs) (D D' keep : Nat) (as : List Code) : Bool :=
  match (Ctl.cut pc fin D).acts w l as with
  | some σ => Nat.beq σ.pc pc' && fin'.all (fun x => bit σ.C x.1 && Nat.beq (slot σ.B x.1) x.2) &&
      fin.all (fun x => Nat.blt x.2 (2 ^ 64)) && Nat.beq (Nat.land D' σ.D) D' &&
      Nat.beq (Nat.land keep D) keep && Nat.beq (Nat.land keep (bits1 (moved as) 0)) 0
  | none => false

/-- What the check asks of a phase is its parity, and of a phase at an arrival nothing. -/
def Op.plain : Op → Op
  | .wait x phase r => .wait x (phase % 2) r
  | .arrive x _ seat r => .arrive x 0 seat r
  | o => o

def Code.plain : Code → Code
  | .op pc o => .op pc o.plain
  | a => a

theorem Ctl.op_plain {σ : Ctl} {w l : Nat} {o : Op} {i : Flow.Line} : σ.op w l o.plain i = σ.op w l o i := by
  cases o with
  | wait x phase r =>
    obtain ⟨g, i⟩ := i
    cases g with
    | some => rfl
    | none =>
      cases i with
      | waitLoop rd sc a b ph p l c f h =>
        cases rd <;> cases sc <;> cases ph <;> cases l <;> cases f <;> cases h <;> first
          | rfl
          | simp only [Op.plain, Ctl.op, Nat.mod_mod]
      | _ => rfl
  | arrive x phase seat r =>
    obtain ⟨g, i⟩ := i
    cases g with
    | some => rfl
    | none =>
      cases i with
      | arrive st sp r a c s =>
        cases st with
        | strong o sc => obtain ⟨o1, o2⟩ := o; cases o1 <;> cases o2 <;> cases sc <;> rfl
        | _ => rfl
      | _ => rfl
  | _ => rfl

theorem Ctl.acts_plain {w l : Nat} : ∀ {as : List Code} {σ : Ctl}, σ.acts w l (as.map Code.plain) = σ.acts w l as
  | [], _ => rfl
  | a :: as, σ => by
    have e : σ.act w l a.plain = σ.act w l a := by
      cases a with
      | run => rfl
      | op => simp only [Code.plain, Ctl.act, Ctl.op_plain]
    simp only [List.map_cons, Ctl.acts, e]
    cases σ.act w l a with
    | none => rfl
    | some σ => exact acts_plain

theorem moved_plain : ∀ as : List Code, moved (as.map Code.plain) = moved as
  | [] => rfl
  | a :: as => by
    have : a.plain.moved = a.moved := by cases a <;> rfl
    simp only [moved, List.map_cons, List.flatMap_cons, this]
    exact congrArg _ (moved_plain as)

theorem piece_plain {w l keep : Nat} :
    piece w l pc pc' fin fin' D D' keep (as.map Code.plain) = piece w l pc pc' fin fin' D D' keep as := by
  simp only [piece, Ctl.acts_plain, moved_plain]

theorem find_lookup {b : Regs} {r : Nat} (hr : r ∈ keys b) : ∃ v, b.lookup r = some v := by
  obtain ⟨v, hv⟩ := lookup_rev (l := b.reverse) (r := r) (by simpa [keys] using hr)
  exact ⟨v, by simpa using hv⟩

theorem lookup_mem {b : Regs} {r v : Nat} (hr : b.lookup r = some v) : (r, v) ∈ b := by
  obtain ⟨a, c, e, -⟩ := List.lookup_eq_some_iff.1 hr
  rw [e]; simp

/-- The numbers `l` are in the file. -/
def Holds (F : Nat → Nat) (l : Regs) : Prop := ∀ x ∈ l, F x.1 = x.2

/-- **A checked piece.** -/
theorem Walk.piece (h : Setup k d) {K : (Nat → Nat) → Tree} {keep : Nat}
    (hc : piece (wp t) (ln t) pc pc' fin fin' D D' keep as = true) (hF : Holds F fin)
    (cont : ∀ F', Holds F' fin' → (∀ r, keep.testBit r = true → F' r = F r) →
      Walk (env k d t) n pc' (m + meets as) (bank (bits1 (keys fin') D') F') (K F')) :
    Walk (env k d t) (n + cost as) pc m (bank (bits1 (keys fin) D) F) (Tree.acts (env k d t) t as F K) := by
  unfold GatedDelta.piece at hc
  split at hc
  · rename_i σ' hσ
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, bit_eq] at hc
    obtain ⟨⟨⟨⟨⟨rfl, h1⟩, small⟩, h2⟩, h3⟩, h4⟩ := hc
    have h3 : keep &&& D = keep := h3
    have h4 : keep &&& bits1 (moved as) 0 = 0 := h4
    have small : (fin.all fun x => Nat.blt x.2 (2 ^ 64)) = true := List.all_eq_true.2 small
    refine Ctl.acts_ok h (σ := Ctl.cut pc fin D) hσ (fun r hr => ?_) fun F' ag' off => ?_
    · have hr : r ∈ keys fin := by simpa [Ctl.cut, bits1_bit] using hr
      obtain ⟨v, hv⟩ := find_lookup hr
      exact ⟨bits1_bit.2 (.inr hr), (hF _ (lookup_mem hv)).trans (slot_pack small hv).symm⟩
    · refine Walk.forget (cont F' (fun x hx => ?_) fun r hr => ?_) fun r v hv => ?_
      · obtain ⟨h4, h5⟩ := h1 x hx
        exact (ag' _ h4).2.trans h5
      · have hd : D.testBit r = true := by rw [← h3, Nat.testBit_and, Bool.and_eq_true] at hr; exact hr.2
        refine (off r (bits1_bit.2 (.inl hd)) fun hm => ?_).2
        have : (keep &&& bits1 (moved as) 0).testBit r = true := by
          rw [Nat.testBit_and, hr, bits1_bit.2 (.inr hm)]; rfl
        rw [h4] at this
        simp at this
      · rw [bank_lookup] at hv ⊢
        split at hv
        · next hr =>
          rw [ite_eq_left (?_ : σ'.D.testBit r = true)]
          · exact hv
          rcases bits1_bit.1 hr with hr | hr
          · rw [← h2] at hr
            have hr : (D' &&& σ'.D).testBit r = true := hr
            rw [Nat.testBit_and, Bool.and_eq_true] at hr
            exact hr.2
          · obtain ⟨v, hv⟩ := find_lookup hr
            exact (ag' r (h1 _ (lookup_mem hv)).1).1
        · cases hv
  · cases hc

/-- Into a file, from a walk's registers. -/
theorem Walk.toFile {b : Regs} (cont : Walk (env k d t) n pc m (bank (bits1 (keys b) 0) (fileOf b)) q) :
    Walk (env k d t) n pc m b q := by
  refine Walk.file cont fun r hr => ?_
  have hr : r ∈ keys b := by simpa [bits1_bit] using hr
  obtain ⟨v, hv⟩ := find_lookup hr
  rw [fileOf, hv]; rfl

/-- Out of a file, to a walk's registers. -/
theorem Walk.ofFile {b : Regs} (hD : ∀ r ∈ keys b, D.testBit r = true) (hF : ∀ r v, b.lookup r = some v → F r = v)
    (cont : Walk (env k d t) n pc m b q) : Walk (env k d t) n pc m (bank D F) q :=
  Walk.forget cont fun r v hv => by
    rw [bank_reg (hD r (List.mem_map.2 ⟨_, lookup_mem hv, rfl⟩)), hF r v hv]

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.piece
#print axioms Lachesis.GatedDelta.Walk.toFile

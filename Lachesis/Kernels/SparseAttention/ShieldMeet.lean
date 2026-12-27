import Kernels.SparseAttention.ShieldKeep

/-! # No return to the gather shuffle or the matrix election

This part does not assume anything about the result of either meeting.
All paths *to* them are free of meetings after the common prologue. -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {s z : State} {r : Rec}
    {rs : List Rec} {m : Nat}

private def early (p : Nat) : Bool :=
  Nat.blt p 130 || Nat.beq p 2152 || (Nat.ble 2423 p && Nat.ble p 2430)

private def earlyTest : Test := fun p q l _ _ =>
  Nat.ble 126 q && (!early q || (early p && !Nat.beq p 2152 && l.2.mask.isNone &&
    !(Instr.dsts l.2).any (Nat.beq 6) && (Nat.blt q 2428 || Nat.beq p 2427 ||
      (Nat.ble 2428 p && !(Instr.dsts l.2).any (Nat.beq 2696)))))

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem early0 : thousand earlyTest 0 = true := by decide +kernel
private theorem early1 : thousand earlyTest 1000 = true := by decide +kernel
private theorem early2 : thousand earlyTest 2000 = true := by decide +kernel
private theorem early3 : thousand earlyTest 3000 = true := by decide +kernel

theorem later (h : Setup k d) (hn : Next (env k d t) s r z) (lo : 126 ≤ s.pc) :
    126 ≤ z.pc := by
  by_cases hend : z.pc = 3212
  · omega
  obtain ⟨hp,_,hg⟩ := next_goes h hn
  obtain ⟨_,_,hr⟩ := along hg hend
  have he := hr.ok earlyTest (tested early0 early1 early2 early3 lo hp)
  rw [earlyTest, Bool.and_eq_true, Nat.ble_eq] at he
  exact he.1

private theorem no_meeting (h : Setup k d) (hn : Next (env k d t) s r z)
    (hm : (line s.pc).2.mask.isNone = true) : z.meets = s.meets := by
  have v {a b : State} {r : Rec} (hv : Valid (env k d t) a r b)
      (ha : a.pc = s.pc) : b.meets = a.meets := by
    obtain ⟨g,i,hc,hf⟩ := Warp.stepFacts hv
    have hl := (line_at h hc).2
    rw [← ha,hl] at hm
    simp only [Option.isNone_iff_eq_none] at hm
    rw [hf.meets]
    simp [hm]
  rcases hn with hn | hn
  · exact v hn rfl
  cases hn with
  | error => rfl
  | unset _ _ _ hv => have he := v hv rfl; exact he

private def Early (t : Thread k) (m : Nat) (s : State) : Prop :=
  126 ≤ s.pc ∧ (early s.pc = true → Bound t s ∧ s.meets = m ∧ s.regs 6 = some (wp t) ∧
    (2428 ≤ s.pc → s.regs 2696 = some full))

private theorem Early.next (h : Setup k d) (hs : Early t m s)
    (hn : Next (env k d t) s r z) : Early t m z := by
  by_cases hend : z.pc = 3212
  · exact ⟨by omega, by rw [hend]; intro h; cases h⟩
  obtain ⟨hp,hf,hg⟩ := next_goes h hn
  obtain ⟨g,tk,hr⟩ := along hg hend
  have he := hr.ok earlyTest (tested early0 early1 early2 early3 hs.1 hp)
  rw [earlyTest, Bool.and_eq_true, Nat.ble_eq] at he
  refine ⟨he.1, fun hz => ?_⟩
  have hc := he.2
  rw [hz, Bool.not_true, Bool.false_or] at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    nbeq, Nat.blt_eq, Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨he,hne⟩,hm⟩,h6⟩,hv⟩ := hc
  obtain ⟨hs,mt,reg,mask⟩ := hs.2 he
  have hstep : Step (env k d t) t s r z := ⟨hn, fun hp => (hne hp).elim⟩
  have same (a : Nat) (ha : ¬(Instr.dsts (line s.pc).2).any (Nat.beq a) = true) :
      z.regs a = s.regs a := hf _ fun hc => ha (List.any_eq_true.2 ⟨a,hc,Nat.beq_refl _⟩)
  refine ⟨hs.next h hstep hr, (no_meeting h hn hm).trans mt, (same 6 h6).trans reg, fun hq => ?_⟩
  rcases hv with (hv | hv) | ⟨hv,ha⟩
  · omega
  · have hl : line s.pc = (none,.alu .mov 2696 [.imm full]) := by rw [hv]; rfl
    rw [hstep.alu h (ns := [full]) hl rfl rfl rfl]
    rfl
  · exact (same _ ha).trans (mask hv)

private theorem Early.run (h : Setup k d) (hs : Early t m s)
    (hr : RunBy (Next (env k d t)) s rs z) : Early t m z := by
  induction rs generalizing s with
  | nil => cases hr; exact hs
  | cons _ _ ih =>
    obtain ⟨s',hn,hr⟩ := hr
    exact ih (hs.next h hn) hr

theorem meetings (h : Setup k d) (hs : At (fun _ => True) s 126 m (common t))
    (hr : RunBy (Next (env k d t)) s rs z) :
    (z.pc = 2152 → z.meets = m ∧ 4 ≤ wp t ∧ wp t < 8 ∧ z.regs 6 = some (wp t)) ∧
    (z.pc = 2430 → z.meets = m ∧ wp t = 8 ∧ z.regs 2696 = some full) := by
  have hi : Early t m s := ⟨by rw [hs.pc],fun _ => ⟨start h hs, hs.mt, hs.kn rfl,
    fun h => by rw [hs.pc] at h; omega⟩⟩
  have hz := hi.run h hr
  constructor
  · intro hp
    obtain ⟨hb,ht,hv,_⟩ := hz.2 (by rw [hp]; rfl)
    have h0 := hb.zone
    rw [hp, show zone 2152 = ⟨128,256,0⟩ from rfl] at h0
    simp only [Zone.has, Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h0
    exact ⟨ht,by unfold wp; omega,by unfold wp; omega,hv⟩
  · intro hp
    obtain ⟨hb,ht,_,hv⟩ := hz.2 (by rw [hp]; rfl)
    have h0 := hb.zone
    rw [hp, show zone 2430 = ⟨256,288,0⟩ from rfl] at h0
    simp only [Zone.has, Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h0
    exact ⟨ht,by unfold wp; omega,hv (by omega)⟩

end Lachesis.SparseAttention.Shield

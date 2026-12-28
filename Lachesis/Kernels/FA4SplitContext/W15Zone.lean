import Kernels.FA4SplitContext.W15Inspect

/-! # Discarding stretches that cannot affect the live registers -/

namespace Lachesis.FA4SplitContext.W15.Check
open Front Flow
open Combine.Control (targets)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {H : History c S p f a}
  {t : S.Thread} {s z : State} {i n m pc j x v : Nat} {b : Regs} {ds : List Nat}

noncomputable def zone (lo hi : Nat) (ds : List Nat) : Bool :=
  decide (lo ≤ hi ∧ hi ≤ 5309) &&
    (List.range' lo (hi-lo)).all (fun p =>
      let op := (forward.line p).2
      neutral op && Corr.away ds op &&
        (targets p 5311 op).all (fun q => (lo ≤ q && q ≤ hi) || q == 5311))

variable (ht : t.1.val = 1)
include ht

theorem skip {h cap : Nat} (key : b.map Prod.fst = ds) (ok : zone pc j ds)
    (next : Proof H t n h cap j b) : Proof H t n h cap pc b := by
  obtain ⟨lim,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨le,top⟩ := of_decide_eq_true lim
  intro s eq kn l Q i r m lm path
  have lo := eq.ge
  have up := eq.le.trans le
  clear eq
  induction path with
  | here live h =>
    rename_i s z
    rcases up.eq_or_lt with eq|lt
    · exact next eq kn Q (Nat.zero_le _) (.here live h)
    have check := List.all_eq_true.mp ok s.pc (List.mem_range'_1.mpr ⟨lo,by omega⟩)
    simp only [Bool.and_eq_true] at check
    exact .other (clear check.1.1 ((Tile.text H ht).code (pc:=s.pc) (Nat.blt_eq.mpr (by omega))) h)
  | @more i s y m r live h hr vis rest ih =>
    rcases up.eq_or_lt with eq|lt
    · exact next eq kn Q lm (.more live h hr vis rest)
    have check := List.all_eq_true.mp ok s.pc (List.mem_range'_1.mpr ⟨lo,by omega⟩)
    simp only [Bool.and_eq_true] at check
    have line := (Tile.text H ht).code (pc:=s.pc) (Nat.blt_eq.mpr (by omega))
    obtain ⟨mem,keep⟩ := Tile.edge H ht line h
    have ok' := List.all_eq_true.mp check.2 _ mem
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok'
    rcases ok' with ⟨bot,hi⟩|end_
    · exact ih (Corr.preserved key kn keep check.1.2) (silent_step Q hr (clear check.1.1 line h))
        (Nat.le_of_succ_le lm) bot hi
    exact (end_code ht end_ rest).elim

end Lachesis.FA4SplitContext.W15.Check

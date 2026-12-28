import Kernels.FA4SplitContext.KVHalt

/-! # Completion and the absence of a subsequent generation -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k m n d p' : Nat}
  {e w q : H.E} {full : Bool}
open Loader.Progress

theorem full_phase : (plan R M (k%4)).Filled true (k/4) ↔ Paid R k := by
  constructor
  · intro all d hd
    have room : d < (mode (k%4) true).slots := by
      rw [slots,← gen_count (m:=k/4),number];omega
    obtain ⟨e,a⟩ := all d room
    change Arr R M _ _ _ _ e at a
    cases a with
    | fill h => exact ⟨e,by rwa [number] at h⟩
  intro all d hd
  change d < (mode (k%4) true).slots at hd
  rw [slots,← gen_count (m:=k/4),number] at hd
  obtain ⟨e,h⟩ := all d (by omega)
  exact ⟨e,Arr.fill (by rwa [number])⟩

theorem empty_phase : (plan R M (k%4)).Filled false (k/4) ↔
    k<2*Soft.size B ∧ ∃ e, M.Gave k e := by
  constructor
  · intro all
    obtain ⟨e,a⟩ := all 0 (Nat.zero_lt_succ _)
    change Arr R M _ _ _ _ e at a
    cases a with
    | give hk h => rw [number] at hk h;exact ⟨hk,e,h⟩
  rintro ⟨hk,e,h⟩ d hd
  change d<1 at hd
  obtain rfl : d=0 := by omega
  exact ⟨e,Arr.give (by rwa [number]) (by rwa [number])⟩

theorem no_lap (law : Exchange R M) (h : ¬∃ e, M.Gave k e) :
    ¬(plan R M (k%4)).Filled true (k/4+1) := by
  intro late
  have next := full_phase (M:=M) (R:=R) (k:=k+4)
  rw [show (k+4)%4=k%4 by omega,show (k+4)/4=k/4+1 by omega] at next
  obtain ⟨e,hp⟩ := next.mp late 0 (Nat.zero_le _)
  obtain ⟨w,test,_⟩ := hp.tests false
  obtain ⟨q,gave,_⟩ := freed law (k:=k) (by omega) (by omega) test
  exact h ⟨q,gave⟩

theorem no_charge (law : Exchange R M) (no : ¬∃ e, R.Payment k 0 e) :
    ¬(plan R M (k%4)).Filled full (k/4) := by
  intro done
  cases full with
  | true => exact no (full_phase.mp done 0 (Nat.zero_le _))
  | false =>
    obtain ⟨hk,e,gave⟩ := empty_phase.mp done
    obtain ⟨r,got⟩ := gave.took hk
    obtain ⟨w,paid,_⟩ := consumed law hk got (Nat.zero_le _)
    exact no ⟨w,paid⟩

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.no_lap

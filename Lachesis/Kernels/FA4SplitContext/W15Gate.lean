import Kernels.FA4SplitContext.W15Await
import Kernels.FA4SplitContext.W15CountRank

/-! # Possible waits after PC180

In this warp, a blocking step after setup is an exchange in the two
prefix scans or the election, or a wait at the empty or full word.
Idle lanes have no release to either mailbox word.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare Tile
open Dispatch (Location Record)

variable {c : Call} {S : Launches} {p f : Launched} {t : S.Thread}
  {x : Entry Location} {pc j b : Nat} {fp : List Location} {live : Bool}

def Free (x : Entry Location) : Prop :=
  x.meets=0 ∧ ∀ m r, x.shape m r → (Ev.fail ∉ r.own.flatten ∧ r.unit = []) ∧ ∀ a, Ev.acc a ∈ r.own.flatten → a.op.blocks = false

inductive Gate (t : S.Thread) : Bool → Entry Location → Prop where
  | clear {live : Bool} {x : Entry Location} : Free x → Gate t live x
  | sync {live : Bool} {pc : Nat} {value : Nat → Nat} : pc ≤ 728 → Gate t live (Prepare.exchange (S.prog.env t) pc value)
  | take : Gate t true (Tile.observe 727 (Tile.shared t.2.1.val 2376 8) true)
  | hear : Gate t true (Tile.observe 735 (Tile.shared t.2.1.val 2368 8) false)
  | drain {live : Bool} : Gate t live (Tile.observe 742 (Tile.shared t.2.1.val 2376 8) (!live))

theorem Gate.read {v} : Gate t live (Prepare.read pc fp v) := by
  refine .clear ⟨rfl,?_⟩
  rintro _ _ ⟨_,rfl⟩
  refine ⟨by simp,?_⟩; intro a h
  simp at h; subst a; rfl

theorem Gate.release : Gate t live (Tile.release pc fp) := by
  refine .clear ⟨rfl,?_⟩
  rintro _ _ ⟨_,rfl⟩
  refine ⟨by simp,?_⟩; intro a h
  simp at h; subst a; rfl

theorem Gate.leave : Gate t live Tile.leave := by
  refine .clear ⟨rfl,?_⟩
  rintro _ _ rfl
  simp

theorem Gate.fetches {r b} (bound : Scan.pc r + 6 ≤ 728)
    (hx : x ∈ Tile.loads (S.prog.env t) (words c p.ℓ) r c b) : Gate t live x := by
  unfold Tile.loads at hx
  rcases List.mem_append.mp hx with h|h
  · unfold fetch at h
    split at h <;> simp at h
    subst x; exact .read
  rcases List.mem_cons.mp h with rfl|h
  · exact .sync bound
  unfold requestCount at h
  split at h <;> simp at h
  subst x; exact .read

theorem Gate.rounds {step v} (bound : pc+step*5 ≤ 728)
    (hx : x ∈ Tile.rounds (S.prog.env t) pc step v) : Gate t live x := by
  simp only [Tile.rounds,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> exact .sync (by omega)

theorem Gate.initial
    (hx : x ∈ initScan (S.prog.env t) c (words c p.ℓ) (Tile.params t)) : Gate t live x := by
  simp only [initScan,List.mem_cons,List.mem_append] at hx
  rcases hx with rfl|h|rfl|h
  · exact .read
  · exact fetches (r:=.scheduler) (by decide) h
  · exact .read
  exact rounds (pc:=404) (step:=4) (by decide) h

theorem Gate.choices
    (hx : x ∈ Tile.choices (S.prog.env t) c (Tile.params t) b) : Gate t live x := by
  simp only [Tile.choices,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|h|rfl|rfl|rfl <;> first | exact Gate.read | exact Gate.sync (by decide) | skip
  unfold Tile.prior at h
  split at h <;> simp at h
  subst x; exact .sync (by decide)

theorem Gate.finish
    (hx : x ∈ Tile.finishScan (S.prog.env t) c (words c p.ℓ) (Tile.params t) b j) :
    Gate t live x := by
  simp only [Tile.finishScan,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|h|h|rfl
  · exact .sync (by decide)
  · exact fetches (r:=.suffix) (by decide) h
  · exact rounds (pc:=586) (step:=3) (by decide) h
  exact .read

theorem Gate.idle (hx : x ∈ Tile.resting c p t) : x ∈ Tile.opening c t ∨ Gate t false x := by
  simp only [Tile.resting,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|rfl|rfl
  · exact .inl h
  · exact .inr (initial h)
  · exact .inr .drain
  exact .inr .leave

theorem Gate.active (hx : x ∈ Tile.working c p f t b j) :
    x ∈ Tile.opening c t ∨ Gate t true x := by
  simp only [Tile.working,Tile.visits,Tile.responses,Tile.send,Tile.back,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|((h|h|h|h)|h) <;> try first
    | exact .inl h
    | exact .inr (initial h)
    | exact .inr (choices h)
    | exact .inr (finish h)
  · split at h <;> simp at h
    subst x
    refine .inr (.clear ⟨rfl,?_⟩)
    rintro _ _ ⟨_,rfl⟩
    refine ⟨by simp,?_⟩; intro a h
    simp at h; subst a; rfl
  rcases h with rfl|rfl|h|rfl|rfl|rfl|rfl|rfl
  · exact .inr .take
  · exact .inr (.sync (by decide))
  · split at h <;> simp at h
    rcases h with rfl|rfl
    · refine .inr (.clear ⟨rfl,?_⟩)
      rintro _ _ rfl
      refine ⟨by simp,?_⟩; intro a h
      simp at h; rcases h with rfl|rfl|rfl|rfl <;> rfl
    exact .inr .release
  · exact .inr .hear
  · exact .inr .read
  · exact .inr .release
  · exact .inr .drain
  exact .inr .leave

theorem Gate.one (g : Gate t live x) : x.meets ≤ 1 := by
  cases g with
  | clear h => rw [h.1]; decide
  | _ => exact Nat.ble_eq.mp rfl

theorem Gate.speaks (g : Gate t live x) (h : x.meets = 1) :
    ∃ pc ≤ 728, ∃ v, x = Prepare.exchange (S.prog.env t) pc v := by
  cases g with
  | clear quiet => rw [quiet.1] at h; contradiction
  | sync bound => exact ⟨_,bound,_,rfl⟩
  | _ => contradiction

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.Gate.active

import Kernels.FA4SplitContext.StreamVerified
import Kernels.FA4SplitContext.FWindow
import Kernels.FA4SplitContext.CorrWriterSite
import Proofs.Kit.Warp.Transfer
import Proofs.Kit.StepFacts

/-! # Footprints of the forward instructions

Only unit work can have a payload of size zero. In the case of
a copy this means its source read, too, addresses zero bytes.
Every phase update names a byte of the issuing CTA's shared array.
-/
namespace Lachesis.FA4SplitContext.Verification.Foot
open Front Flow Tile
open Dispatch (Location Record)
open Corr.Fix.Output (atByte)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {x i n k : Nat} {r : Record} {s z : State} {env : Env Reg Location}
  {op : Instr Reg} {u : Told} {v : Pick}

def Marked {R : Type} {p : Perf} : Op R p → Prop
  | .rmw _ (.mb ..) _ _ | .rmw _ .mbInc _ _ => True
  | _ => False

def Own (x : Nat) : Ev Location → Prop
  | .acc b => b.fp ≠ [] ∧ (Marked b.op → ∃ j, atByte x j ∈ b.fp)
  | _ => True

inductive Clipped (ls : List (Access Location Nat .unit)) : Op Nat .unit → Prop where
  | read (o : AsyncOperand) (v : Val) : Clipped ls (.read .weak (.feed o) v)
  | write (n : Nat) : Clipped ls (.write .weak n)
  | copy {i : Nat} {v : Val} (src : ls[i]? = some ⟨[],.read .weak (.feed .src) v⟩) : Clipped ls (.copy i)

def Work (x : Nat) (ls : List (Access Location Nat .unit)) :=
  ∀ b ∈ ls, (Marked b.op → ∃ j, atByte x j ∈ b.fp) ∧ (b.fp = [] → Clipped ls b.op)

def Shape (x : Nat) (r : Record) :=
  (∀ st ∈ r.own, ∀ y ∈ st, Own x y) ∧ ∀ ls ∈ r.unit, Work x ls

theorem Shape.fail (h : Shape x r) : Shape x r.fail := by
  refine ⟨?_,h.2⟩
  intro st hs y hy
  rcases List.mem_append.mp hs with hs | hs
  · exact h.1 _ hs _ hy
  obtain rfl := List.mem_singleton.mp hs
  obtain rfl := List.mem_singleton.mp hy
  trivial

theorem width {w : Win} {al : Nat} {fp : List Location} (hk : 0 < k)
    (hb : env.bytes w al k n = some fp) : fp ≠ [] := by
  obtain ⟨_,_,q⟩ := Option.bind_eq_some_iff.mp hb
  have size := Warp.mapM_length q
  rw [List.length_range] at size
  intro hz
  rw [hz,List.length_nil] at size
  omega

theorem element {w : Win} {m : Nat} {ls : List (List Location)} {fp : List Location}
    (hk : 0 < k) (he : env.elems w k m n = some ls) (mem : fp ∈ ls) : fp ≠ [] := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨_,_,q⟩ := mapM_mem h _ mem
  have size := Warp.mapM_length q
  rw [List.length_range] at size
  intro hz
  rw [hz,List.length_nil] at size
  omega

theorem word {w : Win} {fp : List Location} (H : History c S p f a) (ht : t.1.val=1)
    (hw : w = .sp .shared ∨ w = .cluster)
    (hb : (S.prog.env t).mbar w n = some fp) : ∃ j, atByte t.2.1.val j ∈ fp := by
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ (width (k:=8) (by decide) hb)
  obtain ⟨_,_,q⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨_,_,loc⟩ := mapM_mem q _ hl
  obtain ⟨j,_,rfl⟩ := window H ht hw loc
  exact ⟨j,hl⟩

theorem meeting {d : Nat} {ord ok : Bool} {rest : List (List (Ev Location))} {y : Option State}
    (h : meetStep env s op d ord u v rest y ok = some (r,z))
    (more : ∀ st ∈ rest, ∀ e ∈ st, Own x e) : Shape x r := by
  obtain ⟨-,rfl,-⟩ := meetStep_read h
  have base : Shape x (if (MeetOk s u.ins && ok) = true then
      ⟨syncEvs env s (op.maskAt env s) d ord u ++ rest, []⟩
      else ⟨[[meetEv env s (op.maskAt env s) d u.ins]], []⟩) := by
    split
    · refine ⟨?_,by simp⟩
      intro st hs
      rcases List.mem_append.mp hs with hs | hs
      · simp only [syncEvs,List.mem_cons,List.not_mem_nil,or_false] at hs
        rcases hs with rfl|rfl <;> simp [meetEv,Own,Marked]
      exact more st hs
    simp [Shape,meetEv,Own]
  have both : ∀ (b : Bool) (q : Record), Shape x q → Shape x (if b then q else q.fail) := by
    rintro (_|_) q hq
    · exact hq.fail
    · exact hq
  exact both _ _ base

end Lachesis.FA4SplitContext.Verification.Foot

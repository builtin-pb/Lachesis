import Kernels.FA4SplitContext.PartialSegment
import Kernels.FA4SplitContext.SoftBank

/-! # Restricting the register bank after each arithmetic stretch -/

namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare
open FA4Causal (fr)
open FA4Causal.V (known_part)
variable {L : Type} {e : Env Nat L} {n pc m : Nat} {tail : List (Entry L)}
  {b saved : Regs} {f g : Nat → Nat} {keys : List Nat}

theorem append {a : Regs} (h : Keeps b a) (h' : Keeps b saved) : Keeps b (a ++ saved) := by
  induction a with
  | nil => exact h'
  | cons x xs ih => exact ⟨h.1,ih h.2⟩

theorem trim (k : Nat) (all ks before : List Nat)
    (eq : (b.drop k).take all.length = fr all f) (pre : (b.take k).map Prod.fst = before)
    (used : ks.all (fun r => all.contains r && !before.contains r))
    (rest : Keeps b saved)
    (next : Walk e n pc m (fr ks f ++ saved) tail) : Walk e n pc m b tail :=
  Go.sel (append (FA4Causal.V.Keeps.part k all ks before eq pre used) rest) next

theorem reflect (h : ∀ r v, b.lookup r = some v → g r = v)
    (k : Nat) (all before : List Nat) (n : Nat) (X : Nat → Nat)
    (eq : (b.drop k).take all.length = fr all f) (pre : (b.take k).map Prod.fst = before)
    (ok : (List.range n).all (fun i => all.contains (X i) && !before.contains (X i))) :
    ∀ i < n, g (X i) = f (X i) := by
  have sub := FA4Causal.V.Keeps.part (b:=b) k all ((List.range n).map X) before eq pre
    (by simpa [List.all_map,Function.comp_def] using ok)
  exact fun i hi => known_part sub h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

end Lachesis.FA4SplitContext.Soft

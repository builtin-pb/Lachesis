import Kernels.FA4SplitContext.MapAcquired

/-! # Recover the full copy record from its descriptor read

The simulation admits a shorter record if the byte string read by the
copy does not decode. The store and proxy order exclude that case. -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {b x i j k n h q m : Nat}
  {z : State} {w r e : H.E} {l : Location}
  {P : Combine.Path H t (active c p f t b) z 89547}

open Strip

theorem indirect_record (L : Lane H t b) (U : H.Units)
    (ok : Combine.Checked P (active c p f t b).length)
    (pos : Combine.Point P k q) {pc col row head off sig : Nat} {v : Record}
    (hit : (active c p f t b)[q]? = some (indirect pc c p.ℓ f.ℓ t.2.1.val
      (c.k (b+1)) col row head off sig)) (low : 1191 ≤ pc) (high : pc < 1303)
    (hr : (H.runs t)[k]? = some v) (issue : H.X.ev e = .own t (t,k) 0 (.issue .bulkMb)) :
    ∃ bits < 2^1024, f.ℓ.mapOf bits = some (c.view .v (c.k (b+1))) ∧
      ∃ y w, v = indirectRec (c.base .maps + 128*t.2.1.val)
        (workspace c p.ℓ t.2.1.val 0 128) (sources c p.ℓ .v (c.k (b+1)) col row head)
        (Strip.written t.2.1.val .v (c.k (b+1)) row off) (shared t.2.1.val sig 8)
        (zeroed t.2.1.val .v (c.k (b+1)) row off) (128 * rows .v) (.num bits) y w := by
  have ne : b ≠ 4294967295 := by have := L.host; have := H.contract.batch_le; omega
  obtain ⟨i,j,B⟩ := bands (c:=c) (p:=p) L.editor ne
  have fence := acquired B ne hit low high
  obtain ⟨a,rest,unit,⟨tail,own,_⟩,full⟩ := pos.shape hit hr
  have hr' : (H.runs t)[k]? = some ⟨[.issue .bulkMb]::tail,
      [⟨workspace c p.ℓ t.2.1.val 0 128,.read .weak
      (.feed (.map (c.base .maps+128*t.2.1.val))) a⟩::rest]⟩ := by
    cases v; cases unit; cases own; exact hr
  obtain ⟨idx,acts,_⟩ := U hr' issue
  have rd : H.X.ev (idx 0) = .unit e ⟨workspace c p.ℓ t.2.1.val 0 128,
      .read .weak (.feed (.map (c.base .maps+128*t.2.1.val))) a⟩ :=
    acts 0 ⟨workspace c p.ℓ t.2.1.val 0 128,.read .weak
      (.feed (.map (c.base .maps+128*t.2.1.val))) a⟩ rfl
  obtain ⟨bits,lt,rfl,view⟩ := edited L ok B pos fence issue rd
  exact ⟨bits,lt,view,full bits rfl view⟩

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.indirect_record

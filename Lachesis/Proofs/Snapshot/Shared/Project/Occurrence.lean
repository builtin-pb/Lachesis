import Proofs.Snapshot.Shared.Project.Segments
import Proofs.Snapshot.Shared.Slice.Branch

/-!
# One guarded instruction in a numbered iteration

The position, if present, is unique. With the guard true a later
instruction requires this one to be in the prefix. This assertion
also applies up to a lane's first unissued instruction.
-/
namespace Lachesis.Project
open Flow

namespace Trace

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
    {x : Trace e rs} {s : Segment} {p i k : Nat} {on : Bool}

structure Occurs (x : Trace e rs) (s : Segment) (p k : Nat) : Prop where
  lo : s.first ≤ k
  hi : k ≤ s.last
  live : k ≤ rs.length
  pc : (x.st k).pc = p

structure Site (x : Trace e rs) (s : Segment) (p : Nat) (on : Bool) : Prop where
  ran : ∀ ⦃i⦄, x.Occurs s p i → on
  unique : ∀ ⦃i j⦄, x.Occurs s p i → x.Occurs s p j → i = j
  earlier : on → ∀ ⦃k⦄, s.contains k → k ≤ rs.length → p < (x.st k).pc →
    ∃ i < k, x.Occurs s p i
  endAt : s.last ≤ rs.length → p < (x.st s.last).pc
  nonempty : s.first ≤ s.last

theorem Site.complete (site : x.Site s p on) (use : on) (live : s.last ≤ rs.length) :
    ∃ i < s.last, x.Occurs s p i :=
  site.earlier use ⟨site.nonempty,le_rfl⟩ live (site.endAt live)

end Trace
end Lachesis.Project

namespace Lachesis.Slice.Fragment
open Flow Project

def once (code : List Line) (p : Nat) := code[p]?.any fun (g,o) =>
  edges (fun q => q != p) code.length p g o

theorem Image.site {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
    {x : Trace e rs} {s : Segment} {p a z : Nat} {b : Fragment} {ρ : Valuation} {on : Bool}
    (h : b.Image x s.first s.last ρ) (start : x.st 0 = e.start)
    {keep : Nat → Bool} (guard : b.guardAt e.code ρ a z p on keep) (single : once e.code p) (ends : p < b.last) :
    x.Site s p on := by
  refine ⟨fun _ r => h.ran start guard r.lo r.hi r.live r.pc,?_,?_,
    fun l => ends.trans_eq (h.walk.endAt l).symm,h.walk.le⟩
  · intro i j a c
    obtain ⟨⟨g,o⟩,atP,go⟩ := (Option.any_eq_true _ _).mp (show once e.code p from single)
    exact le_antisymm (le_of_not_gt (h.only atP go c.lo a.hi a.live c.pc a.pc))
      (le_of_not_gt (h.only atP go a.lo c.hi c.live a.pc c.pc))
  intro yes k inK live past
  obtain ⟨i,lo,lt,pc⟩ := h.earlier start guard yes inK.1 inK.2 live past
  exact ⟨i,lt,lo,lt.le.trans inK.2,lt.le.trans live,pc⟩

end Lachesis.Slice.Fragment

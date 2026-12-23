import Proofs.Snapshot.Shared.Project.Writes

/-!
# The allocation instruction publishes one pointer

Retain only the lookups required by the four-byte publication. The
two allocators, peer acknowledgements and descriptor handoff can be
left entirely to the model's own placement theorem.
-/

namespace Lachesis.Project.Touch

open Flow Front Warp

private def pointer (e : Env Nat Loc) (v : Nat) (sp : Win) (al n : Nat) :=
  if sp = .sp .shared ∧ ((al = 4 ∧ n = v) ∨ (al = 1 ∧ v ≤ n ∧ n < v+4)) then
    e.locate sp al n
  else none

private theorem same (e : Env Nat Loc) {s : State} {a n : Src Nat} {v : Nat} (ha : s.val e a = some v)
    (ch : Lachesis.Choice (.alloc a n)) :
    Instr.step (hideShared e (pointer e v)) s (.alloc a n) ch = Instr.step e s (.alloc a n) ch := by
  let m := hideShared e (pointer e v)
  have keep : m.bytes (.sp .shared) 4 4 v = e.bytes (.sp .shared) 4 4 v := by
    have four : List.range 4 = [0,1,2,3] := rfl
    simp [Env.bytes,four,m,hideShared,pointer]
  have regs : s.val m = s.val e := by funext i; cases i <;> rfl
  obtain ⟨mt,l,b,u,w,w',pv,blk⟩ := ch
  change Instr.step m _ _ _ = _
  simp only [Instr.step,regs,ha,Option.bind_eq_bind,Option.bind_some,keep]
  rfl

theorem alloc {ℓ : KLaunch} {d : KDecoded} {t c v home off : Nat} {name : String}
    {s z : State} {out : StepOut Loc} {w : Bool} {a n : Src Nat}
    (hit : Touch out (.byte name (some (home,none)) off) w)
    (run : Took (ℓ.env d c t) s (.alloc a n) out z) (ha : s.val (ℓ.env d c t) a = some v) :
    (ℓ.env d c t).locate (.sp .shared) 4 v = some (.byte name (some (home,none)) off) ∨
      ∃ j < 4, (ℓ.env d c t).locate (.sp .shared) 1 (v+j) = some (.byte name (some (home,none)) off) := by
  by_contra miss
  obtain ⟨ch,step⟩ := run
  have gone : ∀ sp al x, pointer (ℓ.env d c t) v sp al x ≠ some (.byte name (some (home,none)) off) := by
    intro sp al x h
    unfold pointer at h
    split at h
    · rename_i h'
      rcases h' with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,lo,hi⟩⟩
      · exact miss (.inl h)
      · exact miss (.inr ⟨x-v,by omega,by rwa [Nat.add_sub_of_le lo]⟩)
    contradiction
  have no := noShared ((same _ ha ch).trans step) gone
  rcases hit with ⟨hs,hb,m,_⟩ | ⟨hu,hb,m,_⟩
  · exact no.1 _ hs _ hb m
  exact no.2 _ hu _ hb m

end Lachesis.Project.Touch

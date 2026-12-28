import Kernels.FA4SplitContext.MatrixRoomControl
import Kernels.FA4SplitContext.MatrixRoomOps

/-! # The classification applies to every issue, including failure records -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Room
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {u : Told} {v : Pick} {x i j k m n d pc : Nat}
  {r : Record} {op : Instr Reg}
variable {a' : Access Location Empty .thread} {w : Val}

theorem valid (H : History c S p f a) (ht : t.1.val = 1)
    (run : Valid (S.prog.env t) s r z) : Kind t x s.pc r := by
  obtain ⟨g,op,code,_⟩ := Warp.stepFacts run
  have allow := authorized H ht code
  unfold Valid at run
  rw [code] at run
  rcases post_of_step run with ⟨_,u,d,step⟩|⟨_,rfl,_⟩
  · by_cases eq : x = t.2.1.val
    swap
    · exact .clear (different H ht eq step)
    subst x
    unfold site at allow
    split at allow
    · exact reserve H ht (Nat.beq_eq.mp allow) step
    · exact release H ht (Nat.beq_eq.mp allow) step
    · exact free H ht (Nat.beq_eq.mp allow) step
    exact .clear (ordinary H ht allow step)
  exact .clear (by simp [Clear])

theorem issued (H : History c S p f a) (ht : t.1.val = 1)
    (next : Next (S.prog.env t) s r z) : Kind t x s.pc r := by
  rcases next with hv|failed
  · exact valid H ht hv
  cases failed with
  | error => exact Kind.fail (.clear (by simp [Clear]))
  | @unset _ _ _ _ full _ _ _ _ hv _ =>
    exact Kind.fail (valid H ht (s:={s with regs:=full}) hv)

theorem Kind.actor (ok : Kind t x pc r)
    (hit : (r.own[k]?).bind (·[j]?) = some (.acc a')) (in_ : word x ∈ a'.fp) :
    x = t.2.1.val ∧ (S.prog.env t).leads = true ∧ sitePC pc := by
  cases ok with
  | clear plain =>
    obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp hit
    exact (plain.1 _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? ha) in_).elim
  | grant c l p => exact ⟨c,l,p⟩

theorem Kind.no_unit (ok : Kind t x pc r) :
    ∀ us ∈ r.unit, ∀ b ∈ us, word x ∉ b.fp := by
  cases ok with
  | clear h => exact h.2
  | grant _ _ _ _ no => simp [no]

theorem Kind.request (ok : Kind t x pc r)
    (hit : (r.own[k]?).bind (·[j]?) = some (ask x d w)) :
    pc = 1362 ∧ k = 2 ∧ j = 0 ∧
      ∃ s arg u tail, r.own = syncEvs (S.prog.env t) s full arg false u ++ [ask x d w] :: tail := by
  cases ok with
  | clear plain =>
    obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp hit
    exact (plain.1 _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? ha) (.head _)).elim
  | @grant s arg u rest _ _ _ own _ act =>
    rw [own] at hit
    rcases k with _|_|k
    · rcases j with _|_|j <;> simp [ask,syncEvs,meetEv] at hit
    · cases j <;> simp [ask,syncEvs] at hit
    change (rest[k]?).bind (·[j]?) = some (ask x d w) at hit
    obtain ⟨a,rfl,rfl,tail,rfl⟩ := act hit
    exact ⟨a,rfl,rfl,s,arg,u,tail,own⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Room
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Room.issued

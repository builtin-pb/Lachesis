import Kernels.GatedDelta.InverseFair
import Kernels.GatedDelta.StateFair
import Kernels.GatedDelta.First
import Kernels.GatedDelta.Second
import Kernels.GatedDelta.Loader
import Kernels.GatedDelta.Output

/-! # The launch's walks

Every thread has a path through the text, its marks are the protocol's
and its checks are fair. -/

namespace Lachesis.GatedDelta
open Front
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {i : Nat} {q : Tree}

namespace Tree.Fair

theorem init {c o : Nat} {n : MbCount} (sub : Fair t i q) : Fair t i (Tree.init c o n q) :=
  record (fun _ => ⟨rfl,.shared (c := c) (by simp [mb])⟩) sub

theorem prologue (threads : k.nthreads < 2^32) (sub : Fair t i q) : Fair t i (Tree.prologue t q) := by
  have fields : ∀ l : List (Nat × Nat × Nat × Nat), (∀ x ∈ l, ∃ v, pars[x.1]? = some v ∧ x.2.1 + x.2.2.1 * x.2.2.2 ≤ v.size) → ∀ {q}, Fair t i q →
      Fair t i (l.foldr (fun (i,o,w,n) => Tree.parameter k i o w n) q) := by
    intro l hl q sub
    induction l with
    | nil => exact sub
    | cons x l ih =>
      obtain ⟨v,hv,room⟩ := hl x (.head _)
      exact .arg hv room (ih fun y hy => hl y (.tail _ hy))
  have small : (argumentFields.all fun x => (pars[x.1]?).any fun v => decide (x.2.1 + x.2.2.1 * x.2.2.2 ≤ v.size)) = true := by decide +kernel
  refine fields _ (fun x hx => ?_) ?_
  · have := List.all_eq_true.1 small x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    obtain ⟨v,hv,room⟩ := (Option.any_eq_true _ _).1 this
    exact ⟨v,hv,of_decide_eq_true room⟩
  have small : wp t % 2^32 = wp t := Nat.mod_eq_of_lt (by have := t.2.isLt; have : k.nthreads < 2^32 := threads; unfold wp; omega)
  unfold Tree.identify
  rw [small]
  refine .shfl rfl rfl (.shfl rfl rfl (.shfl rfl rfl ?_))
  have last : Fair t i (Tree.fence (.restricted .mbarInit) (Tree.bar t 356 .start q)) := .fence (.bar rfl rfl sub)
  have bank {x back pc lead q} (hp : plainMeet pc = true) (sub : Fair t i q) : Fair t i (Tree.bank t x back pc lead q) := by
    refine .elect hp ?_
    split
    · induction banks x back with
      | nil => exact sub
      | cons w l ih => exact .init ih
    · exact sub
  unfold Tree.publish
  dsimp only
  split
  · have sites : (Site.initializers.all fun x => plainMeet x.2.1 && plainMeet x.2.2) = true := by decide +kernel
    unfold Tree.initialize
    revert sites
    generalize Site.initializers = l
    intro sites
    induction l with
    | nil => exact last
    | cons x l ih =>
      rw [List.all_cons,Bool.and_eq_true,Bool.and_eq_true] at sites
      exact bank sites.1.1 (bank sites.1.2 (ih sites.2))
  · exact last

theorem dispatch (sub : Fair t i q) : Fair t i (Tree.dispatch t q) := by
  unfold Tree.dispatch
  split
  · exact sub
  · exact .join rfl (fun _ _ => rfl) sub

end Tree.Fair

/-- The path of a thread behind the common part of the text. -/
noncomputable def bodyOf (d : KDecoded) (t : Thread k) : Tree := match role (wp t) with
  | .inverse => Inverse.tree d t | .state => State.tree d t | .first => First.tree t
  | .second => Second.tree t | .loader => Loader.tree d t | .output => Output.tree d t

theorem bodyOf_path (h : Setup k d) (t : Thread k) : Role.Path d t (role (wp t)) (bodyOf d t) ∧ (bodyOf d t).Fair t 0 := by
  unfold bodyOf
  cases hr : role (wp t) with
  | inverse =>
    have hw : wp t < 4 := by unfold role at hr; split_ifs at hr; assumption
    exact ⟨Inverse.role h hw, Inverse.fair h hw⟩
  | state =>
    have hw : 4 ≤ wp t ∧ wp t < 8 := by unfold role at hr; split_ifs at hr; omega
    exact ⟨State.role h hw, State.fair h hw⟩
  | first => exact ⟨First.path h hr, First.fair h⟩
  | second => exact ⟨Second.path h hr, Second.fair h⟩
  | loader => exact ⟨Loader.path h hr, Loader.fair h⟩
  | output => exact ⟨Output.path h hr, Output.fair h⟩

/-- **Every thread's walk**, of any launch that the contract admits. -/
noncomputable def walks (h : Setup k d) : FairPaths k d where
  body := bodyOf d
  valid t := (bodyOf_path h t).1
  fair t := .prologue (by rw [h.nthreads]; decide) (.dispatch (bodyOf_path h t).2)

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.walks

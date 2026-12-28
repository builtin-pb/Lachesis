import Kernels.FA4SplitContext.CombineRoles
import Kernels.FA4SplitContext.CombineTouch
import Kernels.FA4SplitContext.CombineTarget
import Kernels.FA4SplitContext.CombineGlobal
import Kernels.FA4SplitContext.PrepareArea

/-! # Identifying both global stores in the event graph -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i m j b n off k : Nat}
  {x : Entry Location} {r : Record} {y : Ev Location}
  {w : H.E} {l : Location} {buf : Buffer}

noncomputable def storePlace (H : History c S p f a) (t : S.Thread) (b : Nat) (x : Buffer) :=
  if x = .lse then firstBar t c p a b + 19 else finalGroup (expected H t b) t c p a b + 1

theorem Touch.no_global (h : Touch t c p y) (ht : t.1.val = 2)
    (ev : H.X.ev w = .own t (t,i) k y) (wr : H.X.Writes w)
    (atW : H.X.In w l) (sp : H.X.space l = .global) : False := by
  rw [In,fp_own ev] at atW
  cases h with
  | empty h _ _ => simp [h] at atW
  | arg | input | localR => simp [Writes,acc?,ev,Op.writes] at wr
  | warp _ fp | bar fp =>
    rw [fp] at atW
    simp [History.meet,History.bar] at atW
    subst l
    simp only [H.graph.space,History.meet,History.bar,Launches.prog,Option.bind_some,ht,H.launches] at sp
    cases sp
  | localW off val =>
    change l ∈ (localBytes t off 4).map _ at atW
    obtain ⟨_,hit,rfl⟩ := List.mem_map.mp atW
    obtain ⟨_,_,rfl⟩ := (Shared.member ht).mp hit
    simp only [Shared.addr,H.graph.space,Launches.prog,Option.bind_some,H.launches] at sp
    cases sp

theorem Role.destination (role : Role H t j x)
    (shape : x.shape m r) (reply : x.reply r)
    (at_ : (r.own[k]?).bind (·[n]?) = some y) :
    Touch t c p y ∨ ∃ b buf off v, Active c t b ∧ Target c t b buf off n ∧
      j = storePlace H t b buf ∧ k = 0 ∧ y = .acc ⟨source c p.ℓ buf off 4,.write .weak v⟩ := by
  cases role with
  | usual h =>
    obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp at_
    exact .inl (h.touch shape reply
      (List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩))
  | log A lead pos eq =>
    subst x
    obtain ⟨v,_,rfl⟩ := shape
    cases k <;> cases n <;> simp at at_
    subst y
    exact .inr ⟨_,_,_,_,A,.lse lead,pos,rfl,rfl⟩
  | out A pos eq =>
    subst x
    obtain ⟨v,u,_,rfl⟩ := shape
    cases k <;> rcases n with _|_|n <;> simp at at_
    · subst y
      exact .inr ⟨_,_,_,_,A,.out 0 (by decide),pos,rfl,rfl⟩
    subst y
    exact .inr ⟨_,_,_,_,A,.out 1 (by decide),pos,rfl,rfl⟩

end Lachesis.FA4SplitContext.Combine

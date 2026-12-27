import Kernels.SparseAttention.Tree
import Proofs.Kit.ApproxTotal

/-! # An approximate instruction inside a calculation -/

namespace Lachesis.SparseAttention
open Front Lachesis.Flow

theorem Walk.approx {k : KLaunch} {d : KDecoded} {t : Thread k} {b : Regs}
    {n pc m x : Nat} {q : Tree}
    (h : Setup k d) {g : Float.Fn} {as : List (Src Nat)} {ns : List Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.approx g false x as))
    (hs : vals 0 b as = some ns) (hl : as.length = g.arity)
    (cont : ∀ v, Float.Holds g false ns v →
      Walk (env k d t) n (pc+1) m ((x,v)::b) q) :
    Walk (env k d t) (n+1) pc m b q := by
  have T := h.ofText t
  refine Go.silent (pc' := pc+1) T hp hc (fun _ _ => rfl) ?_ ?_
  · intro s hz
    obtain ⟨w,hw⟩ := Float.holds_total g false ns
    classical
    exact ⟨.all,⟨fun _ => 0,fun g' f xs => if a : Float.Holds g' f xs w then some ⟨w,a⟩ else none⟩,
      ⟨[],[]⟩,(s.set x w).adv,by simp [Instr.step,hz.kn.opds T hs,hl,guard,hw]⟩
  · rintro s r z hz ⟨u,v,step⟩
    simp only [Instr.step,hz.kn.opds T hs,hl,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
      Option.guard_eq_some',Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,-,⟨w,hw⟩,-,rfl,rfl⟩ := step
    exact ⟨rfl,_,(hz.set x w).next,cont w hw⟩

end Lachesis.SparseAttention

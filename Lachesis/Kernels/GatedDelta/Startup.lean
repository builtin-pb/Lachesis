import Kernels.GatedDelta.Entry
import Kernels.GatedDelta.Meet
import Proofs.Kit.Flow.Arith

/-! # Warp identity and the four prefetches -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

def Tree.identify (t : Thread k) (q : Tree) : Tree :=
  shfl t 69 1024 1024 (shfl t 72 (wp t % 2^32) (wp t) (shfl t 73 (wp t % 2^32) (wp t) q))

def common (t : Thread k) : Regs :=
  [(95,1024), (97,t.2.val), (101,wp t), (98,wp t), (103,t.1.val), (104,k.nctas), (105,1), (106,1)] ++
    argRegs t

namespace Walk
variable {pc n m : Nat} {q : Tree} {b : Regs}

theorem prefetch (h : Setup k d) {src : Src Nat} {nmap : Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.prefetchMap src))
    (ha : opd 0 b src = some nmap)
    (hm : ((maps k (T k)).lookup nmap).isSome = true)
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b q := by
  have good : ((env k d t).tmap nmap).isSome = true := by
    change (k.maps.lookup nmap).isSome = true
    rw [h.host.maps,hm]
  have step : ∀ s, At (fun _ => True) s pc m b → ∀ u v,
      Instr.step (env k d t) s u v (.prefetchMap src) = some (⟨[],[]⟩,s.adv) := by
    intro s hs u v
    simp only [Instr.step, hs.kn.opd (h.ofText t) ha, Option.bind_eq_bind, Option.bind_some,
      guard, good, true_or, ↓reduceIte]
    rfl
  refine Go.silent (pc' := pc+1) (h.ofText t) hp hc (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r z hs ⟨u,v,hv⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((step s hs u v).symm.trans hv))
  exact ⟨rfl,_,hs.next,cont⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem prefetchAll (h : Setup k d)
    (cont : Walk (env k d t) n 100 m (common t) q) :
    Walk (env k d t) (n+22) 78 m (common t) q := by
  have ht := h.ofText t
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Go.bra ht rfl rfl rfl ?_ ?_
  · intro _
    refine Go.mono (n := n) (Go.sel ?_ cont) (by omega)
    repeat' first | refine And.intro rfl ?_ | exact True.intro
  intro _
  repeat' first
    | refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    | refine prefetch h rfl rfl rfl rfl ?_
  refine Go.sel ?_ cont
  repeat' first | refine And.intro rfl ?_ | exact True.intro

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem identify (h : Setup k d)
    (cont : Walk (env k d t) n 100 3 (common t) q) :
    Walk (env k d t) (n+32) 68 0 (argRegs t) (Tree.identify t q) := by
  have ht := h.ofText t
  have shift : AluOp.apply (.shr 32 false) [t.2,5] = wp t := by
    rw [a_shr_div (P := 32) rfl, Nat.mod_eq_of_lt (lt_trans (h.tid t) (by decide))]
  refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine shfl h (v := 1024) (y := 1024) rfl rfl rfl ?_
  refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.alu ht rfl rfl rfl rfl rfl shift ?_
  refine shfl h (v := wp t) (y := wp t) rfl rfl rfl ?_
  refine shfl h (v := wp t) (y := wp t) rfl rfl rfl ?_
  iterate 4 refine Go.alu ht rfl rfl rfl rfl rfl (a_mov _) ?_
  refine Go.sel ?_ (prefetchAll h cont)
  repeat' first | refine And.intro rfl ?_ | exact True.intro

end Walk
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.identify

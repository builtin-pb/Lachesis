import Kernels.GatedDelta.LoaderElect
import Kernels.GatedDelta.HostWalk

/-! # Reading workspace descriptors through the tensor map proxy -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {pc n m : Nat}
    {b : Regs} {q : Tree} {a : Src Nat}

theorem Walk.policy (h : Setup k d)
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.policy a))
    (ha : opd 0 b a = some 0)
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b q := by
  have step (s : State) (hs : At (fun _ => True) s pc m b) (u v) :
      Instr.step (env k d t) s u v (.policy a) = some (⟨[],[]⟩,s.adv) := by
    simp only [Instr.step,hs.kn.opd (h.ofText t) ha,Option.bind_eq_bind,Option.bind_some]
    rfl
  refine Go.silent (pc' := pc+1) (h.ofText t) hp hc (fun _ _ => rfl)
    (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  intro s r z hs took
  obtain ⟨u,v,huv⟩ := took
  rw [step s hs] at huv
  cases huv
  exact ⟨rfl,b,hs.next,cont⟩

theorem Walk.acquire (h : Setup k d) {j : Nat}
    (hp : Nat.blt pc Site.length = true) (hc : line pc = (none,.tmapAcquire a))
    (ha : opd 0 b a = some (work k t.1 j)) (hj : j < 4)
    (cont : Walk (env k d t) n (pc+1) m b q) :
    Walk (env k d t) (n+1) pc m b (Tree.fence (.tmapAcquire (work k t.1 j)) q) := by
  obtain ⟨h1,h2,-⟩ := h.work_bounds t.1.isLt hj
  have hv := h.glBytes t (al := 1) (w := 128) (h.buffer .work) h1 h2
    (by decide) (by decide) (Nat.mod_one _)
  refine record h (after := fun _ _ s => s.adv) hp hc ?_ (fun _ _ _ hs => ⟨_,hs.next,cont⟩)
  intro s hs u v
  simp only [Instr.step,hs.kn.opd (h.ofText t) ha,Option.bind_eq_bind,Option.bind_some,
    hv,Option.isSome_some,guard,↓reduceIte,Option.pure_def]

theorem Setup.stepWork (h : Setup k d) (t : Thread k) {j : Nat} (hj : j < 4) :
    AluOp.apply (.add 64) [work k t.1 0,128*j] = work k t.1 j := by
  have := (h.work_bounds t.1.isLt hj).2.1
  have := h.below .work
  rw [a_add,show work k t.1 0+128*j = work k t.1 j by unfold work; omega]
  exact Nat.mod_eq_of_lt (by omega)

theorem Setup.work_disp (h : Setup k d) (t : Thread k) {j : Nat} (hj : j < 4) :
    ofInt 64 ((work k t.1 j : Int) + 0) = work k t.1 j := by
  have := (h.work_bounds t.1.isLt hj).2.1
  have := h.below .work
  rw [Int.add_zero,ofInt_nat (by omega)]

end Lachesis.GatedDelta
